//! The places in run-time code that will mean something else once a borrowed
//! name is a reference (`refs.value`), each with the text that means the same
//! before and after.
//!
//! Until then a name that `&` or `&mut` binds, and a call that returns by
//! one, stand for the value there. This goes when they no longer do.

use crate::check::Body;
use crate::codes;
use crate::items::{FnSig, Sigs};
use crate::ty::{Kind, View};
use crate::{Checked, Mode};
use proverb_resolve::{Def, File, FileId, Resolved};
use proverb_syntax::diag::{Edit, Help};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// A form whose meaning will change.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Form {
    /// a borrowed name that is used as the value there
    Name,
    /// a call that returns by a borrow, used as the value there
    Call,
    /// `&x` of a name or a call that is a borrow
    Again,
    /// the place that a function returns by a borrow
    Result,
    /// `x` in a closure's list, which copies the value that `x` borrows
    Captured,
}

impl Form {
    /// What will change, for a message.
    pub fn says(self) -> &'static str {
        match self {
            Form::Name => "this name will be the borrow, and `*` its value",
            Form::Call => "this call will be the borrow, and `*` its value",
            Form::Again => "this will borrow the borrow",
            Form::Result => "a place that a function returns by a borrow will be written with `&`",
            Form::Captured => "this will copy the borrow, and no longer the value",
        }
    }
}

impl Form {
    /// What the edits of its error do.
    fn fix(self) -> &'static str {
        match self {
            Form::Name | Form::Call => "take the value",
            Form::Again => "use the borrow itself, or borrow the value anew",
            Form::Result => "borrow the place",
            Form::Captured => "list the value",
        }
    }
}

/// One such place.
#[derive(Clone, Debug)]
pub struct Reading {
    pub file: FileId,
    pub span: Span,
    pub form: Form,
    /// What to write where, or nothing where a person has to choose. Edits
    /// of one file never overlap: each is put in at a point or takes text
    /// away.
    pub edits: Vec<(Span, String)>,
}

/// Whether the local declared at the token `decl` is bound by a borrow that
/// only the compiler wrote, as the parameter for what a closure captures is.
pub(crate) fn names_place(file: &File, decl: u32) -> bool {
    file.text.map().is_some_and(|map| {
        let name = file.parsed.tree.node(decl);
        map.names_place(name.span(), name.text(&file.text))
    })
}

/// Every such place in the bodies that were checked, in the order of the
/// files. What a derive wrote is among them, behind the text of its file.
pub fn readings(resolved: &Resolved, checked: &Checked) -> Vec<Reading> {
    let mut out = Vec::new();
    for (i, f) in checked.sigs.fns.iter().enumerate() {
        if let Some(Some(body)) = checked.bodies.get(i) {
            out.extend(of_body(resolved, &checked.sigs, f, body));
        }
    }
    out.sort_by_key(|r| (r.file.0, r.span.start, r.span.end));
    out.dedup_by_key(|r| (r.file.0, r.span.start, r.span.end, r.form));
    out
}

/// Those in the checked body of one function.
pub(crate) fn of_body(resolved: &Resolved, sigs: &Sigs, f: &FnSig, body: &Body) -> Vec<Reading> {
    let mut out = Vec::new();
    let tree = &resolved.world.file(f.file).parsed.tree;
    if let Some(block) = tree.node(f.node).child(K::Block).filter(|_| !f.logic) {
        let mut finder = Finder {
            resolved,
            sigs,
            body,
            file: f.file,
            returns: f.ret_mode,
            places: &f.ret_places,
            out: &mut out,
        };
        finder.walk(block, Use::Result);
    }
    // in the test of a proof field, the name of a field is its place and
    // not a borrow of it (`layout.bytes`)
    let start = tree.node(f.node).span().start;
    if !out.is_empty() && resolved.world.file(f.file).field_test(start).is_some() {
        out.clear();
    }
    out.sort_by_key(|r| (r.span.start, r.span.end));
    out.dedup_by_key(|r| (r.span.start, r.span.end, r.form));
    out
}

/// An error for each of them, unless there is one at the place already.
pub(crate) fn refuse(f: &FnSig, found: Vec<Reading>, diags: &mut Vec<(FileId, Diagnostic)>) {
    for r in found {
        let there = |(file, d): &(FileId, Diagnostic)| {
            *file == r.file
                && !d.is_warning()
                && d.primary.span.start <= r.span.start
                && r.span.end <= d.primary.span.end
        };
        if diags.iter().any(there) {
            continue;
        }
        let (code, message, label) = match r.form {
            Form::Name | Form::Call => (
                codes::MISMATCH,
                "a borrow is used where the value is needed".to_string(),
                "this is the borrow, and `*` gives the value",
            ),
            Form::Again => (
                codes::BORROW_AS_VALUE,
                "a borrow of a borrow is not a value".to_string(),
                "this is a borrow already",
            ),
            Form::Result => (
                codes::MISMATCH,
                format!("`{}` returns a borrow, and this is the value", f.name),
                "the value, not a borrow of it",
            ),
            Form::Captured => (
                codes::BORROW_AS_VALUE,
                "a closure cannot keep a borrow by its name alone yet".to_string(),
                "this is a borrow",
            ),
        };
        let mut d = Diagnostic::new(code, message, r.span, label);
        if r.edits.is_empty() {
            d = d.help("list `&*x` to borrow the value, or copy the value to a name and list that");
        } else {
            let edits = (r.edits.into_iter())
                .map(|(span, replacement)| Edit { span, replacement })
                .collect();
            d.help.push(Help {
                text: r.form.fix().to_string(),
                edits,
            });
        }
        diags.push((r.file, d));
    }
    diags.sort_by_key(|(_, d)| d.primary.span.start);
}

/// What an expression is used for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// its value is taken
    Value,
    /// its value is taken by what is written behind it, as in `x?`
    Operand,
    /// a borrow or a value does here: a dot or an index follows it, or a
    /// built-in form only looks at it
    Either,
    /// it is the argument of a parameter that is taken by a borrow
    Lent,
    /// it is what a `match` or a `let` takes apart or names
    Subject(Option<Mode>),
    /// it is what the function returns
    Result,
}

struct Finder<'a> {
    resolved: &'a Resolved,
    sigs: &'a Sigs,
    body: &'a Body,
    file: FileId,
    returns: Mode,
    /// of each part of a result that is a tuple of borrows
    places: &'a [Mode],
    out: &'a mut Vec<Reading>,
}

/// Logical code, where a borrowed name is written by itself.
fn logical(n: Node<'_>) -> bool {
    n.kind().is_type_node()
        || matches!(
            n.kind(),
            K::Needs
                | K::Gives
                | K::WhereClause
                | K::ProveExpr
                | K::AssumeExpr
                | K::UnfoldExpr
                | K::DecideExpr
                | K::ClassicalExpr
                | K::NamesExpr
                | K::ModelExpr
                | K::SnapExpr
                | K::FinalExpr
                | K::QuantExpr
                | K::PermEntry
                | K::NamedPerms
                | K::WitnessExpr
                | K::FnItem
        )
}

fn inner(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| !c.is_token())
}

/// The form without what stands around a place and leaves it the same.
fn bare(mut n: Node<'_>) -> Node<'_> {
    while matches!(n.kind(), K::ParenExpr | K::WithPerms | K::ByExpr)
        && let Some(e) = inner(n)
    {
        n = e;
    }
    n
}

impl<'a> Finder<'a> {
    fn text(&self, span: Span) -> &'a str {
        &self.resolved.world.file(self.file).text[span.start as usize..span.end as usize]
    }

    fn found(&mut self, n: Node<'_>, form: Form, edits: Vec<(Span, String)>) {
        self.out.push(Reading {
            file: self.file,
            span: n.span(),
            form,
            edits,
        });
    }

    /// The mode of the borrow that the name `n` is, if it is one. A
    /// permission of the contract is none.
    fn name(&self, n: Node<'_>) -> Option<Mode> {
        let mut names = n
            .subtree()
            .filter(|t| matches!(t.kind(), K::Ident | K::SelfLower));
        let (name, None) = (names.next()?, names.next()) else {
            return None;
        };
        self.declared(name)
    }

    fn declared(&self, name: Node<'_>) -> Option<Mode> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let Some(Def::Local(local)) = uses.def(name.index()) else {
            return None;
        };
        let tree = &self.resolved.world.file(self.file).parsed.tree;
        let mut at = Some(tree.node(local.decl));
        while let Some(n) = at {
            if matches!(n.kind(), K::ContractItem | K::PermBinds | K::PermEntry) {
                return None;
            }
            at = n.parent();
        }
        let mode = self.body.locals.get(&local.decl)?.mode;
        let file = self.resolved.world.file(self.file);
        (mode != Mode::Val && !names_place(file, local.decl)).then_some(mode)
    }

    /// The mode of the borrow that `n` is: a name that holds one, or a call
    /// that returns by one.
    fn borrow(&self, n: Node<'_>) -> Option<(Form, Mode)> {
        let n = bare(n);
        match n.kind() {
            K::PathExpr => Some((Form::Name, self.name(n)?)),
            K::CallExpr | K::MethodCall => {
                let call = self.body.calls.get(&n.index())?;
                let mode = self.sigs.fns[call.function.0 as usize].ret_mode;
                (mode != Mode::Val).then_some((Form::Call, mode))
            }
            _ => None,
        }
    }

    /// Whether `n` is a call that returns a tuple of borrows.
    fn borrows(&self, n: Node<'_>) -> bool {
        let call = self.body.calls.get(&bare(n).index());
        call.is_some_and(|c| !self.sigs.fns[c.function.0 as usize].ret_places.is_empty())
    }

    /// Put `&` or `&mut` before a place.
    fn lend(&mut self, n: Node<'_>, form: Form, mode: Mode) {
        let sign = if mode == Mode::Mut { "&mut " } else { "&" };
        let start = n.span().start;
        self.found(n, form, vec![(Span::new(start, start), sign.to_string())]);
    }

    /// A lambda that is given to logical code, or that is a proof.
    fn logical_closure(&self, n: Node<'_>) -> bool {
        let view = View {
            global: &self.sigs.interner,
            local: &self.body.local,
        };
        (self.body.exprs.get(&n.index()))
            .is_some_and(|&ty| matches!(view.kind(ty), Kind::Arrow(..) | Kind::Proof))
    }

    /// Built-in arithmetic reads a shared integer or boolean reference
    /// directly. A trait call still takes its operands as written.
    fn primitive_operator(&self, n: Node<'_>) -> bool {
        let mut tokens = n.children().filter(|c| c.is_token());
        let Some(first) = tokens.next() else {
            return false;
        };
        let last = tokens.last().unwrap_or(first);
        let op = self.text(Span::new(first.span().start, last.span().end));
        let builtin = if n.kind() == K::PrefixExpr {
            matches!(op, "-" | "!")
        } else {
            let op = if n.kind() == K::AssignExpr {
                op.strip_suffix('=').unwrap_or(op)
            } else {
                op
            };
            matches!(
                op,
                "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
            )
        };
        if !builtin {
            return false;
        }
        let view = View {
            global: &self.sigs.interner,
            local: &self.body.local,
        };
        n.children().filter(|c| !c.is_token()).all(|c| {
            self.body
                .exprs
                .get(&c.index())
                .is_some_and(|&ty| matches!(view.kind(ty), Kind::Int(_) | Kind::Bool))
        })
    }

    /// A place that is no borrow itself, where the function returns one.
    fn place(&mut self, n: Node<'_>, used: Use) {
        if used == Use::Result && self.returns != Mode::Val {
            self.lend(n, Form::Result, self.returns);
        }
    }

    fn walk(&mut self, n: Node<'_>, used: Use) {
        // a value that stands for its model, or is checked as logical code
        let logic = [&self.body.in_logic, &self.body.models, &self.body.to_int];
        if n.is_token()
            || logical(n)
            || logic
                .iter()
                .any(|found| found.binary_search(&n.index()).is_ok())
        {
            return;
        }
        if matches!(n.kind(), K::PathExpr | K::CallExpr | K::MethodCall)
            && let Some((form, _)) = self.borrow(n).filter(|_| !self.borrows(n))
        {
            let value = match used {
                Use::Value | Use::Operand => true,
                Use::Result => self.returns == Mode::Val,
                // a `let` that moves or copies the value
                Use::Subject(mode) => mode.is_none(),
                Use::Either | Use::Lent => false,
            };
            if value {
                let Span { start, end } = n.span();
                let edits = if used == Use::Operand {
                    vec![
                        (Span::new(start, start), "(*".to_string()),
                        (Span::new(end, end), ")".to_string()),
                    ]
                } else {
                    vec![(Span::new(start, start), "*".to_string())]
                };
                self.found(n, form, edits);
            }
            if n.kind() == K::PathExpr {
                return;
            }
        }
        match n.kind() {
            K::PathExpr => self.place(n, used),
            K::ParenExpr | K::WithPerms | K::ByExpr => {
                // after `by` and `#` comes a proof
                if let Some(e) = inner(n) {
                    self.walk(e, used);
                }
            }
            K::FieldExpr => {
                self.place(n, used);
                if let Some(base) = inner(n) {
                    self.walk(base, Use::Either);
                }
            }
            K::IndexExpr => {
                self.place(n, used);
                for (i, c) in n.children().filter(|c| !c.is_token()).enumerate() {
                    self.walk(c, if i == 0 { Use::Either } else { Use::Value });
                }
            }
            K::TupleExpr if used == Use::Result && !self.places.is_empty() => {
                let parts = n.children().filter(|c| !c.is_token());
                for (c, &mode) in parts.zip(self.places) {
                    let outer = std::mem::replace(&mut self.returns, mode);
                    self.walk(c, Use::Result);
                    self.returns = outer;
                }
            }
            // the value of a borrow, or one step further
            K::DerefExpr => {
                self.place(n, used);
                if let Some(base) = inner(n) {
                    self.walk(base, Use::Either);
                }
            }
            K::RefExpr => self.reference(n, used),
            K::CallExpr | K::MethodCall => {
                // a call of a logic function is logical code
                let called = self.body.calls.get(&n.index());
                if called.is_some_and(|c| self.sigs.fns[c.function.0 as usize].logic) {
                    return;
                }
                for (i, c) in n.children().filter(|c| !c.is_token()).enumerate() {
                    match c.kind() {
                        K::Args => self.arguments(n, c),
                        _ if i == 0 => self.walk(c, Use::Either),
                        _ => {}
                    }
                }
            }
            K::Block => {
                let parts: Vec<_> = n.children().filter(|c| !c.is_token()).collect();
                let last = parts.len();
                for (i, c) in parts.into_iter().enumerate() {
                    self.walk(c, if i + 1 == last { used } else { Use::Either });
                }
            }
            // the last one of a block, without a `;`, is its value
            K::ExprStmt => {
                let dropped = n.child(K::Semi).is_some();
                if let Some(e) = inner(n) {
                    self.walk(e, if dropped { Use::Either } else { used });
                }
            }
            K::ReturnExpr => {
                if let Some(e) = inner(n) {
                    self.walk(e, Use::Result);
                }
            }
            K::IfExpr => {
                for c in n.children().filter(|c| !c.is_token()) {
                    let branch = matches!(c.kind(), K::Block | K::IfExpr);
                    self.walk(c, if branch { used } else { Use::Value });
                }
            }
            K::MatchExpr => self.matched(n, used),
            K::MatchArm => {
                let parts: Vec<_> = n.children().filter(|c| !c.is_token()).collect();
                let last = parts.len();
                for (i, c) in parts.into_iter().enumerate().skip(1) {
                    self.walk(c, if i + 1 == last { used } else { Use::Value });
                }
            }
            K::LetExpr | K::LetStmt => {
                let mut parts = n.children().filter(|c| !c.is_token());
                let Some(pattern) = parts.next() else { return };
                let pattern = crate::check::ungroup_pattern(pattern);
                let mode = self.binds(pattern);
                let names = matches!(pattern.kind(), K::IdentPat | K::WildPat);
                for c in parts {
                    match c.kind() {
                        // the `else` of a `let`
                        K::Block if n.kind() == K::LetStmt && n.child(K::Else).is_some() => {
                            self.walk(c, Use::Either);
                        }
                        // a name for the place, which a `let` makes of `&p`
                        _ if names && mode.is_some() => self.walk(c, Use::Subject(mode)),
                        // A wildcard can discard the borrow. A name with
                        // value mode must actually be initialized by a value.
                        _ if pattern.kind() == K::WildPat && self.borrow(c).is_some() => {
                            self.walk(c, Use::Either)
                        }
                        _ if names => self.walk(c, Use::Value),
                        _ => self.subject(c, mode),
                    }
                }
            }
            K::BinExpr | K::PrefixExpr | K::AssignExpr if self.primitive_operator(n) => {
                for (i, c) in n.children().filter(|c| !c.is_token()).enumerate() {
                    // The place written by `op=` still requires an explicit star.
                    let operand = n.kind() != K::AssignExpr || i != 0;
                    let shared = operand && matches!(self.borrow(c), Some((_, Mode::Shr)));
                    self.walk(c, if shared { Use::Either } else { Use::Value });
                }
            }
            K::TryExpr => {
                if let Some(e) = inner(n) {
                    self.walk(e, Use::Operand);
                }
            }
            K::FieldInit => match inner(n) {
                Some(e) => self.walk(e, Use::Value),
                // `Point { x }` of a borrowed `x`
                None => {
                    let name = n.children().find(|c| c.kind() == K::Ident);
                    if let Some(name) = name
                        && self.declared(name).is_some()
                    {
                        let end = name.span().end;
                        let value = format!(": *{}", self.text(name.span()));
                        self.found(name, Form::Name, vec![(Span::new(end, end), value)]);
                    }
                }
            },
            K::CaptureList => {
                for entry in n.children().filter(|c| c.kind() == K::Capture) {
                    self.capture(entry);
                }
            }
            // one of logical code, where a name stands for the value
            K::ClosureExpr if self.logical_closure(n) => {}
            K::ClosureExpr => {
                let outer = (self.returns, self.places);
                (self.returns, self.places) = (Mode::Val, &[]);
                for c in n.children().filter(|c| !c.is_token()) {
                    self.walk(c, Use::Value);
                }
                (self.returns, self.places) = outer;
            }
            // these only look at what they are given
            K::FormatHole | K::DebugExpr | K::BangExpr => {
                for c in n.children().filter(|c| !c.is_token()) {
                    self.walk(c, Use::Either);
                }
            }
            K::MatchesExpr => {
                let mut parts = n.children().filter(|c| !c.is_token());
                let subject = parts.next();
                let rest: Vec<_> = parts.collect();
                if let Some(e) = subject {
                    let mode = rest.first().and_then(|p| self.binds(*p));
                    self.subject(e, mode);
                }
                for c in rest.into_iter().skip(1) {
                    self.walk(c, Use::Value);
                }
            }
            _ => {
                for c in n.children().filter(|c| !c.is_token()) {
                    self.walk(c, Use::Value);
                }
            }
        }
    }

    /// `&x` and `&mut x`.
    fn reference(&mut self, n: Node<'_>, used: Use) {
        let Some(e) = inner(n) else { return };
        let (from, to) = (n.span().start, e.span().start);
        if self.borrows(e) {
            // as one place, also of a name, the tuple is still lent
            if used != Use::Subject(None) {
                return self.walk(e, Use::Either);
            }
            self.found(n, Form::Again, vec![(Span::new(from, to), String::new())]);
            return self.walk(e, Use::Either);
        }
        if self.borrow(e).is_none() {
            return self.walk(e, Use::Either);
        }
        // a borrow of a borrow passes where one is wanted, and a pattern
        // looks through it, as in Rust
        let shared = n.child(K::Mut).is_none();
        if used == Use::Subject(None) || shared && matches!(used, Use::Lent | Use::Result) {
            return self.walk(e, Use::Either);
        }
        let edit = if matches!(used, Use::Lent | Use::Result) {
            (Span::new(from, to), String::new())
        } else {
            (Span::new(to, to), "*".to_string())
        };
        self.found(n, Form::Again, vec![edit]);
        self.walk(e, Use::Either);
    }

    fn arguments(&mut self, call: Node<'_>, args: Node<'_>) {
        let called = self.body.calls.get(&call.index());
        let called = called.map(|c| &self.sigs.fns[c.function.0 as usize]);
        for (i, a) in args.children().filter(|c| !c.is_token()).enumerate() {
            let mode = called.and_then(|f| match f.receiver {
                // `T::method(x, ..)` has the receiver among its arguments
                Some((mode, _)) if call.kind() == K::CallExpr => match i {
                    0 => Some(mode),
                    _ => f.params.get(i - 1).map(|p| p.mode),
                },
                _ => f.params.get(i).map(|p| p.mode),
            });
            let used = match mode {
                Some(Mode::Val) | None if bare(a).kind() != K::RefExpr => Use::Value,
                // how a function value takes it is not known here
                None => Use::Either,
                Some(_) => Use::Lent,
            };
            self.walk(a, used);
        }
    }

    /// The strongest mode of the borrows that a pattern binds, if any.
    fn binds(&self, pattern: Node<'_>) -> Option<Mode> {
        let modes = (pattern.subtree())
            .filter_map(|t| self.body.locals.get(&t.index()))
            .map(|l| l.mode)
            .filter(|m| *m != Mode::Val);
        modes.reduce(|a, b| if a == Mode::Mut { a } else { b })
    }

    /// What is taken apart by patterns that bind by `mode`.
    fn subject(&mut self, e: Node<'_>, mode: Option<Mode>) {
        let inside = bare(e);
        if inside.kind() == K::TupleExpr {
            for c in inside.children().filter(|c| !c.is_token()) {
                self.subject(c, mode);
            }
        } else if inside.kind() == K::PathExpr && self.borrow(inside).is_some() {
            // a borrow is taken apart as it is
        } else if inside.kind() == K::RefExpr {
            self.walk(inside, Use::Subject(None));
        } else if mode.is_none() && self.borrow(inside).is_some() {
            self.walk(e, Use::Either);
        } else {
            self.walk(e, Use::Subject(mode));
        }
    }

    fn matched(&mut self, n: Node<'_>, used: Use) {
        let mut parts = n.children().filter(|c| !c.is_token());
        let Some(subject) = parts.next() else { return };
        let arms: Vec<_> = parts.collect();
        let modes = arms.iter().filter_map(|arm| self.binds(inner(*arm)?));
        let mode = modes.reduce(|a, b| if a == Mode::Mut { a } else { b });
        self.subject(subject, mode);
        for arm in arms {
            self.walk(arm, used);
        }
    }

    /// An entry of a closure's list: `&x` of a borrow becomes `&*x`.
    fn capture(&mut self, entry: Node<'_>) {
        let Some(name) = entry.captured_name() else {
            return;
        };
        if self.declared(name).is_none() || entry.child(K::Star).is_some() {
            return;
        }
        if entry.child(K::Amp).is_some() {
            let at = name.span().start;
            self.found(
                entry,
                Form::Again,
                vec![(Span::new(at, at), "*".to_string())],
            );
        } else {
            self.found(entry, Form::Captured, Vec::new());
        }
    }
}
