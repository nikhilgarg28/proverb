//! What a closure's body says, as a proposition (`fn.closure.function`).
//!
//! The body is read as it is written, with each name for its model. Only what
//! the logic writes differently changes: a `bool` that stands for a
//! proposition, the condition of an `if`, a conversion between integers, a
//! `let` and a call, which stands for what its contract says it returns.
use super::{Input, K, Node, Site, Tokens, input_type, parameters, quote, signature};
use proverb_resolve::{Def, LocalKind, Use};
use proverb_syntax::Diagnostic;
use proverb_types::{
    Body, FnSig, Generic, Kind, Mode, Sigs, View, codes, items::contract_entries, ty::IntTy,
};
use std::cell::RefCell;
use std::collections::HashMap;

/// A part of a closure's body that has no reading in the logic.
pub(super) struct Unread<'a> {
    at: Node<'a>,
    /// the function whose contract does not say what it returns
    called: Option<String>,
}

impl Unread<'_> {
    pub fn report(self, interface: &str) -> Diagnostic {
        let Some(name) = self.called else {
            let message = "proofs cannot follow this part of the closure's body";
            return Diagnostic::new(
                codes::RUNTIME_CALL_IN_LOGIC,
                message,
                self.at.span(),
                "this has no meaning in the logic",
            )
            .note(format!(
                "`{interface}` has a `logic fn` that says what the closure answers, and it is read from the body"
            ))
            .help(format!("Compute it before and capture the result, or implement `{interface}` for a type of your own."));
        };
        Diagnostic::new(
            codes::RUNTIME_CALL_IN_LOGIC,
            format!("the contract of `{name}` does not say what it returns"),
            self.at.span(),
            "what the closure answers depends on this call",
        )
        .note(format!(
            "`{interface}` has a `logic fn` that says what the closure answers, and it is read from the body"
        ))
        .help(format!("Let `{name}` state its result, as in `-> (r: u32) gives(@(r === ..))`, or read a field here."))
    }
}

/// Where a closure stands.
#[derive(Clone, Copy)]
pub(super) struct Context<'a> {
    pub site: Site<'a>,
    pub sigs: &'a Sigs,
    pub body: &'a Body,
    pub view: View<'a>,
    pub src: &'a Input<'a>,
    pub generics: &'a [Generic],
}

/// The names of locals, each by its declaration.
type Names = HashMap<u32, Tokens>;
type Read<'a> = Result<Tokens, Unread<'a>>;

/// Whether the guarantee of `method` is that it answers as `answer` says and
/// no more: `r === true <==> Self::answer(self, v)`.
pub(super) fn agrees(method: &FnSig, answer: &FnSig, decl: Node<'_>, src: &Input<'_>) -> bool {
    let mut entries = contract_entries(decl, K::Gives);
    let (Some(entry), None) = (entries.next(), entries.next()) else {
        return false;
    };
    let Some(result) = result_name(decl) else {
        return false;
    };
    let Some(proof) = entry.proof_annotation() else {
        return false;
    };
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let given = (method.params.iter()).map(|p| format!(",{}", p.name));
    let call = format!("Self::{}(self{})", answer.name, given.collect::<String>());
    let expected = format!("@({}===true<==>{call})", result.text(src));
    squeezed(proof.text(src)) == expected
}

/// The name that a declaration gives its result.
pub(super) fn result_name(decl: Node<'_>) -> Option<Node<'_>> {
    let named = decl.child(K::Ret)?.child(K::NamedRet)?;
    let mut parts = named.children().filter(|p| p.kind() == K::Param);
    let name = parts.next()?.child(K::Ident);
    name.filter(|_| parts.next().is_none())
}

impl<'a> Context<'a> {
    /// The body `n`, a `bool`, as a proposition.
    pub fn proposition(&self, n: Node<'a>, names: &Names) -> Read<'a> {
        match n.kind() {
            K::ParenExpr => self.within(n, |c| self.proposition(c, names)),
            K::Block => self.block(n, names, &|n, names| self.proposition(n, names)),
            K::IfExpr => self.branch(n, names, &|n, names| self.proposition(n, names)),
            K::MatchExpr => self.arms(n, names, &|n, names| self.proposition(n, names)),
            K::MatchesExpr => self.matches(n, names),
            K::Lit => Ok(Tokens::capture(n, self.src)),
            K::WithPerms | K::ByExpr => self.proposition(first(n)?, names),
            K::PrefixExpr if self.operator(n) == "!" => {
                let inner = self.proposition(first(n)?, names)?;
                Ok(quote!("!(" [inner] ")"))
            }
            K::BinExpr => {
                let [left, right] = self.operands(n)?;
                match self.operator(n).as_str() {
                    "&&" | "||" => self.within(n, |c| self.grouped(c, names)),
                    "==" | "!=" if self.is_bool(left) => {
                        if plain(left) && plain(right) {
                            return self.within(n, |c| self.value(c, names));
                        }
                        let (l, r) = (self.grouped(left, names)?, self.grouped(right, names)?);
                        let same = quote!("(" [l] "<==>" [r] ")");
                        Ok(match self.operator(n).as_str() {
                            "==" => same,
                            _ => quote!("!"[same]),
                        })
                    }
                    "==" | "!=" | "<" | "<=" | ">" | ">=" => self.compared(n, names),
                    _ => Err(unread(n)),
                }
            }
            K::ChainExpr => self.compared(n, names),
            K::CallExpr | K::MethodCall => self.call(n, names, true),
            _ => {
                let value = self.value(n, names)?;
                Ok(quote!("(" [value] "=== true)"))
            }
        }
    }

    /// A comparison, which on other types is a call of the type's own.
    fn compared(&self, n: Node<'a>, names: &Names) -> Read<'a> {
        let mut parts = n.children().filter(|c| !c.is_token());
        match parts.all(|c| matches!(self.kind(c), Some(Kind::Int(_) | Kind::Char))) {
            true => self.within(n, |c| self.value(c, names)),
            false => Err(unread(n)),
        }
    }

    fn grouped(&self, n: Node<'a>, names: &Names) -> Read<'a> {
        let inner = self.proposition(n, names)?;
        Ok(quote!("(" [inner] ")"))
    }

    /// The model of the value of `n`.
    fn value(&self, n: Node<'a>, names: &Names) -> Read<'a> {
        match n.kind() {
            K::Lit | K::QualifiedExpr => Ok(Tokens::capture(n, self.src)),
            K::PathExpr => Ok(self.named(n, names)),
            K::ParenExpr | K::FieldExpr => self.within(n, |c| self.value(c, names)),
            K::WithPerms | K::ByExpr => self.value(first(n)?, names),
            // an argument, lent
            K::RefExpr => self.value(first(n)?, names),
            // the value of a borrow; that of a `Box` or a handle is another
            K::PrefixExpr if self.operator(n) == "*" => {
                let inner = first(n)?;
                match self.is_borrow(inner) {
                    true => self.value(inner, names),
                    false => Err(unread(n)),
                }
            }
            K::Block => self.block(n, names, &|n, names| self.value(n, names)),
            K::PrefixExpr if self.operator(n) == "-" && self.integer(n).is_some() => {
                self.within(n, |c| self.value(c, names))
            }
            K::BinExpr
                if self.integer(n).is_some()
                    && matches!(self.operator(n).as_str(), "+" | "-" | "*" | "/" | "%") =>
            {
                self.within(n, |c| self.value(c, names))
            }
            K::CastExpr => {
                let inner = first(n)?;
                match (self.integer(inner), self.integer(n)) {
                    (Some(from), Some(to)) if holds(to, from) => {
                        let value = self.value(inner, names)?;
                        Ok(quote!("(" [value] ")"))
                    }
                    _ => Err(unread(n)),
                }
            }
            K::CallExpr | K::MethodCall => self.call(n, names, false),
            _ => Err(unread(n)),
        }
    }

    /// `n` as it is written, with each of its own parts read by `read`.
    fn within(&self, n: Node<'a>, read: impl Fn(Node<'a>) -> Read<'a>) -> Read<'a> {
        let failed = RefCell::new(None);
        let tree = self.tree();
        let tokens = Tokens::capture_with(n, self.src, |at| {
            let part = tree.node(at);
            if at == n.index() || part.is_token() {
                return None;
            }
            if failed.borrow().is_some() {
                return Some(Tokens::default());
            }
            Some(read(part).unwrap_or_else(|e| {
                failed.replace(Some(e));
                Tokens::default()
            }))
        });
        failed.into_inner().map_or(Ok(tokens), Err)
    }

    fn tree(&self) -> &'a proverb_syntax::Tree {
        &self.site.resolved.world.file(self.site.file).parsed.tree
    }

    fn used(&self, at: u32) -> Option<&'a Use> {
        let uses = &self.site.resolved.files[self.site.file.0 as usize].uses;
        uses.within(at..at + 1).first()
    }

    /// A path, where a local's name can be that of something else.
    fn named(&self, n: Node<'a>, names: &Names) -> Tokens {
        Tokens::capture_with(n, self.src, |at| {
            let Def::Local(l) = self.used(at)?.def else {
                return None;
            };
            names.get(&l.decl).map(copy)
        })
    }

    fn operator(&self, n: Node<'a>) -> String {
        let tokens = n.children().filter(|c| c.is_token());
        tokens.map(|c| c.text(self.src)).collect()
    }

    fn operands(&self, n: Node<'a>) -> Result<[Node<'a>; 2], Unread<'a>> {
        let mut parts = n.children().filter(|c| !c.is_token());
        match (parts.next(), parts.next(), parts.next()) {
            (Some(l), Some(r), None) => Ok([l, r]),
            _ => Err(unread(n)),
        }
    }

    fn kind(&self, n: Node<'a>) -> Option<Kind> {
        Some(self.view.kind(*self.body.exprs.get(&n.index())?))
    }

    /// Whether `n` is a name that holds a borrow, or a call that returns one.
    fn is_borrow(&self, n: Node<'a>) -> bool {
        match n.kind() {
            K::ParenExpr => first(n).is_ok_and(|n| self.is_borrow(n)),
            K::PathExpr => n.subtree().any(|part| {
                let used = self.used(part.index()).map(|u| u.def);
                matches!(used, Some(Def::Local(l))
                    if self.body.locals.get(&l.decl).is_some_and(|l| l.mode != Mode::Val))
            }),
            K::CallExpr | K::MethodCall => {
                let call = self.body.calls.get(&n.index());
                call.is_some_and(|c| signature(self.sigs, c.function).ret_mode != Mode::Val)
            }
            _ => false,
        }
    }

    fn is_bool(&self, n: Node<'a>) -> bool {
        matches!(self.kind(n), Some(Kind::Bool))
    }

    fn integer(&self, n: Node<'a>) -> Option<IntTy> {
        match self.kind(n)? {
            Kind::Int(i) => Some(i),
            _ => None,
        }
    }

    /// A block: its last expression, with each `let` replaced.
    fn block(
        &self,
        n: Node<'a>,
        names: &Names,
        read: &dyn Fn(Node<'a>, &Names) -> Read<'a>,
    ) -> Read<'a> {
        let mut names = names
            .iter()
            .map(|(&at, t)| (at, copy(t)))
            .collect::<Names>();
        let mut parts = n.children().filter(|c| !c.is_token()).peekable();
        while let Some(part) = parts.next() {
            if parts.peek().is_none() {
                let last = match part.kind() {
                    K::ExprStmt if part.child(K::Semi).is_none() => first(part)?,
                    K::ExprStmt | K::LetStmt => break,
                    _ => part,
                };
                let value = read(last, &names)?;
                return Ok(quote!("(" [value] ")"));
            }
            let simple = part
                .child(K::IdentPat)
                .filter(|p| p.child(K::Mut).is_none());
            let name = simple.and_then(|p| p.child(K::Ident));
            let (K::LetStmt, Some(name)) = (part.kind(), name) else {
                return Err(unread(part));
            };
            let values = part.children().filter(|c| !c.is_token());
            let value = values.last().filter(|v| !v.kind().is_type_node());
            let value = value.filter(|v| v.kind() != K::IdentPat);
            let value = value.ok_or_else(|| unread(part))?;
            // A name for a `bool` or a proof has no value of its own here.
            if self.is_bool(value) && !plain(value) {
                return Err(unread(value));
            }
            let value = self.value(value, &names)?;
            names.insert(name.index(), quote!("(" [value] ")"));
        }
        Err(unread(n))
    }

    /// An `if`, whose condition is decided in the logic.
    fn branch(
        &self,
        n: Node<'a>,
        names: &Names,
        read: &dyn Fn(Node<'a>, &Names) -> Read<'a>,
    ) -> Read<'a> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(condition), Some(yes), Some(no)) = (parts.next(), parts.next(), parts.next())
        else {
            return Err(unread(n));
        };
        if condition.kind() == K::LetExpr {
            let [pattern, value] = self.operands(condition)?;
            self.unambiguous(pattern, names)?;
            let value = self.value(value, names)?;
            let pattern = Tokens::capture(pattern, self.src);
            let (yes, no) = (read(yes, names)?, read(no, names)?);
            return Ok(quote!("(match" [value] "{" [pattern] "=>" [yes] ", _ =>" [no] ", })"));
        }
        let condition = self.proposition(condition, names)?;
        let (yes, no) = (read(yes, names)?, read(no, names)?);
        Ok(quote!("(if _holds: decide!(" [condition] ") {" [yes] "} else {" [no] "})"))
    }

    fn arms(
        &self,
        n: Node<'a>,
        names: &Names,
        read: &dyn Fn(Node<'a>, &Names) -> Read<'a>,
    ) -> Read<'a> {
        let matched = self.within(n, |part| {
            if part.kind() != K::MatchArm {
                return self.value(part, names);
            }
            let parts = part.children().filter(|c| !c.is_token());
            let parts = parts.collect::<Vec<_>>();
            // a guard has no form in the logic's `match`
            let [pattern, value] = parts[..] else {
                return Err(unread(part));
            };
            self.unambiguous(pattern, names)?;
            self.within(part, |c| match c.index() == value.index() {
                true => read(c, names),
                false => Ok(Tokens::capture(c, self.src)),
            })
        })?;
        Ok(quote!("(" [matched] ")"))
    }

    fn matches(&self, n: Node<'a>, names: &Names) -> Read<'a> {
        let value = first(n)?;
        let pattern = n.children().filter(|c| !c.is_token()).nth(1);
        let pattern = pattern.ok_or_else(|| unread(n))?;
        self.unambiguous(pattern, names)?;
        self.within(n, |c| {
            if c.index() == value.index() {
                self.value(c, names)
            } else if c.index() == pattern.index() {
                Ok(Tokens::capture(c, self.src))
            } else {
                self.proposition(c, names)
            }
        })
    }

    /// A pattern may not give a name that what a `let` stands for mentions.
    fn unambiguous(&self, pattern: Node<'a>, names: &Names) -> Result<(), Unread<'a>> {
        let tree = self.tree();
        for at in pattern.index()..pattern.end_index() {
            let part = tree.node(at);
            if part.kind() == K::Ident
                && self.body.locals.contains_key(&at)
                && names.iter().any(|(&of, t)| {
                    let name = part.text(self.src);
                    tree.node(of).text(self.src) != name && t.mentions(name)
                })
            {
                return Err(unread(pattern));
            }
        }
        Ok(())
    }

    /// A call, as what the contract of the function says it returns.
    fn call(&self, n: Node<'a>, names: &Names, proposition: bool) -> Read<'a> {
        let Some(call) = self.body.calls.get(&n.index()) else {
            return Err(unread(n));
        };
        let f = signature(self.sigs, call.function);
        let silent = || Unread {
            at: n,
            called: Some(f.name.clone()),
        };
        if f.logic || f.ret_mode != proverb_types::Mode::Val {
            return Err(silent());
        }
        let args = n.child(K::Args).into_iter().flat_map(Node::children);
        let args = args.filter(|c| !c.is_token());
        let receiver = (n.kind() == K::MethodCall).then(|| first(n)).transpose()?;
        let given = receiver.into_iter().chain(args).collect::<Vec<_>>();
        let taken = f.receiver.iter().map(|_| None);
        let taken = taken.chain(f.params.iter().map(|p| Some(p.decl)));
        let taken = taken.collect::<Vec<_>>();
        if given.len() != taken.len() {
            return Err(silent());
        }
        let world = &self.site.resolved.world;
        let file = world.file(f.file);
        let decl = file.parsed.tree.node(f.node);
        let src = &file.input(f.file);
        let uses = &self.site.resolved.files[f.file.0 as usize].uses;
        let Some(result) = result_name(decl) else {
            return Err(silent());
        };
        let Some((said, whole)) = contract_entries(decl, K::Gives)
            .filter_map(|e| e.proof_annotation())
            .find_map(|p| states(p, result.text(src), src))
            .filter(|&(_, whole)| !whole || proposition)
        else {
            return Err(silent());
        };
        let mut values = Vec::new();
        for (taken, given) in taken.into_iter().zip(given) {
            let value = match self.is_bool(given) && !plain(given) {
                true => return Err(unread(given)),
                false => self.value(given, names)?,
            };
            values.push((taken, quote!("(" [value] ")")));
        }
        let inside = said.index()..said.end_index();
        let tree = &file.parsed.tree;
        // What is about more than models, or gives a name that an argument
        // mentions, cannot be moved here.
        let fixed = inside.clone().any(|at| {
            let part = tree.node(at);
            matches!(
                part.kind(),
                K::SelfUpper | K::SnapExpr | K::FinalExpr | K::Hole
            )
        });
        let bound = uses.within(inside.clone()).iter().any(|u| {
            matches!(u.def, Def::Local(l) if inside.contains(&l.decl)
                && values.iter().any(|(_, v)| v.mentions(tree.node(l.decl).text(src))))
        });
        let paths = parameters::paths(self.site.resolved, self.site.file, f.file, said);
        let (Some(paths), false, false) = (paths, fixed, bound) else {
            return Err(silent());
        };
        let missing = RefCell::new(false);
        let said = Tokens::capture_with(said, src, |at| {
            if let Some(path) = paths.get(&at) {
                return Some(copy(path));
            }
            if tree.node(at).kind() == K::SelfLower {
                let receiver = values.iter().find(|(taken, _)| taken.is_none());
                return receiver.map(|(_, v)| copy(v));
            }
            let Def::Local(l) = uses.within(at..at + 1).first()?.def else {
                return None;
            };
            if l.kind == LocalKind::Generic {
                let i = f.generics.iter().position(|g| g.decl == l.decl);
                let ty = i.and_then(|i| call.arguments.get(i));
                let ty = ty.and_then(|&t| input_type(&self.view, t, self.generics, self.site));
                missing.replace(missing.take() || ty.is_none());
                return ty;
            }
            let value = values.iter().find(|(taken, _)| *taken == Some(l.decl));
            value.map(|(_, v)| copy(v))
        });
        if missing.into_inner() {
            return Err(silent());
        }
        Ok(match whole || !proposition {
            true => quote!("(" [said] ")"),
            false => quote!("((" [said] ") === true)"),
        })
    }
}

/// What the proof type `p` says of `result`: the value that it equals, or the
/// proposition that holds when it is `true`, and whether it is the latter.
fn states<'t>(p: Node<'t>, result: &str, src: &Input<'_>) -> Option<(Node<'t>, bool)> {
    let bare = |n: Node<'t>| {
        let inner = |n: &Node<'t>| (n.kind() == K::ParenExpr).then(|| first(*n).ok()).flatten();
        std::iter::successors(Some(n), inner).last()
    };
    let split = |n: Node<'t>, op: &str| {
        let n = bare(n)?;
        let tokens = n.children().filter(|c| c.is_token());
        let written = tokens.map(|c| c.text(src)).collect::<String>();
        let mut parts = n.children().filter(|c| !c.is_token());
        (n.kind() == K::BinExpr && written == op).then(|| Some((parts.next()?, parts.next()?)))?
    };
    let p = first(p).ok()?;
    if let Some((left, right)) = split(p, "<==>") {
        let (of, truth) = split(left, "===")?;
        let about = of.text(src) == result && truth.text(src) == "true";
        return about.then_some((right, true));
    }
    let (left, right) = split(p, "===")?;
    (left.text(src) == result).then_some((right, false))
}

/// Whether a `bool` is one in the logic too, and no proposition.
fn plain(n: Node<'_>) -> bool {
    match n.kind() {
        K::Lit | K::PathExpr | K::QualifiedExpr | K::FieldExpr => true,
        K::ParenExpr => first(n).is_ok_and(plain),
        _ => false,
    }
}

/// Whether every value of `from` is one of `to`, on every target.
fn holds(to: IntTy, from: IntTy) -> bool {
    // the fewest and the most bits that it has
    let width = |i: IntTy| match i {
        IntTy::I8 | IntTy::U8 => (8, 8),
        IntTy::I16 | IntTy::U16 => (16, 16),
        IntTy::I32 | IntTy::U32 => (32, 32),
        IntTy::I64 | IntTy::U64 => (64, 64),
        IntTy::I128 | IntTy::U128 => (128, 128),
        IntTy::Isize | IntTy::Usize => (32, 64),
    };
    let signed = |i: IntTy| {
        use IntTy::*;
        matches!(i, I8 | I16 | I32 | I64 | I128 | Isize)
    };
    let (least, most) = (width(to).0, width(from).1);
    match (signed(from), signed(to)) {
        _ if from == to => true,
        (true, true) | (false, false) => most <= least,
        (false, true) => most < least,
        (true, false) => false,
    }
}

fn copy(tokens: &Tokens) -> Tokens {
    quote!([tokens])
}

fn unread(at: Node<'_>) -> Unread<'_> {
    Unread { at, called: None }
}

fn first(n: Node<'_>) -> Result<Node<'_>, Unread<'_>> {
    let mut parts = n.children().filter(|c| !c.is_token());
    parts.next().ok_or_else(|| unread(n))
}
