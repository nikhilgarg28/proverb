//! The place that a value leads to (`ops.deref`, RFC 0229): `*x`, and the
//! steps that a dot or an index leaves out (`ops.deref.auto`, RFC 0229).
//!
//! A step is a call of `Deref::deref`, recorded where [`step_site`] says.
//! The steps of one dot are recorded there in order. The site stands for
//! the place that the last one yields.
//! What changes the place, once it is known to, makes it a call of
//! `DerefMut::deref_mut` ([`Fcx::change_steps`]).

use super::{Fcx, first_expr, is_expr, segments};
use crate::codes;
use crate::defaults::mentions;
use crate::items::{FnId, Generic, GenericKind, ImplId, Mode, TraitApplication};
use crate::ty::{FastMap, Kind, Std, Store, Ty};
use proverb_resolve::{Def, FileId, ItemKind};
use proverb_syntax::diag::{Edit, Help};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The traits of `std::ops`, each with its method.
const DEREF: (&str, &str) = ("Deref", "deref");
const DEREF_MUT: (&str, &str) = ("DerefMut", "deref_mut");

/// What `*x` is for an `x` of some type.
enum Lead {
    To(Leading),
    /// the type does not implement the trait
    None,
    /// which implementation it has depends on a type not known yet
    Undetermined,
    /// the type is not known to this stage, or an error is reported
    Unknown,
}

/// The place that a member of the trait yields.
struct Leading {
    member: FnId,
    /// the trait at these types
    application: Vec<Ty>,
    /// the type of the value there, as the implementation states it. An
    /// implementation is found by the head of the type alone, so it is known
    /// before the arguments are.
    target: Option<Ty>,
}

/// The steps made at one place of the body.
#[derive(Clone, Debug)]
pub(super) struct Step {
    /// the type that each step goes from, in order: one at least
    from: Vec<Ty>,
    /// the type of the place that the last one yields
    pub(super) to: Ty,
}

impl Step {
    /// The types of the places between the first value and the last place.
    pub(super) fn between(&self) -> &[Ty] {
        &self.from[1..]
    }
}

/// How many steps a dot or an index leaves out at most (`ops.deref.limit`).
const STEPS: usize = 128;

/// The types that a value leads to, one after the other, found as far as
/// they were asked for.
struct Way {
    /// the type of the value, then the one each step leads to
    types: Vec<Ty>,
    /// the steps between them
    steps: Vec<Leading>,
    end: Option<End>,
}

/// Why a way goes no further than its last type.
#[derive(Clone, Copy, PartialEq)]
enum End {
    /// the type leads nowhere, or is not known to this stage
    Last,
    /// which implementation the type has is not known yet
    Undetermined,
    /// its next type is one that was there before
    Itself,
    /// it has as many steps as are allowed
    Limit,
}

pub(super) type Steps = FastMap<u32, Step>;

/// What a method's name is on a receiver (`ops.deref.dot`).
pub(super) enum Dot {
    /// a method of this type: that of the receiver, or of what it leads to
    Of(Ty),
    /// a method of what the receiver leads to, whose receiver is written
    /// with this type, of the receiver or on the way from it
    /// (`fn.method.receiver`)
    Written(Written, Ty),
    /// an error is reported
    Error,
}

pub(super) struct Written {
    pub(super) method: FnId,
    /// the trait's implementation that has it
    pub(super) owner: Option<ImplId>,
    /// the trait at these types, where a bound gives the method
    pub(super) application: Option<Vec<Ty>>,
    /// the type whose method it is
    pub(super) of: Ty,
}

/// Where the call that the step of `n` makes is recorded: at `*x` itself,
/// and at the dot or the bracket that leaves it out.
pub(crate) fn step_site(n: Node<'_>) -> Node<'_> {
    match n.kind() {
        K::FieldExpr | K::MethodCall => n.child(K::Dot),
        K::IndexExpr => n.child(K::LBracket),
        _ => None,
    }
    .unwrap_or(n)
}

/// An implicit dereference needs a call site distinct from the expression
/// that produced the reference (which can itself be a call or a step).
pub(crate) fn coercion_site(n: Node<'_>) -> Option<Node<'_>> {
    n.child(match n.kind() {
        K::RefExpr => K::Amp,
        K::PathExpr => K::PathSeg,
        K::CallExpr | K::MethodCall => K::Args,
        K::ParenExpr => K::LParen,
        K::WithPerms => K::Hash,
        _ => return None,
    })
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// A failed probe must leave the next candidate the original variables.
    /// Save only the open parts of the two types.
    pub(super) fn try_unify(&mut self, a: Ty, b: Ty) -> bool {
        if a == b {
            return true;
        }
        let mut saved = Vec::new();
        if !self.tys.settled(a) || !self.tys.settled(b) {
            let mut todo = vec![a, b];
            while let Some(t) = todo.pop() {
                let t = self.shallow(t);
                if self.tys.settled(t) {
                    continue;
                }
                if let Kind::Var(v) = self.kind(t) {
                    saved.push((v, self.vars[v as usize]));
                } else {
                    todo.extend(self.kind(t).parts(|l| self.tys.list(l)));
                }
            }
        }
        if self.unify(a, b) {
            return true;
        }
        for (v, var) in saved {
            self.vars[v as usize] = var;
        }
        false
    }

    /// An exclusive borrow may be followed to a shared target. The
    /// written borrow still needs a mutable place.
    pub(super) fn borrow_mode_fits(&self, n: Node<'r>, written: Mode, mode: Mode) -> bool {
        written == mode
            || written == Mode::Mut
                && mode == Mode::Shr
                && coercion_site(n).is_some_and(|s| self.steps.contains_key(&s.index()))
    }

    /// Check a reference where the context asks for a borrow. Keep the
    /// original place's type and record only steps that led to a match.
    pub(super) fn check_borrow(
        &mut self,
        n: Node<'r>,
        inner: Node<'r>,
        mode: Mode,
        exp: Option<&super::Exp<'r>>,
    ) -> Ty {
        let mutable = mode == Mode::Mut || n.kind() == K::RefExpr && n.child(K::Mut).is_some();
        let Some(expected) = exp.filter(|_| !self.logic && mode != Mode::Val) else {
            return self.check_place(inner, exp, mutable);
        };
        let want = self.resolved_type(expected.ty);
        let Some(site) = coercion_site(n).filter(|_| {
            !matches!(
                self.kind(self.shallow(want)),
                Kind::Var(_) | Kind::Error | Kind::Unknown
            )
        }) else {
            return self.check_place(inner, exp, mutable);
        };
        // The call's result constrains its generic arguments before we
        // check the first argument. Its actual result can still need steps,
        // so defer the ordinary type comparison until after the search.
        let call = Self::borrow_source(inner);
        let saved = self.call_expected;
        if matches!(call.kind(), K::CallExpr | K::MethodCall) {
            self.call_expected = Some((call.index(), want));
        }
        let found = self.check_place(inner, None, mutable);
        self.call_expected = saved;
        let start = self.shallow(found);
        if start == want {
            return found;
        }
        if matches!(
            self.kind(start),
            Kind::Adt(..) | Kind::Std(Std::Static, _) | Kind::Param(_) | Kind::Associated(..)
        ) && (n.index() != inner.index() || self.borrowed(inner).is_some())
        {
            let (way, fits) = self.way(start, |s, ty| s.try_unify(ty, want));
            if fits {
                if way.steps.is_empty() {
                    return found;
                }
                let to = self.go(site, inner, found, &way, way.steps.len());
                if self.keeps(site) {
                    self.exprs.push((site.index(), to));
                }
                if mode == Mode::Mut {
                    self.change_steps(&[site], inner, "borrowed by `&mut`");
                }
                return to;
            }
            if matches!(way.end, Some(End::Itself | End::Limit)) && self.no_end(n, inner, &way) {
                return self.error_ty();
            }
        }
        self.expect(inner, found, exp);
        found
    }

    /// What a type leads to: a type parameter by its bounds, any other by an
    /// implementation.
    fn lead(&mut self, ty: Ty, (interface, member): (&str, &str)) -> Lead {
        let ty = self.resolved_type(ty);
        let ty = self.zonk(ty);
        match self.kind(ty) {
            Kind::Unknown | Kind::Error | Kind::Never => return Lead::Unknown,
            Kind::Var(i) if self.vars[i as usize].kind == super::VarKind::Any => {
                return Lead::Undetermined;
            }
            Kind::Adt(..) | Kind::Std(Std::Static, _) | Kind::Param(_) | Kind::Associated(..) => {}
            _ => return Lead::None,
        }
        let Some(id) = self.cx.reader.std().std_item("ops", interface) else {
            return Lead::None;
        };
        let sigs = self.cx.sigs;
        let kind = self.kind(ty);
        if matches!(kind, Kind::Param(_) | Kind::Associated(..)) {
            let bound = self
                .bound_methods(ty, member)
                .into_iter()
                .find(|(_, b)| b.interface == id);
            return bound.map_or(Lead::None, |(fid, b)| {
                Lead::To(Leading {
                    member: fid,
                    application: [vec![b.receiver], b.arguments].concat(),
                    target: None,
                })
            });
        }
        let mut found = None;
        let declared = sigs.impls_of_trait.get(&id).into_iter();
        for imp in declared.flat_map(|all| all.for_receiver(kind)) {
            let imp = &sigs.impls[imp.0 as usize];
            let mut arguments = vec![None; imp.generics.len()];
            if crate::founded::matches(&self.tys, imp.self_ty, ty, &mut arguments) {
                found = Some((imp, arguments));
            } else if crate::coherence::receiver_may_match(sigs, &self.tys, imp.self_ty, ty) {
                return Lead::Undetermined;
            }
        }
        let methods = sigs.traits.get(&id).map_or(&[][..], |tr| &tr.methods);
        let method = methods
            .iter()
            .find(|f| sigs.fns[f.0 as usize].name == member);
        let (Some(&member), Some((imp, arguments))) = (method, found) else {
            return Lead::None;
        };
        let arguments: Option<Vec<Ty>> = arguments.into_iter().collect();
        let target = (imp.associated_value("Target").zip(arguments))
            .map(|(value, arguments)| self.tys.subst(value, &arguments));
        Lead::To(Leading {
            member,
            application: vec![ty],
            target,
        })
    }

    /// The type of the place that a member of `Deref` yields.
    fn target(&mut self, to: &Leading) -> Ty {
        let target = to.target.unwrap_or_else(|| {
            let ret = self.cx.sigs.fns[to.member.0 as usize].ret;
            self.tys.subst(ret, &to.application)
        });
        self.resolved_type(target)
    }

    /// What a type leads to, where that is known.
    fn led(&mut self, ty: Ty) -> Option<Ty> {
        match self.lead(ty, DEREF) {
            Lead::To(to) => Some(self.target(&to)),
            _ => None,
        }
    }

    /// Makes the steps that `n` writes or leaves out, from `base` of the
    /// type `from`: the type of the place that the last one yields.
    fn step(&mut self, n: Node<'r>, base: Node<'r>, from: Ty, steps: &[Leading]) -> Ty {
        let site = step_site(n);
        let mut made = Vec::with_capacity(steps.len());
        let mut to = from;
        for leading in steps {
            self.call_signature(
                site,
                leading.member,
                site,
                &[],
                Some((to, base)),
                Some(&leading.application),
            );
            made.push(to);
            to = self.target(leading);
        }
        self.steps.insert(n.index(), Step { from: made, to });
        if self.cx.locals && site.index() != n.index() {
            self.exprs.push((site.index(), to));
        }
        to
    }

    /// Goes one type further on a way. False at its end.
    fn further(&mut self, way: &mut Way) -> bool {
        if way.end.is_some() {
            return false;
        }
        let from = *way.types.last().expect("a way starts somewhere");
        let end = match self.lead(from, DEREF) {
            Lead::None | Lead::Unknown => End::Last,
            Lead::Undetermined => End::Undetermined,
            Lead::To(leading) => {
                let to = self.target(&leading);
                let to = self.zonk(to);
                if way.types.contains(&to) {
                    End::Itself
                } else if way.steps.len() == STEPS {
                    End::Limit
                } else {
                    way.types.push(to);
                    way.steps.push(leading);
                    return true;
                }
            }
        };
        way.end = Some(end);
        false
    }

    /// The way from `ty`, up to the first type that `fits`, and whether
    /// there is one.
    fn way(&mut self, ty: Ty, mut fits: impl FnMut(&mut Self, Ty) -> bool) -> (Way, bool) {
        let ty = self.zonk(ty);
        let mut way = Way {
            types: vec![ty],
            steps: vec![],
            end: None,
        };
        loop {
            let last = *way.types.last().expect("a way starts somewhere");
            if fits(self, last) {
                return (way, true);
            }
            if !self.further(&mut way) {
                return (way, false);
            }
        }
    }

    /// Makes the steps of a way up to its type `at`, which is returned.
    fn go(&mut self, n: Node<'r>, base: Node<'r>, ty: Ty, way: &Way, at: usize) -> Ty {
        if at == 0 {
            return ty;
        }
        self.step(n, base, ty, &way.steps[..at])
    }

    /// Reports a way with no end, on which nothing was found. True if that
    /// is so, or if the type of `base` itself has to be known first.
    fn no_end(&mut self, n: Node<'r>, base: Node<'r>, way: &Way) -> bool {
        let first = self.show(way.types[0]);
        let (message, label) = match way.end {
            Some(End::Undetermined) if way.steps.is_empty() => {
                self.type_not_known(base);
                return true;
            }
            Some(End::Itself) => {
                let last = self.show(*way.types.last().expect("a way starts somewhere"));
                (
                    format!("`{last}` leads to itself"),
                    format!("looked for from `{first}` on"),
                )
            }
            Some(End::Limit) => (
                format!("nothing was found in {STEPS} steps from `{first}`"),
                "each type on the way leads to another".to_string(),
            ),
            _ => return false,
        };
        let at = n.child(K::Ident).unwrap_or(n);
        let note = if matches!(n.kind(), K::FieldExpr | K::MethodCall | K::IndexExpr) {
            "a dot and an index look at the type of the value, then at the one that its `Deref` leads to, and so on"
        } else {
            "a borrow follows `Deref` until it reaches the expected type"
        };
        self.report(
            Diagnostic::new(codes::GENERIC_REQUIREMENT, message, at.span(), label).note(note),
        );
        true
    }

    /// `*x`. The prefix on a name that a borrow made, or on a
    /// call that returns a borrow, is the value there (`refs.value`). Until
    /// such a name is a reference, it stands for that value itself, so the
    /// prefix changes nothing.
    pub(super) fn deref(&mut self, n: Node<'r>) -> Ty {
        let Some(mut base) = first_expr(n) else {
            return self.unknown();
        };
        // in `**b` for a borrow `b`, the inner star is none of its own in
        // logical code: `b` is the value there
        if self.logic
            && self.same_place(base)
            && let Some(borrow) = first_expr(base)
        {
            base = borrow;
        }
        if n.child(K::DotStar).is_some() {
            return self.star_behind(n);
        }
        let from = self.check_place(base, None, self.mutable_place == Some(n.index()));
        if self.logic {
            self.step_in_logic(n, base, from);
            return self.error_ty();
        }
        if self.same_place(n) {
            return from;
        }
        match self.lead(from, DEREF) {
            Lead::To(leading) => self.step(n, base, from, &[leading]),
            Lead::Undetermined => self.type_not_known(base),
            Lead::Unknown => {
                if self.kind(from) == Kind::Error {
                    return self.error_ty();
                }
                self.absorb(from);
                self.unknown()
            }
            Lead::None => {
                let shown = self.show(from);
                let mark = n.child(K::Star).unwrap_or(n);
                let mut d = Diagnostic::new(
                    codes::GENERIC_REQUIREMENT,
                    format!("`{shown}` does not implement `Deref`"),
                    mark.span(),
                    format!("`*` on `{shown}`"),
                )
                .note("`*x` is the value that `x` leads to, as a `Box` or a `Ref` does");
                if self.root(base).is_some_and(|(_, l)| l.mode != Mode::Val) {
                    let name = self.source(base);
                    d = d.help(format!(
                        "`{name}` is the place it was lent, so write `{name}`"
                    ));
                }
                self.report(d);
                self.error_ty()
            }
        }
    }

    /// `x.*`, which is no form of the language (`ops.deref.written`).
    fn star_behind(&mut self, n: Node<'r>) -> Ty {
        let mut edits = Vec::new();
        let mut base = n;
        while base.kind() == K::DerefExpr
            && let (Some(star), Some(e)) = (base.child(K::DotStar), first_expr(base))
        {
            edits.push(Edit {
                span: star.span(),
                replacement: String::new(),
            });
            base = e;
        }
        self.check(base, None);
        let stars = "*".repeat(edits.len());
        // what follows binds tighter than the prefix
        let followed = n.parent().is_some_and(|p| {
            matches!(
                p.kind(),
                K::FieldExpr | K::MethodCall | K::IndexExpr | K::CallExpr | K::TryExpr
            ) && first_expr(p).is_some_and(|e| e.index() == n.index())
        });
        let (open, close) = if followed { ("(", ")") } else { ("", "") };
        edits[0].replacement = close.to_string();
        let start = n.span().start;
        edits.push(Edit {
            span: Span::new(start, start),
            replacement: format!("{open}{stars}"),
        });
        edits.reverse();
        let text = self.source(base);
        let mut d = Diagnostic::new(
            codes::MISMATCH,
            "`*` is written before the value, not behind it",
            n.span(),
            "the value that this leads to",
        );
        d.help.push(Help {
            text: format!("write `{open}{stars}{text}{close}`"),
            edits,
        });
        self.report(d);
        self.error_ty()
    }

    /// Whether `n` is `*x` for an `x` that is a borrow (`borrowed`). It is
    /// the place of `x`.
    pub(super) fn same_place(&self, n: Node<'r>) -> bool {
        n.kind() == K::DerefExpr
            && n.child(K::Star).is_some()
            && first_expr(n).is_some_and(|base| self.borrowed(base).is_some())
    }

    fn borrow_source(mut e: Node<'r>) -> Node<'r> {
        while matches!(e.kind(), K::ParenExpr | K::WithPerms)
            && let Some(inner) = first_expr(e)
        {
            e = inner;
        }
        e
    }

    /// The mode of the borrow that `e` is, if it is one: a name bound by `&`
    /// or `&mut`, or a call that returns by one. A permission is none. What
    /// a call returns by is known once the call is checked.
    pub(super) fn borrowed(&self, e: Node<'r>) -> Option<Mode> {
        let e = Self::borrow_source(e);
        let mode = match e.kind() {
            K::PathExpr => {
                let (_, local) = self.root(e)?;
                if local.origin == super::Origin::ContractPermission {
                    return None;
                }
                local.mode
            }
            K::CallExpr | K::MethodCall if !self.is_element(e) => self.selected_mode(e)?,
            _ => return None,
        };
        (mode != Mode::Val).then_some(mode)
    }

    /// `fn.method.receiver`: the type `written` for `self` is that of the
    /// methods, `of`, or leads to it.
    pub(super) fn receiver_leads(&mut self, at: Span, written: Ty, of: Ty) {
        let of = self.resolved_type(of);
        if self.resolved_type(written) == of {
            return;
        }
        let target = match self.lead(written, DEREF) {
            Lead::To(to) => Some(self.target(&to)),
            Lead::Unknown => return,
            Lead::None | Lead::Undetermined => None,
        };
        if target.is_some_and(|t| self.resolved_type(t) == of) {
            return;
        }
        let (shown, wanted) = (self.show(written), self.show(of));
        let label = match target {
            Some(target) => format!("`{shown}` leads to a `{}`", self.show(target)),
            None => format!("`{shown}` does not implement `Deref`"),
        };
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                format!("`self` must be a `{wanted}`, or of a type that leads to one"),
                at,
                label,
            )
            .help(
                "write `self`, `&self` or `&mut self`, or take the value as an ordinary parameter",
            ),
        );
    }

    /// `ops.deref.logic`: a step is runtime code. The type may have a logic
    /// fn for the value it leads to.
    fn step_in_logic(&mut self, n: Node<'r>, base: Node<'r>, from: Ty) {
        if self.same_place(n) {
            let name = self.source(base);
            self.report(
                Diagnostic::new(
                    codes::RUNTIME_CALL_IN_LOGIC,
                    "logical code names a borrowed value without `*`",
                    n.span(),
                    "here the name stands for the value",
                )
                .help(format!("write `{name}`")),
            );
            return;
        }
        let mut d = Diagnostic::new(
            codes::RUNTIME_CALL_IN_LOGIC,
            "logical code cannot follow a value with `*`",
            n.span(),
            "this step runs `Deref::deref`",
        );
        let from = self.zonk(from);
        let (of, snapshot) = match self.kind(from) {
            Kind::Std(Std::Snap, l) => (self.tys.at(l, 0), true),
            _ => (from, false),
        };
        if let Some(name) = self.logic_value(of) {
            let mut value = self.source(base).to_string();
            if !snapshot {
                value = format!("snap!({value})");
            }
            d = d.help(format!("write `{name}({value})`"));
        }
        self.report(d);
    }

    /// The logic fn of a type that gives the value it leads to, from its
    /// snapshot, as `Box::value`.
    fn logic_value(&mut self, ty: Ty) -> Option<String> {
        let ty = self.zonk(ty);
        let Kind::Adt(adt, _) = self.kind(ty) else {
            return None;
        };
        let target = self.led(ty)?;
        let (from, to) = (self.snap(ty), self.snap(target));
        let sigs = self.cx.sigs;
        for imp in sigs.impls_of.get(&adt).into_iter().flatten() {
            let imp = &sigs.impls[imp.0 as usize];
            if imp.interface.is_some() {
                continue;
            }
            for &fid in &imp.methods {
                let f = &sigs.fns[fid.0 as usize];
                // `x: Snap<Self>`, or the same type written for `self`
                let taken = match (f.receiver, f.params.as_slice()) {
                    (None, [p]) => p.ty,
                    (Some(_), []) => match f.written_receiver.or(f.self_ty) {
                        Some(ty) => ty,
                        None => continue,
                    },
                    _ => continue,
                };
                if !f.logic || !self.visible(f.vis, f.visibility_file) {
                    continue;
                }
                let mut found = vec![None; f.generics.len()];
                if !crate::founded::matches(&self.tys, imp.self_ty, ty, &mut found) {
                    continue;
                }
                let arguments: Vec<Ty> = (found.into_iter())
                    .map(|t| t.unwrap_or(self.common.unknown))
                    .collect();
                let given = self.tys.subst(taken, &arguments);
                let given = self.resolved_type(given);
                let result = self.tys.subst(f.ret, &arguments);
                if given == from && self.resolved_type(result) == to {
                    return Some(format!("{}::{}", sigs.adts[&adt].name, f.name));
                }
            }
        }
        None
    }

    fn type_not_known(&mut self, base: Node<'r>) -> Ty {
        let name = self.source(base);
        self.report(
            Diagnostic::new(
                codes::UNDETERMINED_TYPE,
                format!("the type of `{name}` is not known here"),
                base.span(),
                "what it leads to depends on its type",
            )
            .help("State its type in full where the value is bound."),
        );
        self.error_ty()
    }

    // ---- the dot and the index -------------------------------------------

    /// `x.f` (`ops.deref.auto`): the first type that has the field, from `ty`
    /// of `x` on. Where none has one that is visible here, the first with
    /// one that is not is the one meant, and its use says so. None if an
    /// error is reported.
    pub(super) fn field_of_step(
        &mut self,
        n: Node<'r>,
        base: Node<'r>,
        ty: Ty,
        name: &str,
    ) -> Option<Ty> {
        if self.logic || self.has_field(ty, name) {
            return Some(ty);
        }
        let (way, found) = self.way(ty, |s, t| s.has_field(t, name));
        let last = way.types.len() - 1;
        // `found` may be a type that no step leaves, without such a field
        let named = (way.types.iter()).position(|&t| self.names_field(t, name));
        let at = if found && self.names_field(way.types[last], name) {
            last
        } else if let Some(hidden) = named {
            hidden
        } else if !found && self.no_end(n, base, &way) {
            return None;
        } else {
            last
        };
        Some(self.go(n, base, ty, &way, at))
    }

    /// Whether a type has a field of this name, visible here or not. A type
    /// that is not known yet may have one.
    fn names_field(&mut self, ty: Ty, name: &str) -> bool {
        match self.kind(ty) {
            Kind::Adt(id, _) => self.cx.sigs.adts[&id].fields.iter().any(|f| f.name == name),
            Kind::Tuple(..) | Kind::Var(_) => true,
            _ => false,
        }
    }

    /// Whether a type has a field that is visible here. One that no step
    /// leaves counts as having it.
    fn has_field(&mut self, ty: Ty, name: &str) -> bool {
        match self.kind(ty) {
            Kind::Adt(id, _) => {
                let adt = &self.cx.sigs.adts[&id];
                (adt.fields.iter()).any(|f| f.name == name && self.visible(f.vis, adt.file))
            }
            Kind::Std(Std::Static, _) | Kind::Param(_) | Kind::Associated(..) | Kind::Var(_) => {
                false
            }
            _ => true,
        }
    }

    /// `x.m(..)` (`ops.deref.auto`): the first type that has the method, from
    /// that of `x` on. A type has those whose receiver is written with it
    /// too, of a type further on. Where none has one, the first with a
    /// method whose bounds do not hold is the one meant, and its call says
    /// which.
    pub(super) fn method_of_step(
        &mut self,
        n: Node<'r>,
        recv: Node<'r>,
        ty: Ty,
        name: &str,
    ) -> Dot {
        if self.logic {
            return Dot::Of(ty);
        }
        let start = self.zonk(ty);
        let mut way = Way {
            types: vec![start],
            steps: vec![],
            end: None,
        };
        if !self.further(&mut way) && way.end == Some(End::Last) {
            return Dot::Of(ty);
        }
        let mut at = 0;
        loop {
            let here = way.types[at];
            // any other type has what it has: no step leaves it
            let leaves = matches!(
                self.kind(here),
                Kind::Adt(..)
                    | Kind::Param(_)
                    | Kind::Associated(..)
                    | Kind::Std(Std::Static, _)
                    | Kind::Var(_)
            );
            if !leaves || self.has_method(here, name, true) {
                return Dot::Of(self.go(n, recv, ty, &way, at));
            }
            let mut of = at + 1;
            while of < way.types.len() || self.further(&mut way) {
                if let Some(written) = self.written_method(here, way.types[of], name) {
                    let receiver = self.go(n, recv, ty, &way, at);
                    return Dot::Written(written, receiver);
                }
                of += 1;
            }
            at += 1;
            if at == way.types.len() {
                break;
            }
        }
        let unmet = (0..at).find(|&i| self.has_method(way.types[i], name, false));
        if unmet.is_none() && self.no_end(n, recv, &way) {
            return Dot::Error;
        }
        Dot::Of(self.go(n, recv, ty, &way, unmet.unwrap_or(at - 1)))
    }

    /// Whether a type has a method that a value of it can call here:
    /// visible, and with bounds that hold if `holds` asks for that. A method
    /// of a trait to import counts, and its call says so.
    fn has_method(&mut self, ty: Ty, name: &str, holds: bool) -> bool {
        let sigs = self.cx.sigs;
        if sigs.derived_methods.contains_key(name)
            || sigs
                .blanket_methods(name)
                .is_some_and(|ms| ms.iter().any(|&m| !holds || self.method_holds(ty, m)))
        {
            return true;
        }
        let ty = self.zonk(ty);
        let adt = match self.kind(ty) {
            Kind::Adt(adt, _) => adt,
            Kind::Param(_) | Kind::Associated(..) => {
                return (self.bound_methods(ty, name).iter())
                    .any(|(f, _)| sigs.fns[f.0 as usize].receiver.is_some());
            }
            kind => {
                let methods = sigs.primitive_methods.get(&kind.method_key());
                let methods = methods.and_then(|m| m.get(name)).into_iter().flatten();
                return methods.copied().any(|(fid, owner)| {
                    let f = &sigs.fns[fid.0 as usize];
                    let head = (owner.or(f.owner)).map(|imp| sigs.impls[imp.0 as usize].self_ty);
                    f.receiver.is_some()
                        && self.visible(f.vis, f.visibility_file)
                        && head.is_none_or(|head| {
                            crate::coherence::receiver_may_match(sigs, &self.tys, head, ty)
                        })
                });
            }
        };
        let applies = |s: &Self, imp: ImplId| {
            let head = sigs.impls[imp.0 as usize].self_ty;
            crate::coherence::receiver_may_match(sigs, &s.tys, head, ty)
        };
        let methods = sigs.adt_methods.get(&adt).and_then(|m| m.get(name));
        for &(imp, (fid, owner)) in methods.into_iter().flatten() {
            let f = &sigs.fns[fid.0 as usize];
            if f.receiver.is_some()
                && self.visible(f.vis, f.visibility_file)
                && applies(self, imp)
                && (!holds || self.method_holds(ty, (fid, owner)))
            {
                return true;
            }
        }
        // a member of a trait whose functions are not declared to this stage
        (sigs.impls_of.get(&adt).into_iter().flatten()).any(|&imp| {
            let interface = sigs.impls[imp.0 as usize].interface.as_ref();
            interface.is_some_and(|(def, _)| match def {
                Def::Item(id) => {
                    sigs.impls[imp.0 as usize].interface_args.is_none()
                        && (sigs.interface_fns.get(id))
                            .is_some_and(|fns| fns.iter().any(|f| f == name))
                }
                _ => true,
            }) && applies(self, imp)
        })
    }

    /// Whether the bounds of a method, or of the implementation that gives
    /// it, hold for a receiver of the type `ty`. What this stage cannot
    /// tell counts as held: the call then reports it.
    pub(super) fn method_holds(&mut self, ty: Ty, (fid, owner): (FnId, Option<ImplId>)) -> bool {
        let sigs = self.cx.sigs;
        let f = &sigs.fns[fid.0 as usize];
        let free = |g: &Generic| {
            g.kind != GenericKind::Type
                || (g.maybe_linear && g.maybe_local && !g.copy && !g.logical)
        };
        if let Some(owner) = owner {
            let imp = &sigs.impls[owner.0 as usize];
            let Some((Def::Item(interface), _)) = imp.interface else {
                return true;
            };
            if (imp.interface_args.as_ref()).is_none_or(|a| !a.is_empty())
                || (imp.bounds.is_empty() && imp.generics.iter().all(free))
            {
                return true;
            }
            let goal = TraitApplication {
                interface,
                receiver: ty,
                arguments: vec![],
            };
            return self.may_hold((f.file, &[]), &[], &[goal]);
        }
        let Some(head) = f.self_ty else {
            return true;
        };
        let mut found = vec![None; f.generics.len()];
        let mut open = Vec::new();
        self.open_parts(ty, &mut open);
        if !open.is_empty() || !crate::founded::matches(&self.tys, head, ty, &mut found) {
            return true;
        }
        // a parameter of the method itself is not known before the call
        let (mut generics, mut arguments) = (Vec::new(), Vec::new());
        for (g, t) in f.generics.iter().zip(&found) {
            if let Some(t) = t
                && !free(g)
            {
                generics.push(g.clone());
                arguments.push(*t);
            }
        }
        let known = |s: &Self, t: Ty| {
            (found.iter().enumerate()).all(|(i, a)| a.is_some() || !mentions(&s.tys, t, i as u32))
        };
        let bounds: Vec<&TraitApplication> = (f.bounds.iter())
            .filter(|b| known(self, b.receiver) && b.arguments.iter().all(|&t| known(self, t)))
            .collect();
        let at: Vec<Ty> = (found.iter())
            .map(|t| t.unwrap_or(self.common.unknown))
            .collect();
        let bounds: Vec<TraitApplication> = (bounds.into_iter())
            .map(|b| TraitApplication {
                interface: b.interface,
                receiver: self.tys.subst(b.receiver, &at),
                arguments: b
                    .arguments
                    .iter()
                    .map(|&t| self.tys.subst(t, &at))
                    .collect(),
            })
            .collect();
        (generics.is_empty() && bounds.is_empty())
            || self.may_hold((f.file, &generics), &arguments, &bounds)
    }

    fn may_hold(
        &self,
        generics: (FileId, &[Generic]),
        arguments: &[Ty],
        required: &[TraitApplication],
    ) -> bool {
        let evidence = crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            generics,
            arguments,
            required,
        );
        !matches!(evidence, Ok(crate::queries::CallEvidence::Missing(_)))
    }

    /// The method of `target` that a receiver written `self: Ref<k, Self>`
    /// makes a method of `Ref`, for a receiver of the type `ty`.
    fn written_method(&mut self, ty: Ty, target: Ty, name: &str) -> Option<Written> {
        let sigs = self.cx.sigs;
        let (ty, target) = (self.zonk(ty), self.zonk(target));
        let of_target = |(method, owner)| Written {
            method,
            owner,
            application: None,
            of: target,
        };
        let candidates: Vec<Written> = match self.kind(target) {
            Kind::Adt(adt, _) => (sigs.adt_methods.get(&adt))
                .and_then(|m| m.get(name))
                .into_iter()
                .flatten()
                .map(|&(_, method)| of_target(method))
                .collect(),
            Kind::Param(_) | Kind::Associated(..) => (self.bound_methods(target, name))
                .into_iter()
                .map(|(method, b)| Written {
                    application: Some([vec![b.receiver], b.arguments].concat()),
                    ..of_target((method, None))
                })
                .collect(),
            kind => (sigs.primitive_methods.get(&kind.method_key()))
                .and_then(|m| m.get(name))
                .into_iter()
                .flatten()
                .map(|&method| of_target(method))
                .collect(),
        };
        candidates.into_iter().find(|candidate| {
            let f = &sigs.fns[candidate.method.0 as usize];
            f.receiver.is_some()
                && !f.logic
                && self.visible(f.vis, f.visibility_file)
                && f.written_receiver.is_some_and(|written| {
                    matches!((self.tys.kind(written), self.kind(ty)),
                        (Kind::Adt(a, _), Kind::Adt(b, _)) if a == b)
                        && crate::coherence::receiver_may_match(sigs, &self.tys, written, ty)
                })
        })
    }

    /// `x[i]` (`ops.deref.auto`): the first type that is indexed, from `ty` of
    /// `x` on. A range is a part of an array or a slice only. None if an
    /// error is reported.
    pub(super) fn index_of_step(
        &mut self,
        n: Node<'r>,
        base: Node<'r>,
        ty: Ty,
        range: bool,
    ) -> Option<Ty> {
        if self.logic || self.has_index(ty, range) {
            return Some(ty);
        }
        let (way, found) = self.way(ty, |s, t| s.has_index(t, range));
        if !found && self.no_end(n, base, &way) {
            return None;
        }
        Some(self.go(n, base, ty, &way, way.types.len() - 1))
    }

    /// Whether brackets index a type itself, by some type of index. One that
    /// no step leaves counts as indexed.
    fn has_index(&mut self, ty: Ty, range: bool) -> bool {
        let sigs = self.cx.sigs;
        let index = self.cx.reader.std().std_item("ops", "Index");
        match self.kind(ty) {
            Kind::Adt(..) | Kind::Param(_) | Kind::Associated(..) | Kind::Var(_) if range => false,
            Kind::Adt(adt, _) => (sigs.impls_of.get(&adt).into_iter().flatten()).any(|i| {
                let imp = &sigs.impls[i.0 as usize];
                matches!(&imp.interface, Some((Def::Item(t), _)) if Some(*t) == index)
                    && crate::coherence::receiver_may_match(sigs, &self.tys, imp.self_ty, ty)
            }),
            Kind::Param(_) | Kind::Associated(..) => {
                (self.bound_methods(ty, "index").iter()).any(|(_, b)| Some(b.interface) == index)
            }
            Kind::Std(Std::Static, _) | Kind::Var(_) => false,
            _ => true,
        }
    }

    // ---- places ----------------------------------------------------------

    /// The steps on the way to a place, the last one first. The step that a
    /// call leaves out before its receiver is the call's.
    pub(super) fn steps_to(&self, mut place: Node<'r>) -> Vec<Node<'r>> {
        let mut out = Vec::new();
        loop {
            if place.kind() != K::MethodCall && self.steps.contains_key(&place.index()) {
                out.push(place);
            }
            match first_expr(place) {
                Some(inner) if self.leads_through(place) => place = inner,
                _ => return out,
            }
        }
    }

    /// Whether a place is a part of what its first operand names, or is
    /// reached through it.
    pub(super) fn leads_through(&self, n: Node<'r>) -> bool {
        matches!(
            n.kind(),
            K::FieldExpr | K::IndexExpr | K::DerefExpr | K::ParenExpr | K::WithPerms | K::ByExpr
        ) || self.is_element(n)
    }

    /// Check the explicit place steps for a proposed edit without
    /// replacing the shared accessor calls recorded for the program.
    pub(super) fn mutable_steps_available(&mut self, place: Node<'r>) -> bool {
        self.steps_to(place).into_iter().all(|step| {
            let from = self.steps[&step.index()].from.clone();
            from.into_iter()
                .all(|ty| matches!(self.lead(ty, DEREF_MUT), Lead::To(_)))
        })
    }

    /// The place reached by these steps from `base` is changed: each of them
    /// is one by `DerefMut`. False if that is reported as an error.
    pub(super) fn change_steps(&mut self, steps: &[Node<'r>], base: Node<'r>, doing: &str) -> bool {
        // the last step first
        let each: Vec<(Node<'r>, Ty, usize)> = (steps.iter())
            .flat_map(|&n| {
                let from = self.steps[&n.index()].from.iter().rev().enumerate();
                from.map(move |(back, &from)| (n, from, back))
            })
            .collect();
        for (n, from, back) in each {
            let site = step_site(n);
            match self.lead(from, DEREF_MUT) {
                Lead::To(leading) => {
                    let call = self
                        .calls
                        .iter_mut()
                        .rev()
                        .filter(|(at, ..)| *at == site.index())
                        .nth(back);
                    if let Some(call) = call {
                        (call.1, call.2) = (leading.member, leading.application);
                    }
                }
                Lead::None => {
                    let shown = self.show(from);
                    let at = n.child(K::Star).unwrap_or(site);
                    if let Kind::Std(Std::Static, _) = self.kind(from) {
                        self.report(
                            Diagnostic::new(
                                codes::STATIC_WRITTEN,
                                format!("a value that `{shown}` leads to cannot be {doing}"),
                                at.span(),
                                "it is part of the compiled program, and is never written",
                            )
                            .help("copy it into a local first, or keep it in a `static mut`"),
                        );
                        return false;
                    }
                    self.report(
                        Diagnostic::new(
                            codes::GENERIC_REQUIREMENT,
                            format!("`{shown}` does not implement `DerefMut`"),
                            at.span(),
                            format!("the value it leads to is {doing}"),
                        )
                        .note("a place is changed through `*x` where the type of `x` implements `DerefMut`, as `Box` and `RefMut` do"),
                    );
                    return false;
                }
                Lead::Undetermined | Lead::Unknown => {}
            }
        }
        // the place would be one behind a copy of the constant
        if !steps.is_empty() && self.names_constant(base) {
            let name = self.source(base);
            self.report(
                Diagnostic::new(
                    codes::NOT_MUTABLE,
                    format!("`{name}` is a constant, so what it leads to cannot be {doing}"),
                    base.span(),
                    "each use of it is a copy",
                )
                .help(format!("copy it into a local first, `let mut x = {name};`")),
            );
            return false;
        }
        true
    }

    /// Whether a path names a constant, or a parameter that is one.
    fn names_constant(&self, base: Node<'r>) -> bool {
        if base.kind() != K::PathExpr {
            return false;
        }
        let Some(&last) = segments(base).last() else {
            return false;
        };
        match self.cx.reader.def(self.file, last.index()) {
            Some(Def::Item(id)) => self.cx.reader.item(id).kind != ItemKind::Static,
            Some(Def::Local(l)) => !self.locals.contains_key(&l.decl),
            Some(Def::Member) => true,
            _ => false,
        }
    }

    // ---- what a message suggests -----------------------------------------

    fn source(&self, n: Node<'r>) -> String {
        n.text(self.text).trim().to_string()
    }

    /// The value that `n` leads to by `steps` steps, as it is written. A
    /// borrow takes one star more, for the value it borrows.
    fn stepped(&self, n: Node<'r>, steps: usize) -> String {
        let text = self.source(n);
        let tight = matches!(
            n.kind(),
            K::PathExpr
                | K::FieldExpr
                | K::MethodCall
                | K::CallExpr
                | K::IndexExpr
                | K::DerefExpr
                | K::ParenExpr
                | K::TryExpr
        );
        let stars = "*".repeat(steps + usize::from(self.borrowed(n).is_some()));
        if tight {
            format!("{stars}{text}")
        } else {
            format!("{stars}({text})")
        }
    }

    /// The help for `n` of the type `found` where `want` is expected, if
    /// `*n` or `**n` has that type in a value context.
    pub(super) fn suggest_steps(&mut self, n: Node<'r>, found: Ty, want: Ty) -> Option<String> {
        if self.logic || !is_expr(n.kind()) {
            return None;
        }
        let want = self.zonk(want);
        let mut at = found;
        for steps in [1, 2] {
            at = self.led(at)?;
            let reached = self.zonk(at);
            if reached == want || self.number_of(reached, want) {
                let lent = match n.parent().filter(|p| p.kind() == K::RefExpr) {
                    Some(p) if p.child(K::Mut).is_some() => "&mut ",
                    Some(_) => "&",
                    None => "",
                };
                return Some(format!("write `{lent}{}`", self.stepped(n, steps)));
            }
        }
        None
    }

    /// The help for an operator that the type `ty` of its operand `n` does not
    /// have, where that type leads to another.
    pub(super) fn operand_step(&mut self, n: Node<'r>, ty: Ty) -> Option<(Ty, String, String)> {
        if self.logic {
            return None;
        }
        let to = self.led(ty)?;
        let shown = self.show(to);
        let value = self.stepped(n, 1);
        Some((
            to,
            format!("write `{value}`, which has type `{shown}`"),
            value,
        ))
    }

    /// Whether one of two types is a number the other one leaves open.
    fn number_of(&self, a: Ty, b: Ty) -> bool {
        let open = |t: Ty| matches!(self.kind(t), Kind::Var(i) if self.vars[i as usize].kind == super::VarKind::Int);
        let int = |t: Ty| matches!(self.kind(t), Kind::Int(_));
        (open(a) && int(b)) || (int(a) && open(b))
    }
}
