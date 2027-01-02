//! Termination of implementations by their form (RFC 0044:
//! `core.check.impl.founded`, `core.check.impl.founded.assoc`) and finite
//! types (RFC 0045: `types.decl.finite`), once per program. The model is
//! `Program.foundedOk` and `Program.finiteOk` (`CoreSpec.Kernel`).

use std::collections::HashMap;

use super::error::{CoreError, Rule};
use super::kernel::logical_names;
use super::lookup::declared;
use super::naming::{Row, Table};

use crate::chapter13::{EnumDecl, Impl, Name, Program, StructDecl, Ty, TyParam, any_binder_depth};
use crate::intern::FxSet;
use proverb_store::terms::Store;

type Chk<T> = Result<T, CoreError>;

/// What the terms of logical types are read by: the store they are in, and
/// the implementation's type parameters, which they name in their own way.
#[derive(Clone, Copy)]
struct Terms<'a> {
    st: &'a Store,
    params: &'a [TyParam],
}

/// Count type nodes and parameter occurrences in one walk. Parameter names
/// are borrowed and repeated once per occurrence. A logical type counts
/// the constants and the type parameters its term names, each occurrence
/// counted; its logical variables count nothing.
#[derive(Clone, Default)]
struct Measure<'a> {
    size: usize,
    params: Vec<&'a str>,
    /// the const parameters, whose arguments have no size
    consts: Vec<&'a str>,
    associated: bool,
}

impl<'a> Measure<'a> {
    fn of(terms: Terms<'a>, t: &'a Ty) -> Self {
        let mut measure = Self::default();
        measure.add(terms, t);
        measure
    }

    fn add(&mut self, terms: Terms<'a>, t: &'a Ty) {
        if let Ty::Logical { ty, .. } = t {
            self.associated |= names_assoc(t);
            let before = self.params.len();
            let params = terms.params.iter().filter(|q| !q.r#const);
            let params = params.map(|q| q.name.as_str());
            self.size += logical_names(terms.st, params, ty, &mut self.params);
            self.size += self.params.len() - before;
            return;
        }
        if let Ty::Const { arg } | Ty::Array { len: arg, .. } = t {
            self.consts.extend(arg.param());
        }
        if matches!(t, Ty::Const { .. }) {
            return;
        }
        self.size += 1;
        match t {
            Ty::Param { name } => self.params.push(name),
            Ty::Assoc { .. } => self.associated = true,
            Ty::Any { .. } => self.associated |= names_assoc(t),
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Slice { elem: t }
            | Ty::Array { elem: t, .. } => self.add(terms, t),
            Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } => {
                self.extend(terms, ts);
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                self.add(terms, ret);
                self.extend(terms, params);
            }
            _ => {}
        }
    }

    fn extend(&mut self, terms: Terms<'a>, ts: &'a [Ty]) {
        for t in ts {
            self.add(terms, t);
        }
    }

    fn parameters_in(&self, other: &Self) -> bool {
        self.params.iter().all(|a| other.params.contains(a))
            && self.consts.iter().all(|a| other.consts.contains(a))
    }

    fn no_more_than(&self, other: &Self) -> bool {
        let occ = |ps: &[&str], a: &str| ps.iter().filter(|p| **p == a).count();
        self.size <= other.size
            && self
                .params
                .iter()
                .all(|a| occ(&self.params, a) <= occ(&other.params, a))
    }
}

pub(super) fn names_assoc(t: &Ty) -> bool {
    let mut goals = vec![];
    assoc_goals(t, &mut goals);
    !goals.is_empty()
}

/// Compare receivers first. Only a tie in size requires comparing
/// the complete goals. Both comparisons count parameter multiplicity.
struct Goal<'a> {
    receiver: Measure<'a>,
    full: Measure<'a>,
}

impl<'a> Goal<'a> {
    fn new(terms: Terms<'a>, t: &'a Ty, args: &'a [Ty]) -> Self {
        Self::with_receiver(terms, Measure::of(terms, t), args)
    }

    fn with_receiver(terms: Terms<'a>, receiver: Measure<'a>, args: &'a [Ty]) -> Self {
        let mut full = receiver.clone();
        full.extend(terms, args);
        Self { receiver, full }
    }

    fn below(&self, head: &Self) -> bool {
        self.receiver.no_more_than(&head.receiver)
            && (self.receiver.size < head.receiver.size
                || (self.full.size < head.full.size && self.full.no_more_than(&head.full)))
    }
}

/// The goals, receiver first, of the projections a type names, outermost,
/// wherever in it they stand. One whose receiver a trait value type hides, such
/// as `S::Item` in `Any<|S: Src| -> ..>`, is none: no implementation is ever
/// known for it (`Ty::is_abstract`, `Kernel.assocGoals`).
fn assoc_goals<'t>(t: &'t Ty, out: &mut Vec<(&'t str, &'t [Ty])>) {
    match t {
        Ty::Assoc {
            args,
            r#trait,
            evidence,
            ..
        } => match &**args {
            [r, rest @ ..]
                if hidden(r)
                    && !evidence
                        .0
                        .iter()
                        .any(|e| matches!(e, super::Ev::Impl { .. })) =>
            {
                rest.iter().for_each(|t| assoc_goals(t, out))
            }
            _ => out.push((r#trait, args)),
        },
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => assoc_goals(t, out),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } => {
            ts.iter().for_each(|t| assoc_goals(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            assoc_goals(ret, out);
            params.iter().for_each(|t| assoc_goals(t, out))
        }
        Ty::Any { binders, body, .. } => {
            let bounds = binders.iter().flat_map(|b| &b.0);
            bounds
                .flat_map(|e| e.types())
                .for_each(|t| assoc_goals(t, out));
            assoc_goals(body, out);
        }
        Ty::Logical { form, .. } => form.each(&mut |t| assoc_goals(t, out)),
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Str
        | Ty::Never
        | Ty::Param { .. }
        | Ty::Const { .. } => {}
    }
}

/// The type is one that a trait value type hides, or an associated type of one:
/// evidence computes any deeper one.
fn hidden(t: &Ty) -> bool {
    let of = match t {
        Ty::Assoc { args, .. } => args.first(),
        t => Some(t),
    };
    t.is_abstract() && matches!(of, Some(Ty::Param { name }) if any_binder_depth(name).is_some())
}

/// The type parameters of an implementation that only a binding fixes, `X`
/// in `a: Source<Item = X>`: found in rounds, from those its type and
/// arguments name, each by a bound whose own parameters are known.
pub(super) fn fixed_params(st: &Store, i: &Impl) -> Vec<Name> {
    if i.type_params
        .iter()
        .all(|q| q.bounds.iter().all(|b| b.bindings.is_empty()))
    {
        return vec![];
    }
    let terms = Terms {
        st,
        params: &i.type_params,
    };
    let mut known = Goal::new(terms, &i.ty, &i.args).full.params;
    let mut fixed = vec![];
    loop {
        let mut round = vec![];
        for q in (i.type_params.iter()).filter(|q| known.contains(&q.name.as_str())) {
            for b in &q.bounds {
                let mut named = Measure::default();
                named.extend(terms, &b.args);
                if !named.params.iter().all(|a| known.contains(a)) {
                    continue;
                }
                for (_, u) in &b.bindings {
                    if let Ty::Param { name } = u
                        && !known.contains(&name.as_str())
                        && !round.contains(&name.as_str())
                    {
                        round.push(name.as_str());
                    }
                }
            }
        }
        if round.is_empty() {
            return fixed;
        }
        fixed.extend(round.iter().map(|a| Name::new(a)));
        known.extend(round);
    }
}

/// `core.check.impl.founded` and `core.check.impl.founded.assoc`, per
/// implementation. A bound that names an associated type, or a parameter
/// that only a binding fixes, may be any size: Core follows the evidence it
/// is given and looks for no implementation.
pub fn founded_ok(st: &Store, p: &Program) -> Chk<()> {
    Graph::default().extend(st, p, 0, 0)
}

/// Keep only interned edge endpoints from an admitted prefix. Every
/// client still checks the union, since either graph may close a cycle.
#[derive(Clone, Default)]
pub(super) struct Graph {
    steps: Vec<(Name, Name, bool)>,
    witnesses: Vec<(Name, Name, bool)>,
}

impl Graph {
    pub(super) fn extend(
        &mut self,
        st: &Store,
        p: &Program,
        traits: usize,
        impls: usize,
    ) -> Chk<()> {
        let Self { steps, witnesses } = self;
        for t in p.traits.iter().skip(traits) {
            for b in t
                .supers
                .iter()
                .chain(t.param_decls.iter().flat_map(|q| &q.bounds))
            {
                steps.push((Name::new(&t.name), Name::new(&b.r#trait), false));
            }
        }
        for i in p.impls.iter().skip(impls) {
            let src = i.r#trait.as_str();
            // Each supertrait has a different identity (checked independently).
            // Naming this very impl at the root is therefore malformed evidence.
            // Leave its specific diagnosis to impl_ok. A nested occurrence can
            // have the right trait and must still take part in the cycle test.
            let supers = i.supers.iter().filter(
                |e| !matches!(e, super::Ev::Impl{name,..} if name.as_str() == i.name.as_str()),
            );
            let mut pending: Vec<_> = supers.chain(&i.argument_evidence).collect();
            while let Some(ev) = pending.pop() {
                if let super::Ev::Impl { name, reqs, .. } = ev {
                    witnesses.push((Name::new(&i.name), *name, true));
                    pending.extend(reqs.iter());
                }
            }
            let terms = Terms {
                st,
                params: &i.type_params,
            };
            // the error is the implementation's first member's, as the trait
            // checks name it (`CoreError.orDecl`)
            let owner = i
                .members
                .first()
                .map_or(i.r#trait.as_str(), |(_, f)| f.as_str());
            let bad = |rule, detail: String| {
                Err(CoreError::new(
                    rule,
                    format!("the implementation of {}: {detail}", i.r#trait),
                )
                .or_decl(owner))
            };
            if matches!(i.ty, Ty::Param { .. })
                && (super::kernel::drop_trait(p).is_some_and(|t| t.name == src)
                    || p.scope_trait.as_deref() == Some(src)
                    || p.scope_trait_mut.as_deref() == Some(src)
                    || src == super::typeid::TYPED)
            {
                return bad(
                    Rule::CheckTrait,
                    "a blanket overlaps a compiler-supplied implementation".into(),
                );
            }
            let head = Goal::new(terms, &i.ty, &i.args);
            if head.full.associated {
                return bad(
                    Rule::CheckImplFounded,
                    "its type or arguments name an associated type".into(),
                );
            }
            let fixed = fixed_params(st, i);
            let mut known = head.full.clone();
            known.params.extend(fixed.iter().map(|a| a.as_str()));
            let names_fixed =
                |m: &Measure<'_>| fixed.iter().any(|a| m.params.contains(&a.as_str()));
            for q in &i.type_params {
                for b in &q.bounds {
                    let goal = Goal::with_receiver(
                        terms,
                        Measure {
                            size: 1,
                            params: vec![&q.name],
                            ..Measure::default()
                        },
                        &b.args,
                    );
                    let shown = format!("{}: {}", q.name, b.r#trait);
                    if !goal.full.parameters_in(&known) {
                        return bad(
                            Rule::CheckImplFounded,
                            format!(
                                "the bound {shown} names a parameter not in its type or arguments"
                            ),
                        );
                    }
                    let projected = goal.full.associated || names_fixed(&goal.full);
                    if !projected && goal.receiver.size >= head.receiver.size {
                        let marked = !goal.below(&head);
                        steps.push((Name::new(src), Name::new(&b.r#trait), marked));
                    }
                    if !projected
                        && !goal.below(&head)
                        && !matches!(&i.ty,Ty::Param{name} if *name == q.name)
                    {
                        return bad(
                            Rule::CheckImplFounded,
                            format!("the bound {shown} is not below the implemented type"),
                        );
                    }
                    // a binding `N = U` names no associated type, and only
                    // parameters of the head or that a binding fixes
                    for (n, u) in &b.bindings {
                        let binding = Measure::of(terms, u);
                        if binding.associated {
                            return bad(
                                Rule::CheckImplFounded,
                                format!("the binding {n} of {shown} names an associated type"),
                            );
                        }
                        if !binding.parameters_in(&known) {
                            return bad(
                                Rule::CheckImplFounded,
                                format!(
                                    "the binding {n} of {shown} names a parameter not in its type or arguments"
                                ),
                            );
                        }
                    }
                }
            }
            for (n, t) in &i.assoc_tys {
                let mut goals = vec![];
                assoc_goals(t, &mut goals);
                for (dst, g) in goals {
                    let goal = g.split_first().map(|(t, args)| Goal::new(terms, t, args));
                    if (goal.as_ref()).is_some_and(|x| x.full.associated || names_fixed(&x.full)) {
                        return bad(
                            Rule::CheckImplFoundedAssoc,
                            format!("{n} names an associated type of an associated type"),
                        );
                    }
                    if let Some(x) = &goal
                        && x.receiver.size >= head.receiver.size
                    {
                        steps.push((Name::new(src), Name::new(dst), !x.below(&head)));
                    }
                    if !goal.is_some_and(|x| {
                        x.below(&head)
                            || (matches!(i.ty, Ty::Param { .. }) && g.first() == Some(&i.ty))
                    }) {
                        return bad(
                            Rule::CheckImplFoundedAssoc,
                            format!(
                                "{n} names an associated type of a type not below the implemented type"
                            ),
                        );
                    }
                }
            }
        }
        if proverb_work::graph::marked_cycle(steps).is_some() {
            return Err(CoreError::new(
                Rule::CheckImplFounded,
                "a blanket step lies on a cycle of trait requirements",
            ));
        }
        if proverb_work::graph::marked_cycle(witnesses).is_some() {
            return Err(CoreError::new(
                Rule::CheckTraitAcyclic,
                "an implementation supplies its own requirement",
            ));
        }
        Ok(())
    }
}

/// Which parameters each declaration holds inline, by name.
pub(super) type Held = HashMap<String, Vec<bool>>;

/// What a type holds inline: declarations by name and associated types as
/// `I|N`, then type parameters. An associated type holds every argument
/// inline, whatever its definitions do with them: deliberately
/// conservative, and the same in the Lean model (`Program.finiteOk`), so
/// change both or neither.
fn holds_inline(held: &Held, t: &Ty, nodes: &mut Vec<String>, ps: &mut Vec<String>) {
    match t {
        Ty::Param { name } => ps.push(name.to_string()),
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| holds_inline(held, t, nodes, ps)),
        Ty::Array { elem, .. } | Ty::Slice { elem } => holds_inline(held, elem, nodes, ps),
        Ty::Named { name, args, .. } => {
            let Some(hs) = held.get(name.as_str()) else {
                return;
            };
            nodes.push(name.to_string());
            for (a, h) in args.iter().zip(hs) {
                if *h {
                    holds_inline(held, a, nodes, ps);
                }
            }
        }
        Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } => {
            nodes.push(format!("{trait}|{name}", trait = r#trait));
            args.iter().for_each(|t| holds_inline(held, t, nodes, ps));
        }
        // A trait value holds its body inline after the witness cell; the
        // body's own binders are not names here.
        Ty::Any { body, .. } => {
            let mut inner = vec![];
            holds_inline(held, body, nodes, &mut inner);
            ps.extend(inner.iter().filter_map(|x| super::any_binder_out(x)));
        }
        _ => {}
    }
}

/// The type parameters a type holds inline (`holdsInline`'s second part).
pub(super) fn inline_params(held: &Held, t: &Ty) -> Vec<String> {
    let (mut nodes, mut ps) = (vec![], vec![]);
    holds_inline(held, t, &mut nodes, &mut ps);
    ps
}

/// A declaration's name, type parameters and the types it holds.
type InlineDecl<'p> = (&'p str, Vec<&'p str>, Vec<&'p Ty>);

fn inline_struct(d: &StructDecl) -> InlineDecl<'_> {
    (
        &d.name,
        d.type_params.iter().map(|q| q.name.as_str()).collect(),
        d.parts().collect(),
    )
}

fn inline_enum(d: &EnumDecl) -> InlineDecl<'_> {
    (
        &d.name,
        d.type_params.iter().map(|q| q.name.as_str()).collect(),
        d.variants.iter().flat_map(|v| v.1.iter()).collect(),
    )
}

fn inline_decls(p: &Program) -> Vec<InlineDecl<'_>> {
    let structs = p.structs.iter().map(inline_struct);
    structs.chain(p.enums.iter().map(inline_enum)).collect()
}

/// The definitions of each associated type, by `I|N`.
type InlineDefs<'p> = HashMap<String, Vec<&'p Ty>>;

fn defined<'p>(i: &'p Impl, defs: &mut InlineDefs<'p>) {
    for (m, t) in &i.assoc_tys {
        let name = format!("{}|{m}", i.r#trait);
        defs.entry(name).or_default().push(t);
    }
}

/// The declarations and the associated types that some types can hold
/// inline, directly or through others: those of a program that the finite
/// types of some of its declarations depend on.
struct Inline<'p> {
    program: &'p Program,
    decls: Vec<InlineDecl<'p>>,
    defs: InlineDefs<'p>,
    seen: FxSet<&'p str>,
    traits: FxSet<&'p str>,
    open: Vec<&'p Ty>,
}

impl<'p> Inline<'p> {
    fn decl(&mut self, d: InlineDecl<'p>) {
        if self.seen.insert(d.0) {
            self.open.extend(&d.2);
            self.decls.push(d);
        }
    }

    fn definitions(&mut self, of: &'p str) {
        if self.traits.insert(of) {
            for i in self.program.implementations_of(of) {
                self.open.extend(i.assoc_tys.iter().map(|(_, t)| t));
                defined(i, &mut self.defs);
            }
        }
    }

    fn follow(&mut self) {
        while let Some(t) = self.open.pop() {
            match t {
                Ty::Tuple { elems, .. } => self.open.extend(elems),
                Ty::Array { elem, .. } | Ty::Slice { elem } => self.open.push(elem),
                Ty::Any { body, .. } => self.open.push(body),
                Ty::Named { name, args, .. } => {
                    self.open.extend(args);
                    if let Some(d) = declared(&self.program.structs, name) {
                        self.decl(inline_struct(d));
                    } else if let Some(d) = declared(&self.program.enums, name) {
                        self.decl(inline_enum(d));
                    }
                }
                Ty::Assoc { r#trait, args, .. } => {
                    self.open.extend(args);
                    self.definitions(r#trait);
                }
                _ => {}
            }
        }
    }
}

/// [`finite_ok`] of a program in which only declarations that lead to one of
/// these rows can hold themselves inline, or hold a parameter that they did
/// not: every other one was fine before.
pub(super) fn finite_from(p: &Program, rows: impl Iterator<Item = Row>) -> Chk<()> {
    let mut inline = Inline {
        program: p,
        decls: vec![],
        defs: HashMap::new(),
        seen: FxSet::default(),
        traits: FxSet::default(),
        open: vec![],
    };
    for (table, i) in rows {
        match table {
            Table::Struct => inline.decl(inline_struct(&p.structs[i])),
            Table::Enum => inline.decl(inline_enum(&p.enums[i])),
            Table::Impl if !p.impls[i].assoc_tys.is_empty() => {
                inline.definitions(&p.impls[i].r#trait);
            }
            _ => {}
        }
    }
    inline.follow();
    let result = finite(&inline.decls, &inline.defs);
    debug_assert_eq!(result.is_ok(), finite_ok(p).is_ok());
    result
}

/// For each struct and enum, which of its parameters it holds inline
/// (`types.decl.finite`), to a fixed point (`Program.heldParams`).
pub(super) fn held_params(p: &Program) -> Held {
    held_of(&inline_decls(p))
}

fn held_of(decls: &[InlineDecl<'_>]) -> Held {
    let mut held: Held = decls
        .iter()
        .map(|(n, ps, _)| (n.to_string(), vec![false; ps.len()]))
        .collect();
    loop {
        let mut changed = false;
        for (n, ps, ts) in decls {
            let (mut nodes, mut inline) = (vec![], vec![]);
            ts.iter()
                .for_each(|t| holds_inline(&held, t, &mut nodes, &mut inline));
            let own = held.get_mut(*n).expect("every declaration");
            for (h, q) in own.iter_mut().zip(ps) {
                if !*h && inline.iter().any(|a| a == q) {
                    *h = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    held
}

/// The structs and enums a type mentions, in every position.
fn mentioned<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
    match t {
        Ty::Named { name, args, .. } => {
            out.push(name);
            args.iter().for_each(|t| mentioned(t, out));
        }
        Ty::Tuple { elems: args, .. } | Ty::Assoc { args, .. } => {
            args.iter().for_each(|t| mentioned(t, out));
        }
        Ty::Array { elem: t, .. }
        | Ty::Slice { elem: t }
        | Ty::Ptr { target: t }
        | Ty::Static { target: t } => {
            mentioned(t, out);
        }
        Ty::Any { body, .. } => mentioned(body, out),
        _ => {}
    }
}

/// The structs and enums whose values a value of the type holds, in its
/// fields' types as they are written: not what a pointer points at
/// (`heldBy`).
pub fn held_by<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
    match t {
        Ty::Named { name, args, .. } => {
            out.push(name);
            args.iter().for_each(|t| held_by(t, out));
        }
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| held_by(t, out)),
        Ty::Array { elem, .. } | Ty::Slice { elem } => held_by(elem, out),
        _ => {}
    }
}

/// Whether a value of the type holds one of an associated type, whose
/// struct or enum the type as it is written does not name
/// (`holdsProjection`).
fn holds_projection(t: &Ty) -> bool {
    match t {
        Ty::Assoc { .. } => true,
        Ty::Named { args: ts, .. } | Ty::Tuple { elems: ts, .. } => ts.iter().any(holds_projection),
        Ty::Array { elem, .. } | Ty::Slice { elem } => holds_projection(elem),
        _ => false,
    }
}

/// Whether `found` holds of the type of a field of the struct or enum
/// `name`, or of one of a declaration that these fields name, themselves or
/// through its own. `names` says what a field's type names
/// (`Program.reached`).
fn reaches<'p>(
    p: &'p Program,
    name: &'p str,
    names: impl Fn(&'p Ty, &mut Vec<&'p str>),
    found: impl Fn(&'p Ty) -> bool,
) -> bool {
    let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
    let mut next = vec![name];
    while let Some(n) = next.pop() {
        let fields: Vec<&Ty> = if let Some(d) = declared(&p.structs, n) {
            d.parts().collect()
        } else if let Some(d) = declared(&p.enums, n) {
            d.variants.iter().flat_map(|v| &v.1).collect()
        } else {
            vec![]
        };
        if fields.iter().any(|t| found(t)) {
            return true;
        }
        let mut here = vec![];
        fields.into_iter().for_each(|t| names(t, &mut here));
        next.extend(here.into_iter().filter(|n| seen.insert(n)));
    }
    false
}

/// Whether the fields of the struct or enum `name` mention it, themselves
/// or through the fields of the declarations they mention
/// (`Program.mentionsItself`).
pub fn mentions_itself(p: &Program, name: &str) -> bool {
    reaches(p, name, mentioned, |t| {
        let mut here = vec![];
        mentioned(t, &mut here);
        here.contains(&name)
    })
}

/// Whether the struct or enum `name` has its own model or may hold a value
/// of a struct that has one (`Program.holdsOwn`).
pub(super) fn declares_own(p: &Program, name: &str) -> bool {
    let own = |n: &str| declared(&p.structs, n).is_some_and(|d| d.own.is_some());
    let holds = |t: &'_ Ty| {
        let mut here = vec![];
        held_by(t, &mut here);
        holds_projection(t) || here.into_iter().any(own)
    };
    own(name) || p.structs.iter().any(|d| d.own.is_some()) && reaches(p, name, held_by, holds)
}

/// `types.decl.finite`: no struct or enum holds a value of its own type
/// inline, also through the associated types implementations give. The
/// graph is built once and its cycles found in one pass.
pub fn finite_ok(p: &Program) -> Chk<()> {
    let mut defs = InlineDefs::new();
    p.impls.iter().for_each(|i| defined(i, &mut defs));
    finite(&inline_decls(p), &defs)
}

fn finite(decls: &[InlineDecl<'_>], defs: &InlineDefs<'_>) -> Chk<()> {
    let held = held_of(decls);
    // nodes: the declarations first, then each associated type met
    let mut names: Vec<String> = decls.iter().map(|d| d.0.to_string()).collect();
    let mut index: HashMap<String, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut k = 0;
    while k < names.len() {
        let (mut nodes, mut ps) = (vec![], vec![]);
        let parts: &[&Ty] = match decls.get(k) {
            Some(d) => &d.2,
            None => defs.get(&names[k]).map_or(&[], |v| v.as_slice()),
        };
        parts
            .iter()
            .for_each(|t| holds_inline(&held, t, &mut nodes, &mut ps));
        let mut out: Vec<usize> = nodes
            .into_iter()
            .map(|m| {
                *index.entry(m.clone()).or_insert_with(|| {
                    names.push(m);
                    names.len() - 1
                })
            })
            .collect();
        out.sort_unstable();
        out.dedup();
        edges.push(out);
        k += 1;
    }
    let looping = proverb_work::graph::on_cycle(&edges);
    match decls.iter().enumerate().find(|(i, _)| looping[*i]) {
        Some((_, (n, _, _))) => Err(CoreError::new(
            Rule::TypesDeclFinite,
            format!("{n} holds a value of its own type inline"),
        )
        .in_decl(n)),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn program(v: serde_json::Value) -> Program {
        program_in(&mut crate::chapter13::new_store(), v)
    }

    fn program_in(st: &mut Store, v: serde_json::Value) -> Program {
        let mut base = json!({"definitions": [], "structs": [], "enums": [], "traits": [],
            "impls": [], "fns": [],
            "erasedFns": [], "bodies": []});
        for (k, x) in v.as_object().unwrap() {
            base[k] = x.clone();
        }
        crate::chapter13::terms::with_store(st, || serde_json::from_value(base)).unwrap()
    }

    fn rule(r: Chk<()>) -> &'static str {
        match r {
            Ok(()) => "ok",
            Err(e) => e.rule.id(),
        }
    }

    fn param(n: &str) -> serde_json::Value {
        json!({"param": {"name": n}})
    }
    fn wrap(t: serde_json::Value) -> serde_json::Value {
        json!({"named": {"name": "Wrap", "args": [t], "indices": []}})
    }
    fn assoc(tr: &str, n: &str, t: serde_json::Value) -> serde_json::Value {
        json!({"assoc": {"trait": tr, "name": n, "args": [t], "indices": []}})
    }
    fn imp(
        ty: serde_json::Value,
        tr: &str,
        params: serde_json::Value,
        assocs: serde_json::Value,
    ) -> serde_json::Value {
        json!({"typeParams": params, "ty": ty, "trait": tr, "witness": {"var": {"x": "w"}}, "assocTys": assocs})
    }

    #[test]
    fn shared_termination_checks_preserve_prefix_and_client_errors() {
        let good = imp(
            wrap(param("T")),
            "Tr",
            json!([{"name":"T","bounds":[]}]),
            json!([]),
        );
        let bad = imp(
            assoc("Src", "Item", param("T")),
            "Tr",
            json!([{"name":"T","bounds":[]}]),
            json!([]),
        );
        let base = program(json!({"impls":[good]}));
        let mut extended = base.clone();
        let invalid = program(json!({"impls":[bad]}));
        extended.impls.push(invalid.impls[0].clone());
        let admit = |p: &Program| {
            super::super::kernel::LibraryKernel::admit(&mut crate::chapter13::new_store(), p)
                .ok()
                .unwrap()
        };
        let checks = admit(&base);
        let st = &crate::chapter13::new_store();
        assert!(checks.founded_ok(st, &base).is_ok());
        for client in [&extended, &invalid, &base] {
            assert_eq!(checks.founded_ok(st, client), founded_ok(st, client));
        }
        let bad_prefix = admit(&invalid);
        for _ in 0..2 {
            assert_eq!(
                bad_prefix.founded_ok(st, &invalid),
                founded_ok(st, &invalid)
            );
        }
    }

    #[test]
    #[ignore = "timing comparison, run explicitly"]
    fn admitted_prefix_cost() {
        let st = &mut crate::chapter13::new_store();
        let rows = (0..3000)
            .map(|i| {
                imp(
                    wrap(param("T")),
                    &format!("Trait{i}"),
                    json!([{"name":"T","bounds":[{"trait":"A","args":[]}]}]),
                    json!([]),
                )
            })
            .collect::<Vec<_>>();
        let base = program_in(st, json!({"impls":rows}));
        let checks = super::super::kernel::LibraryKernel::admit(st, &base)
            .ok()
            .unwrap();
        let mut client = base.clone();
        client.impls.extend(program_in(st,json!({"impls":[imp(param("T"),"Client",json!([{"name":"T","bounds":[]}]),json!([]))]})).impls);
        checks.founded_ok(st, &base).unwrap();
        for cached in [false, true] {
            let start = std::time::Instant::now();
            for _ in 0..100 {
                let p = std::hint::black_box(&client);
                if cached {
                    checks.founded_ok(st, p).unwrap();
                } else {
                    founded_ok(st, p).unwrap();
                }
            }
            eprintln!(
                "3000 prefix + 1 client, cached={cached}: {:?} per check",
                start.elapsed() / 100
            );
        }
    }

    #[test]
    fn client_closes_a_blanket_cycle() {
        let st = &mut crate::chapter13::new_store();
        let step = |src: &str, dst: &str| {
            imp(
                param("T"),
                src,
                json!([{"name":"T","bounds":[{"trait":dst,"args":[]}]}]),
                json!([]),
            )
        };
        let base = program_in(st, json!({"impls":[step("B","A")]}));
        let checks = super::super::kernel::LibraryKernel::admit(st, &base)
            .ok()
            .unwrap();
        assert!(checks.founded_ok(st, &base).is_ok());
        let mut client = base.clone();
        let extra = program_in(st, json!({"impls":[step("A","C"),step("C","B")]}));
        client.impls.extend(extra.impls);
        assert_eq!(
            rule(checks.founded_ok(st, &client)),
            "core.check.impl.founded"
        );
        assert!(checks.founded_ok(st, &base).is_ok());
    }

    #[test]
    fn termination_by_form() {
        let t = param("T");
        let cases = [
            (
                "bound on a part",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": [{"trait": "Tr", "args": []}]}]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "bound on a fresh parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}, {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "bound on a parameter a binding fixes",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "bound on an associated type through two bindings",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("V")]]}]},
                        {"name": "V", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "binding to a type over a fresh parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", wrap(param("U"))]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "binding to an associated type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", assoc("Src", "Item", param("T"))]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "associated type of a fixed parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([["N", assoc("Src", "Item", param("U"))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
            (
                "head names an associated type",
                imp(
                    assoc("Src", "Item", t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "associated type of a part",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": [{"trait": "Src", "args": []}]}]),
                    json!([["N", assoc("Src", "Item", t.clone())]]),
                ),
                "ok",
            ),
            (
                "associated type of a larger type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([["N", assoc("Tr", "N", wrap(wrap(t.clone())))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
            (
                "nested associated type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([["N", assoc("Tr", "N", assoc("Src", "Item", t.clone()))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
        ];
        for (name, i, want) in cases {
            let p = program(json!({"impls": [i]}));
            assert_eq!(
                rule(founded_ok(&crate::chapter13::new_store(), &p)),
                want,
                "{name}"
            );
        }
    }

    /// A generic logical type names its parameters through their model
    /// variables: `LG T::model` has size 2 and mentions `T`, and
    /// `LG (LG T::model)` has size 3.
    #[test]
    fn logical_heads_name_their_parameters() {
        let lgt = |t: serde_json::Value| json!({"app": {"f": {"const": {"levels": [], "name": "LG"}}, "a": t}});
        let lg = |t: serde_json::Value| json!({"logical": {"ty": {"ty": {"type": lgt(t)}}}});
        let model = |x: &str| json!({"var": {"x": format!("{x}::model")}});
        let bound = |tr: &str, args: serde_json::Value| json!([{"name": "T", "bounds": [{"trait": tr, "args": args}]}]);
        let none = json!([{"name": "T", "bounds": []}]);
        let cases = [
            (
                "bound on the parameter",
                lg(model("T")),
                bound("Tr", json!([])),
                json!([]),
                "ok",
            ),
            (
                "associated type of the parameter",
                lg(model("T")),
                none.clone(),
                json!([["N", assoc("Tr", "N", param("T"))]]),
                "ok",
            ),
            (
                "associated type of a smaller logical type",
                lg(lgt(model("T"))),
                none.clone(),
                json!([["N", assoc("Tr", "N", lg(model("T")))]]),
                "ok",
            ),
            (
                "associated type of the head itself",
                lg(model("T")),
                none.clone(),
                json!([["N", assoc("Tr", "N", lg(model("T")))]]),
                "core.check.impl.founded.assoc",
            ),
            (
                "parameter only as a logical variable",
                lg(json!({"var": {"x": "n"}})),
                bound("Tr", json!([])),
                json!([]),
                "core.check.impl.founded",
            ),
        ];
        for (name, head, params, assocs, want) in cases {
            let mut st = crate::chapter13::new_store();
            let p = program_in(&mut st, json!({"impls": [imp(head, "Tr", params, assocs)]}));
            assert_eq!(rule(founded_ok(&st, &p)), want, "{name}");
        }
    }

    #[test]
    fn receiver_ties_compare_the_whole_goal_with_multiplicity() {
        let t = param("T");
        let check = |receiver, head_arg, bound_arg| {
            let mut i = imp(
                receiver,
                "Tr",
                json!([{"name": "T", "bounds": [{"trait": "Tr", "args": [bound_arg]}]}]),
                json!([]),
            );
            i["args"] = json!([head_arg]);
            let p = program(json!({"impls": [i]}));
            rule(founded_ok(&crate::chapter13::new_store(), &p))
        };
        assert_eq!(check(t.clone(), wrap(t.clone()), t.clone()), "ok");
        // Smaller, but T occurs twice in the goal and just once in the head.
        assert_eq!(
            check(t.clone(), wrap(param("U")), t.clone()),
            "core.check.impl.founded"
        );
        assert_eq!(
            check(t.clone(), t.clone(), t.clone()),
            "core.check.impl.founded"
        );
        // A strictly smaller receiver wins even with a larger argument.
        assert_eq!(check(wrap(t.clone()), t.clone(), wrap(wrap(t))), "ok");
    }

    #[test]
    fn finite_types() {
        let named = |n: &str, args: serde_json::Value| json!({"named": {"name": n, "args": args, "indices": []}});
        let u8 = json!({"int": {"width": 8, "signed": false}});
        let chain = |held: serde_json::Value| json!({"name": "Chain", "typeParams": [], "indices": [], "plain": false, "fields": [["next", held]]});
        let pair = json!({"name": "Pair", "typeParams": [{"name": "A", "bounds": []}, {"name": "B", "bounds": []}], "indices": [], "plain": false, "fields": [["a", param("A")], ["b", param("B")]]});
        let boxed = json!({"name": "Boxed", "typeParams": [{"name": "T", "bounds": []}], "indices": [], "plain": false, "fields": [["at", {"ptr": {"target": param("T")}}]]});
        let holder = json!({"name": "Holder", "typeParams": [{"name": "T", "bounds": []}], "indices": [], "plain": false, "fields": [["out", assoc("Shape", "Out", param("T"))]]});
        let shape =
            |out: serde_json::Value| imp(u8.clone(), "Shape", json!([]), json!([["Out", out]]));
        let cases = [
            (
                "holds itself",
                json!({"structs": [chain(named("Chain", json!([])))]}),
                "types.decl.finite",
            ),
            (
                "behind a pointer",
                json!({"structs": [chain(json!({"ptr": {"target": named("Chain", json!([]))}}))]}),
                "ok",
            ),
            (
                "through an argument",
                json!({"structs": [pair, chain(named("Pair", json!([u8, named("Chain", json!([]))])))]}),
                "types.decl.finite",
            ),
            (
                "argument behind a pointer",
                json!({"structs": [boxed, chain(named("Boxed", json!([named("Chain", json!([]))])))]}),
                "ok",
            ),
            (
                "through an associated type",
                json!({"structs": [holder.clone()], "impls": [shape(named("Holder", json!([u8])))]}),
                "types.decl.finite",
            ),
            (
                "associated type elsewhere",
                json!({"structs": [holder], "impls": [shape(u8.clone())]}),
                "ok",
            ),
        ];
        for (name, p, want) in cases {
            assert_eq!(rule(finite_ok(&program(p))), want, "{name}");
        }
    }
}
