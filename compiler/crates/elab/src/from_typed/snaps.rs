//! The named snapshot types of structs, enums and unions
//! (`core.check.snapshot.inductive`): which have one while their program is
//! read, and their declarations in the elaborated program. The checker makes
//! each again from the declaration, so nothing here is trusted.

use super::logic::fields_under;
use super::{Env, Interface, Types};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel as k;
use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::snaps::{self, SnapDecl, groups};
use proverb_core::chapter13::terms::{self, ShapeView, Terms, View};
use proverb_core::proof_kernel::{Definition, Inductive};
use proverb_store::terms::Store;
use proverb_typed as t;
use std::collections::BTreeSet;

/// A snapshot type as elaboration reads it, in trees ([`SnapDecl`]).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SnapShape {
    /// The logical variables that stand for its parameters.
    pub params: Vec<String>,
    pub is_struct: bool,
    /// Each variant with the record of its fields, over those variables; a
    /// struct's one is `mk`.
    pub variants: Vec<(String, c::ShapeTree)>,
}

/// What a type is asked to hold: a type parameter, by its variable, or the
/// type itself with those of its group, by their names and its parameters.
#[derive(Clone, Copy)]
enum Held<'a> {
    Param(&'a str),
    Itself(&'a [String], &'a [String]),
}

impl Held<'_> {
    fn is_in(self, st: &Store, t: proverb_store::terms::Id) -> bool {
        match self {
            Held::Param(x) => {
                let mut found = BTreeSet::new();
                terms::variables(st, t, &mut found);
                found.contains(x)
            }
            Held::Itself(names, _) => (terms::named_shapes(st, t).into_iter())
                .any(|n| names.iter().any(|name| st.name(n) == name)),
        }
    }
}

/// Whether each of `group` that stands in the type `t`, other than behind a
/// pointer, is at the type parameters `params`, in order.
fn applied_to(t: &c::Ty, group: &[String], params: &[&str]) -> bool {
    let all = |ts: &[c::Ty]| ts.iter().all(|t| applied_to(t, group, params));
    match t {
        c::Ty::Named { name, args, .. } if group.iter().any(|g| **name == **g) => {
            let types = args.iter().filter(|t| !matches!(t, c::Ty::Const { .. }));
            types
                .map(|t| match t {
                    c::Ty::Param { name } => Some(name.as_str()),
                    _ => None,
                })
                .eq(params.iter().map(|x| Some(*x)))
        }
        c::Ty::Named { args, .. } | c::Ty::Tuple { elems: args, .. } => all(args),
        c::Ty::Slice { elem } | c::Ty::Array { elem, .. } => applied_to(elem, group, params),
        _ => true,
    }
}

impl Env {
    /// The type and logical parameters of the run-time struct, enum or union
    /// `name`, as Core declares it.
    pub(super) fn core_params(&self, name: &str) -> Option<c::kernel::LogicalParams<'_>> {
        if let Some(d) = declared(&self.adts.0, name) {
            return Some((&d.type_params, &d.indices));
        }
        let d = declared(&self.adts.1, name)?;
        Some((&d.type_params, &[]))
    }

    /// Whether the fields of the run-time struct, enum or union `name`
    /// mention it, themselves or through those of what they mention.
    pub(super) fn contains_itself(&self, name: &str) -> bool {
        let declared = c::Program {
            structs: self.adts.0.clone(),
            enums: self.adts.1.clone(),
            ..Default::default()
        };
        c::founded::mentions_itself(&declared, name)
    }

    /// The tree of the logical type or index term `t` that a field's type of
    /// the struct `owner` has.
    pub(super) fn written(&self, owner: &str, t: c::Tm) -> Option<&c::TmTree> {
        let written = self.logical_args.get(owner)?;
        (written.iter().find(|(u, _)| *u == t)).map(|(_, tree)| tree)
    }

    /// The interface of the trait that Core names `name`.
    fn core_interface(&self, name: &str) -> Option<&Interface> {
        self.interfaces.get(name).or_else(|| {
            let (path, _) = self.bound.iter().find(|(_, to)| *to == name)?;
            self.interfaces.get(path)
        })
    }

    /// The bounds of the type parameter `q` whose traits have an interface,
    /// each by the name its variables have (`Kernel.boundSlots`): those
    /// written, then their supertraits', each after the supertraits whose
    /// dictionaries its interface takes (`Kernel.slotOrder`).
    pub(super) fn slots<'a>(
        &'a self,
        q: &'a c::TyParam,
    ) -> Vec<(String, &'a Interface, Option<&'a c::Bound>)> {
        type Slot<'a> = (String, String, Option<&'a c::Bound>);
        let mut found: Vec<Slot<'a>> = vec![];
        for b in &q.bounds {
            let same = |(_, tr, _): &&Slot<'a>| *tr == b.r#trait;
            let family = found.iter().filter(same);
            if !(family.clone()).any(|(.., o)| o.is_some_and(|o| o.args == b.args)) {
                let slot = k::slot_trait(&b.r#trait, family.count());
                found.push((slot, b.r#trait.to_string(), Some(b)));
            }
        }
        for b in &q.bounds {
            let path = (self.bound.iter()).find(|(_, to)| **to == b.r#trait);
            let path = path.map_or(b.r#trait.as_str(), |(path, _)| path);
            for s in self.supers_of(path) {
                let s = self.core_trait(s);
                if found.iter().all(|(_, tr, _)| *tr != s) {
                    found.push((s.clone(), s, None));
                }
            }
        }
        fn visit<'a>(env: &'a Env, slots: &[Slot<'a>], at: usize, out: &mut Vec<usize>) {
            let mut before = vec![];
            if let Some(i) = env.core_interface(&slots[at].1) {
                for (s, _) in &i.supers {
                    let s = env.core_trait(s);
                    before.extend(slots.iter().position(|(_, tr, _)| *tr == s));
                }
            }
            for i in before {
                if !out.contains(&i) {
                    visit(env, slots, i, out);
                }
            }
            if !out.contains(&at) {
                out.push(at);
            }
        }
        let mut order = vec![];
        for at in 0..found.len() {
            visit(self, &found, at, &mut order);
        }
        (order.into_iter())
            .filter_map(|at| {
                let (slot, tr, b) = &found[at];
                Some((slot.clone(), self.core_interface(tr)?, *b))
            })
            .collect()
    }

    /// Mirror Core's level_vars: direct parameters first, then unfixed
    /// associated types in dictionary order, each with two independent sorts.
    pub(super) fn runtime_level_names(&self, ps: &[c::TyParam]) -> Vec<String> {
        let mut names: Vec<_> = ps
            .iter()
            .filter(|p| p.any_level)
            .map(|p| p.name.to_string())
            .collect();
        for p in ps {
            for (key, iface, bound) in self.slots(p) {
                let slots = self.adt_slots(&iface.name);
                let start = iface.params.len() - iface.assocs.len() - iface.supers.len();
                for (j, n) in iface.assocs.iter().enumerate() {
                    if slots.contains(&(start + j))
                        && !bound.is_some_and(|b| b.bindings.iter().any(|(x, _)| x == n))
                    {
                        names.push(k::assoc_name(&p.name, &key, n));
                    }
                }
            }
        }
        names
            .into_iter()
            .flat_map(|n| [n.clone(), k::model_name(&n)])
            .collect()
    }

    /// What the variables of a bound on the trait `tr` stand for where its
    /// dictionary is `dict` and its interface's associated types have the
    /// models `assocs`, each by the end of its name ([`k::dict_name`]).
    pub(super) fn bound_terms(
        &self,
        tr: &str,
        dict: c::TmTree,
        assocs: Vec<c::TmTree>,
    ) -> impl Iterator<Item = (String, c::TmTree)> + use<> {
        let tr = self.core_trait(tr);
        let names = self.core_interface(&tr).map(|i| i.assocs.clone());
        let names = names.unwrap_or_default().into_iter();
        let models: Vec<_> = (names.map(|n| k::model_name(&format!("{tr}::{n}"))))
            .zip(assocs)
            .collect();
        std::iter::once((tr, dict)).chain(models)
    }

    /// The fields of a struct's or a tuple's shape.
    pub(super) fn fields_of(&self, s: &c::ShapeTree) -> Option<Vec<(String, c::ShapeTree)>> {
        let record = match s {
            c::ShapeTree::Named { name, args } => {
                let snap = self.snap_shapes.get(name).filter(|d| d.is_struct)?;
                snap.at(args).swap_remove(0).1
            }
            s => s.clone(),
        };
        match record {
            c::ShapeTree::Record { fields, .. } => Some(fields),
            _ => None,
        }
    }

    /// The variants of an enum's or a union's shape, each with its fields.
    pub(super) fn variants_of(&self, s: &c::ShapeTree) -> Option<Vec<Variant>> {
        let c::ShapeTree::Named { name, args } = s else {
            return None;
        };
        let snap = self.snap_shapes.get(name).filter(|d| !d.is_struct)?;
        let variants = snap.at(args).into_iter().map(|(v, s)| match s {
            c::ShapeTree::Record { fields, .. } => (v, fields),
            _ => unreachable!("a variant's payload has a record shape"),
        });
        Some(variants.collect())
    }

    /// The declaration of the snapshot type `found` of `name`. Lowering a
    /// closed helper already needs the level arguments of a named snapshot, so
    /// a parameter of another level than `Type` has its type. The others are
    /// read by name until the program is whole ([`declarations`]).
    fn snap_decl(
        &self,
        st: &mut Store,
        name: &str,
        found: &SnapShape,
        variants: Vec<(String, c::Shape)>,
        recursive: bool,
    ) -> SnapDecl {
        let levels = self
            .core_params(name)
            .map(|(ps, _)| self.runtime_level_names(ps))
            .unwrap_or_default();
        let params = found.params.iter().map(|x| {
            let level = levels.iter().position(|n| n == x);
            let ty = level.map_or(c::LogicalTy::None, |i| {
                let u = proverb_core::proof_kernel::Level::param(i as u32);
                c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &c::TmTree::Sort { u }),
                }
            });
            (x.clone(), ty)
        });
        SnapDecl {
            name: name.to_string(),
            params: params.collect(),
            is_struct: found.is_struct,
            variants,
            group: vec![],
            recursive,
            level: self.snapshot_level(name),
        }
    }

    /// Declares the snapshot type of the struct, enum or union `name` that
    /// `d` declares, where each of its fields has one now.
    pub(super) fn declare_snapshot(
        &mut self,
        st: &mut Store,
        d: &t::TypedDecl,
        name: &str,
    ) -> bool {
        // A type that contains itself is read with the parameters found so
        // far, none at first, until there are no more.
        let mut shape = SnapShape {
            params: vec![],
            is_struct: declared(&self.adts.0, name).is_some(),
            variants: vec![],
        };
        let decl = loop {
            let params = shape.params.clone();
            self.snap_shapes.insert(name.to_string(), shape);
            let Ok(found) = Types::new(self, d).snapshot_template(st, name) else {
                self.snap_shapes.remove(name);
                return false;
            };
            let variants: Vec<(String, c::Shape)> = (found.variants.iter())
                .map(|(v, s)| (v.clone(), c::tree::shape_id(st, s)))
                .collect();
            let itself = [name.to_string()];
            let me = Held::Itself(&itself, &found.params);
            let recursive = variants.iter().any(|(_, s)| me.is_in(st, s.0));
            if recursive && found.params != params {
                shape = found;
                continue;
            }
            if recursive
                && !variants
                    .iter()
                    .all(|(_, s)| self.holds(st, *s, me, &mut vec![]))
            {
                self.snap_shapes.remove(name);
                return false;
            }
            let decl = self.snap_decl(st, name, &found, variants, recursive);
            self.snap_shapes.insert(name.to_string(), found);
            break decl;
        };
        self.snaps.push(decl);
        true
    }

    /// Declares the snapshot types of those of `left` that contain each other
    /// (`types.group.snapshot`), and takes them out of it. A type that only
    /// holds one of them stays, and so does a group with a type that may not
    /// have a snapshot type.
    pub(super) fn declare_groups(
        &mut self,
        st: &mut Store,
        left: &mut Vec<(String, &t::TypedDecl)>,
    ) {
        let mut refused: BTreeSet<String> = BTreeSet::new();
        loop {
            let open = self.read_together(st, left, &refused);
            let mut done: BTreeSet<String> = BTreeSet::new();
            let mut again = false;
            for group in groups(st, &open).into_iter().filter(|g| g.len() > 1) {
                let names: Vec<String> = group.iter().map(|&i| open[i].name.clone()).collect();
                if !self.group_holds(st, &names, &open) {
                    // those after it may hold one of these
                    refused.extend(names);
                    again = true;
                    break;
                }
                self.snaps.extend(group.iter().map(|&i| SnapDecl {
                    group: names.clone(),
                    ..open[i].clone()
                }));
                done.extend(names);
            }
            for d in open.iter().filter(|d| !done.contains(&d.name)) {
                self.snap_shapes.remove(&d.name);
            }
            left.retain(|(name, _)| !done.contains(name));
            if !again {
                return;
            }
        }
    }

    /// The declarations of `left`, but those `refused`, that have a snapshot
    /// type if the others do. Their types are read with the parameters found
    /// so far, none at first, until there are no more.
    fn read_together(
        &mut self,
        st: &mut Store,
        left: &[(String, &t::TypedDecl)],
        refused: &BTreeSet<String>,
    ) -> Vec<SnapDecl> {
        let mut open: Vec<_> = (left.iter())
            .filter(|(name, _)| !refused.contains(name))
            .collect();
        for (name, _) in &open {
            let shape = SnapShape {
                params: vec![],
                is_struct: self.adts.0.iter().any(|d| d.name == *name),
                variants: vec![],
            };
            self.snap_shapes.insert(name.clone(), shape);
        }
        loop {
            let mut same = true;
            open.retain(|(name, d)| {
                let found = Types::new(self, d).snapshot_template(st, name);
                let before = self.snap_shapes.remove(name);
                let Ok(found) = found else {
                    same = false;
                    return false;
                };
                same &= before.is_some_and(|s| s.params == found.params);
                self.snap_shapes.insert(name.clone(), found);
                true
            });
            if same {
                break;
            }
        }
        (open.into_iter())
            .map(|(name, _)| {
                let found = &self.snap_shapes[name];
                let variants = (found.variants.iter())
                    .map(|(v, s)| (v.clone(), c::tree::shape_id(st, s)))
                    .collect();
                self.snap_decl(st, name, found, variants, true)
            })
            .collect()
    }

    /// Whether the members `names` of a group hold each other only in ways
    /// the proof kernel takes. `open` has their declarations.
    fn group_holds(&self, st: &mut Store, names: &[String], open: &[SnapDecl]) -> bool {
        self.applied_alike(names)
            && (open.iter().filter(|d| names.contains(&d.name))).all(|d| {
                let params: Vec<String> = d.params.iter().map(|(x, _)| x.clone()).collect();
                let what = Held::Itself(names, &params);
                (d.variants.iter()).all(|(_, s)| self.holds(st, *s, what, &mut vec![]))
            })
    }

    /// Whether the members of a group have as many type parameters as each
    /// other, and each stands in another's field at those of the declaration
    /// that it stands in, in order (`types.group.params`).
    fn applied_alike(&self, group: &[String]) -> bool {
        let own = |name: &String| -> Vec<&str> {
            let (types, _) = self.core_params(name).unwrap_or_default();
            let types = types.iter().filter(|q| !q.r#const);
            types.map(|q| q.name.as_str()).collect()
        };
        let count = own(&group[0]).len();
        group.iter().all(|name| {
            let params = own(name);
            let (structs, enums) = &self.adts;
            let fields = structs.iter().filter(|d| d.name == *name);
            let fields = fields.flat_map(|d| d.fields.iter().map(|(_, u)| u));
            let payloads = enums.iter().filter(|d| d.name == *name);
            let payloads = payloads.flat_map(|d| d.variants.iter().flat_map(|(_, us)| us));
            params.len() == count && (fields.chain(payloads)).all(|u| applied_to(u, group, &params))
        })
    }

    /// Whether a value of the shape `s` holds `what` only in ways the proof
    /// kernel takes (`types.snapshot.recursive.held`). `asked` has the
    /// parameters being asked about, further out.
    fn holds(
        &self,
        st: &mut Store,
        s: c::Shape,
        what: Held<'_>,
        asked: &mut Vec<(String, usize)>,
    ) -> bool {
        if !what.is_in(st, s.0) {
            return true;
        }
        match st.shape_view(s) {
            ShapeView::Proof { .. } => false,
            ShapeView::Scalar { r#type } => self.type_holds(st, r#type, what, asked),
            ShapeView::Record { fields, .. } => {
                (st.parts_items(fields).into_iter()).all(|(_, s)| self.holds(st, s, what, asked))
            }
            ShapeView::Named { name, args } => {
                let (name, args) = (st.name(name).to_string(), st.tms_items(args));
                if let Held::Itself(names, params) = what
                    && names.contains(&name)
                {
                    return args.len() == params.len()
                        && (args.iter().zip(params)).all(|(a, x)| {
                            matches!(st.tm_view(*a), View::Var { x: y } if st.name(y) == x)
                        });
                }
                self.arguments_hold(st, &name, &args, what, asked)
            }
        }
    }

    /// The same of a value of the logical type `t`.
    fn type_holds(
        &self,
        st: &mut Store,
        t: c::Tm,
        what: Held<'_>,
        asked: &mut Vec<(String, usize)>,
    ) -> bool {
        if !what.is_in(st, t.0) {
            return true;
        }
        match st.tm_view(t) {
            View::ShapeTy { s } => return self.holds(st, s, what, asked),
            View::Var { x } => return matches!(what, Held::Param(y) if st.name(x) == y),
            _ => {}
        }
        let (head, args) = terms::mk::spine(st, t);
        match st.tm_view(head) {
            View::Const { name, .. } => {
                let name = st.name(name).to_string();
                self.arguments_hold(st, &name, &args, what, asked)
            }
            _ => false,
        }
    }

    /// Whether each argument of the declaration `name` that mentions `what`
    /// is for a parameter that it holds. No argument beside may name a field.
    fn arguments_hold(
        &self,
        st: &mut Store,
        name: &str,
        args: &[c::Tm],
        what: Held<'_>,
        asked: &mut Vec<(String, usize)>,
    ) -> bool {
        args.iter().all(|a| st.info(a.0).closed())
            && args.iter().enumerate().all(|(i, a)| {
                !what.is_in(st, a.0)
                    || (self.type_holds(st, *a, what, asked)
                        && self.parameter_held(st, name, i, asked))
            })
    }

    /// Whether the declaration `name` holds its parameter `i`. A parameter
    /// asked about again counts as held.
    fn parameter_held(
        &self,
        st: &mut Store,
        name: &str,
        i: usize,
        asked: &mut Vec<(String, usize)>,
    ) -> bool {
        if name == "List" {
            return true;
        }
        let key = (name.to_string(), i);
        if asked.contains(&key) {
            return true;
        }
        asked.push(key);
        if let Some(d) = self.snaps.iter().find(|d| d.name == name) {
            let (x, variants) = (d.params[i].0.clone(), d.variants.clone());
            return (variants.iter()).all(|(_, s)| self.holds(st, *s, Held::Param(&x), asked));
        }
        let mut logical = self.logical_adts.values().chain(self.models.values());
        let Some(d) = logical.find(|d| d.name == name) else {
            return false;
        };
        let Some(x) = d.params.get(i) else {
            return false;
        };
        (d.ctors.iter().flat_map(|(_, fields)| fields)).all(|(_, ty)| {
            let ty = c::tree::id(st, ty);
            self.type_holds(st, ty, Held::Param(x), asked)
        })
    }
}

/// A variant's name and its fields.
pub(super) type Variant = (String, Vec<(String, c::ShapeTree)>);

impl SnapShape {
    /// Each variant with its fields at arguments for the parameters.
    fn at(&self, args: &[c::TmTree]) -> Vec<(String, c::ShapeTree)> {
        let sub: Vec<(String, c::TmTree)> =
            (self.params.iter().cloned().zip(args.iter().cloned())).collect();
        (self.variants.iter())
            .map(|(v, s)| (v.clone(), fields_under(s, &sub)))
            .collect()
    }
}

/// The snapshot types that the declarations of `p` after the library `base`
/// have, each with its inductive type: those `env` read its fields with.
/// `p.snaps` has the library's, and then these too.
pub(super) fn declarations(
    st: &mut Store,
    env: &Env,
    p: &mut c::Program,
    base: &c::Program,
) -> Result<Vec<(SnapDecl, Inductive)>, String> {
    let structs = p.structs.iter().skip(base.structs.len()).map(|d| &d.name);
    let enums = p.enums.iter().skip(base.enums.len()).map(|d| &d.name);
    let without = |n: &&String| !env.snap_shapes.contains_key(n.as_str());
    let banned: BTreeSet<String> = structs.chain(enums).filter(without).cloned().collect();
    let found = snaps::derive(st, p, base, &banned);
    // a field's type can read a field of a value of another of these types
    p.snaps.extend(found.iter().cloned());
    let mut out = Vec::with_capacity(found.len());
    for mut d in found {
        let read = env.snap_shapes.get(&d.name).map(|s| &s.params);
        if read.is_none_or(|read| !read.iter().eq(d.params.iter().map(|(x, _)| x))) {
            let has: Vec<&str> = d.params.iter().map(|(x, _)| x.as_str()).collect();
            let what = format!(
                "the snapshot type of {} is over {has:?}, not {read:?}",
                d.name
            );
            return Err(what);
        }
        let made = d.inductive(st, p.types(), None);
        let inductive = made
            .map_err(|why| format!("{}: {why}", d.type_name()))?
            .inductive;
        d.recursive = snaps::mentions_group(&inductive);
        out.push((d, inductive));
    }
    Ok(out)
}

/// The definitions that come with the snapshot type `d`, once `k` has
/// admitted it: case analysis, and those that read a struct's fields.
pub(super) fn definitions(
    st: &mut Store,
    k: &k::Kernel<'_>,
    d: &SnapDecl,
    types: c::lower::TypeDecls<'_>,
) -> Result<Vec<Definition>, String> {
    let made = d.inductive(st, types, None)?;
    let rec = format!("{}.rec", d.type_name());
    let mut out = d.cases_defs(st, &made, |st, u| k.recursor_type(st, &rec, u))?;
    out.extend(d.get_defs(st, &made));
    Ok(out)
}
