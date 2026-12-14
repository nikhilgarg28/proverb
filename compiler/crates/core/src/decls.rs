//! A program's declarations, prepared once and then only read.
//!
//! Every name a declaration mentions is numbered here, the terms and types
//! of declarations go into one store, and each kind of declaration can be
//! found from its name by indexing a table. Functions are then checked
//! against this from any number of threads.

use crate::intern::{NONE, Name, Names};
use crate::store::{G, Ops, Store, TermId, TyId, TyNode};
use crate::syntax::{FnDecl, Linkage, Mode, Program, Term, Ty};
use std::collections::BTreeMap;

pub struct StructD {
    pub name: Name,
    pub representation: crate::syntax::StructRepresentation,
    pub slots: Vec<Name>,
    pub fields: Vec<(Name, G<TyId>)>,
    pub copy: bool,
    pub plain: bool,
    /// whether a field has a permission type
    pub holds_perm: bool,
    /// an obligation of its own, whatever its fields
    pub linear: bool,
    /// the propositions of its proof fields, in the names of its fields
    pub invariants: Vec<G<TermId>>,
}

pub struct StaticD {
    pub name: Name,
    pub ty: G<TyId>,
    pub init: G<TermId>,
    pub is_mut: bool,
}

pub struct EnumD {
    pub name: Name,
    pub slots: Vec<Name>,
    pub variants: Vec<(Name, Vec<G<TyId>>)>,
    pub copy: bool,
    pub plain: bool,
}

pub struct ParamD {
    pub name: Name,
    /// `#x`: the term for the value the parameter `x` came in with
    pub entry: Name,
    /// `final x`: how a contract names the value `x` goes out with
    pub fin: Name,
    pub mode: Mode,
    pub ty: G<TyId>,
}

pub struct NeedD {
    pub name: Name,
    /// `#k`: the term for the permission's value on entry
    pub entry: Name,
    /// `final k`: how a contract names its value at the end, for `&mut`
    pub fin: Name,
    pub mode: Mode,
    pub ty: G<TyId>,
    /// whether the contract can name the permission's value: the name
    /// occurs in it, or is also a logical parameter
    pub named: bool,
}

/// A function's signature and contract.
pub struct Sig {
    pub name: Name,
    pub params: Vec<ParamD>,
    pub lparams: Vec<Name>,
    pub needs: Vec<NeedD>,
    pub needs_p: Vec<G<TermId>>,
    pub ret: G<TyId>,
    pub gives: Vec<(Name, G<TyId>)>,
    pub gives_p: Vec<G<TermId>>,
    pub typed_postcondition: bool,
    pub requires_certificate: bool,
    pub checks_requirements: bool,
    /// for each of `gives_p`, whether it mentions a `final` value
    pub gives_p_final: Vec<bool>,
    /// whether a runtime parameter has a permission type
    pub perm_param: bool,
    pub lresults: Vec<Name>,
    /// `&` or `&mut` for an accessor
    pub ret_mode: Mode,
    pub internal: bool,
    /// for an implementation of `Scope::enter`, the `exit` it is paired with
    pub exit: Option<Name>,
    /// whether it implements `Scope::exit`
    pub is_exit: bool,
    pub intrinsic: Option<crate::Intrinsic>,
    pub permission_step_call: PermissionStepCall,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PermissionStepCall {
    Ordinary,
    Legacy,
    Typed,
    TypedRuntime,
}

impl Sig {
    /// Whether the function has a contract or logical parameters, which a
    /// function pointer cannot carry.
    pub fn has_contract(&self) -> bool {
        self.permission_step_call != PermissionStepCall::Ordinary
            || !self.needs.is_empty()
            || !self.needs_p.is_empty()
            || !self.gives.is_empty()
            || !self.gives_p.is_empty()
            || self.typed_postcondition
            || !self.lparams.is_empty()
            || !self.lresults.is_empty()
            || self.ret_mode != Mode::Val
    }
}

fn term_mentions(t: &Term, x: &str) -> bool {
    match t {
        Term::Var(y) => x == y,
        Term::App(f, a) => term_mentions(f, x) || term_mentions(a, x),
        _ => false,
    }
}

fn ty_mentions(t: &Ty, x: &str) -> bool {
    match t {
        Ty::Perm(_, i) | Ty::Ref(i, _, _) => term_mentions(i, x),
        Ty::Indexed(_, is) => is.iter().any(|i| term_mentions(i, x)),
        _ => false,
    }
}

/// Whether a function's contract or types mention a name.
fn contract_mentions(f: &FnDecl, x: &str) -> bool {
    f.lparams.iter().any(|p| p == x)
        || f.needs_p
            .iter()
            .chain(&f.gives_p)
            .any(|t| term_mentions(t, x))
        || f.needs.iter().any(|p| ty_mentions(&p.ty, x))
        || f.gives.iter().any(|(_, t)| ty_mentions(t, x))
        || ty_mentions(&f.ret, x)
}

fn has_final(t: &Term) -> bool {
    match t {
        Term::Var(x) => x.starts_with("final "),
        Term::App(f, a) => has_final(f) || has_final(a),
        _ => false,
    }
}

pub struct Decls<'p> {
    pub target: Option<proverb_target::Target>,
    pub names: Names<'p>,
    pub store: Store,
    pub structs: Vec<StructD>,
    pub enums: Vec<EnumD>,
    /// one per function of the program, in its order
    pub fns: Vec<Sig>,
    pub statics: Vec<StaticD>,
    /// which constants are projections and updates of fields
    pub ops: Ops,
    /// whether a struct is linear
    pub any_linear: bool,
    /// Private, validated generic checking evidence; never serialized input.
    abstract_at: Table,
    discard_at: Table,
    struct_at: Table,
    static_at: Table,
    enum_at: Table,
    fn_at: Table,
    /// by permission type: 1 if linear, 0 if it may be dropped
    perm_at: Table,
    /// by field name: the name of its projection, `.f`
    proj_at: Table,
    /// by field name: the name of its update, `set.f`
    set_at: Table,
}

/// A table from names to numbers. The first entry for a name wins, as a
/// search down a list of declarations would have it.
struct Table {
    /// by the number of a name of the program
    dense: Vec<u32>,
    /// for names the checker could also make itself, such as `$3`, which
    /// have no place in `dense`; a program has no reason to use one
    odd: Vec<(Name, u32)>,
}

impl Table {
    fn new(len: usize, entries: impl Iterator<Item = (Name, u32)>) -> Table {
        let mut t = Table {
            dense: vec![NONE; len],
            odd: Vec::new(),
        };
        for (n, v) in entries {
            match t.dense.get_mut(n.index()) {
                Some(slot) => {
                    if *slot == NONE {
                        *slot = v;
                    }
                }
                None => {
                    if !t.odd.iter().any(|(m, _)| *m == n) {
                        t.odd.push((n, v));
                    }
                }
            }
        }
        t
    }

    fn get(&self, n: Name) -> Option<u32> {
        match self.dense.get(n.index()) {
            Some(&v) => (v != NONE).then_some(v),
            None => self.odd.iter().find(|(m, _)| *m == n).map(|(_, v)| *v),
        }
    }
}

impl<'p> Decls<'p> {
    pub fn new(prog: &'p Program) -> Decls<'p> {
        Self::with_generic_evidence(prog, &[], &[], &BTreeMap::new())
    }
    pub(crate) fn with_generic_evidence(
        prog: &'p Program,
        abstract_types: &'p [crate::syntax::TypeParameter],
        discard_types: &'p [(String, bool)],
        shape_slots: &BTreeMap<String, Vec<String>>,
    ) -> Decls<'p> {
        let mut names = Names::default();
        // about how many names the declarations have: each field and
        // parameter brings two or three
        names.reserve(
            prog.structs
                .iter()
                .map(|d| 1 + 3 * d.fields.len())
                .sum::<usize>()
                + prog
                    .enums
                    .iter()
                    .map(|d| 1 + d.variants.len())
                    .sum::<usize>()
                + prog
                    .fns
                    .iter()
                    .map(|f| 1 + 3 * (f.params.len() + f.needs.len()))
                    .sum::<usize>(),
        );
        let mut store = Store::default();
        let mut projs: Vec<(Name, Name, Name)> = Vec::new();

        let structs: Vec<StructD> = prog
            .structs
            .iter()
            .map(|d| {
                let fields: Vec<(Name, G<TyId>)> = d
                    .fields
                    .iter()
                    .map(|(f, t)| {
                        let field = names.intern(f);
                        let proj = names.intern_joined(".", f);
                        let set = names.intern_joined("set.", f);
                        projs.push((field, proj, set));
                        (field, G(store.lower_ty(t, &mut |s| names.intern(s))))
                    })
                    .collect();
                StructD {
                    name: names.intern(&d.name),
                    representation: d.representation,
                    slots: shape_slots
                        .get(&d.name)
                        .into_iter()
                        .flatten()
                        .map(|slot| names.intern_owned(slot.clone()))
                        .collect(),
                    holds_perm: fields.iter().any(|(_, t)| store.is_perm(t.0)),
                    fields,
                    copy: d.copy,
                    plain: d.plain,
                    linear: d.linear,
                    invariants: d
                        .invariants
                        .iter()
                        .map(|t| G(store.lower_term(t, &mut |s| names.intern(s))))
                        .collect(),
                }
            })
            .collect();

        let enums: Vec<EnumD> = prog
            .enums
            .iter()
            .map(|d| EnumD {
                name: names.intern(&d.name),
                slots: shape_slots
                    .get(&d.name)
                    .into_iter()
                    .flatten()
                    .map(|slot| names.intern_owned(slot.clone()))
                    .collect(),
                variants: d
                    .variants
                    .iter()
                    .map(|(v, ts)| {
                        let v = names.intern(v);
                        let ts = ts
                            .iter()
                            .map(|t| G(store.lower_ty(t, &mut |s| names.intern(s))))
                            .collect();
                        (v, ts)
                    })
                    .collect(),
                copy: d.copy,
                plain: d.plain,
            })
            .collect();

        let perms: Vec<(Name, bool)> = prog
            .perms
            .iter()
            .map(|(k, linear)| (names.intern(k), *linear))
            .collect();

        let fns: Vec<Sig> = prog
            .fns
            .iter()
            .map(|f| {
                let params: Vec<ParamD> = f
                    .params
                    .iter()
                    .map(|p| ParamD {
                        name: names.intern(&p.name),
                        entry: names.intern_joined("#", &p.name),
                        fin: names.intern_joined("final ", &p.name),
                        mode: p.mode,
                        ty: G(store.lower_ty(&p.ty, &mut |s| names.intern(s))),
                    })
                    .collect();
                let exit = prog
                    .scopes
                    .iter()
                    .find(|(e, _)| *e == f.name)
                    .map(|(_, x)| names.intern(x));
                Sig {
                    intrinsic: f.intrinsic,
                    permission_step_call: if f.deed_contract.is_some() {
                        if f.permission_step {
                            PermissionStepCall::Typed
                        } else {
                            PermissionStepCall::TypedRuntime
                        }
                    } else if f.permission_step {
                        PermissionStepCall::Legacy
                    } else {
                        PermissionStepCall::Ordinary
                    },
                    name: names.intern(&f.name),
                    perm_param: params.iter().any(|p| store.is_perm(p.ty.0)),
                    params,
                    lparams: f.lparams.iter().map(|x| names.intern(x)).collect(),
                    needs: f
                        .needs
                        .iter()
                        .map(|p| NeedD {
                            name: names.intern(&p.name),
                            entry: names.intern_joined("#", &p.name),
                            fin: names.intern_joined("final ", &p.name),
                            mode: p.mode,
                            ty: G(store.lower_ty(&p.ty, &mut |s| names.intern(s))),
                            named: contract_mentions(f, &p.name),
                        })
                        .collect(),
                    needs_p: f
                        .needs_p
                        .iter()
                        .map(|t| G(store.lower_term(t, &mut |s| names.intern(s))))
                        .collect(),
                    ret: G(store.lower_ty(&f.ret, &mut |s| names.intern(s))),
                    gives: f
                        .gives
                        .iter()
                        .map(|(k, t)| {
                            (
                                names.intern(k),
                                G(store.lower_ty(t, &mut |s| names.intern(s))),
                            )
                        })
                        .collect(),
                    gives_p: f
                        .gives_p
                        .iter()
                        .map(|t| G(store.lower_term(t, &mut |s| names.intern(s))))
                        .collect(),
                    gives_p_final: f.gives_p.iter().map(has_final).collect(),
                    typed_postcondition: f.typed_postcondition.is_some(),
                    requires_certificate: f
                        .typed_postcondition
                        .as_ref()
                        .is_some_and(|p| p.requirement.is_some()),
                    checks_requirements: f.typed_postcondition.is_some() && f.body.is_some(),
                    lresults: f.lresults.iter().map(|x| names.intern(x)).collect(),
                    ret_mode: f.ret_mode,
                    internal: f.linkage == Linkage::Internal,
                    exit,
                    is_exit: prog.is_exit(&f.name),
                }
            })
            .collect();

        let statics: Vec<StaticD> = prog
            .statics
            .iter()
            .map(|d| StaticD {
                name: names.intern(&d.name),
                ty: G(store.lower_ty(&d.ty, &mut |s| names.intern(s))),
                init: G(store.lower_term(&d.init, &mut |s| names.intern(s))),
                is_mut: d.is_mut,
            })
            .collect();

        let any_linear = structs.iter().any(|d| d.linear);
        let abstract_types: Vec<_> = abstract_types
            .iter()
            .map(|p| {
                (
                    names.intern(&p.name),
                    u32::from(p.copy) | (u32::from(p.discard) << 1),
                )
            })
            .collect();
        let discard_types: Vec<_> = discard_types
            .iter()
            .map(|(n, discard)| (names.intern(n), u32::from(*discard)))
            .collect();
        // every name is numbered; the tables can be sized
        let len = names.len();
        let mut ops = Ops::new(len);
        for (f, proj, set) in &projs {
            ops.add(*f, *proj, *set);
        }
        let numbered = |all: &mut dyn Iterator<Item = Name>| {
            Table::new(len, all.enumerate().map(|(i, n)| (n, i as u32)))
        };
        Decls {
            target: prog.target,
            abstract_at: Table::new(len, abstract_types.into_iter()),
            discard_at: Table::new(len, discard_types.into_iter()),
            struct_at: numbered(&mut structs.iter().map(|d| d.name)),
            enum_at: numbered(&mut enums.iter().map(|d| d.name)),
            fn_at: numbered(&mut fns.iter().map(|d| d.name)),
            static_at: numbered(&mut statics.iter().map(|d| d.name)),
            perm_at: Table::new(
                len,
                perms.iter().map(|(k, linear)| (*k, u32::from(*linear))),
            ),
            proj_at: Table::new(len, projs.iter().map(|(f, p, _)| (*f, p.0))),
            set_at: Table::new(len, projs.iter().map(|(f, _, s)| (*f, s.0))),
            names,
            store,
            structs,
            enums,
            fns,
            statics,
            ops,
            any_linear,
        }
    }

    pub fn struct_(&self, n: Name) -> Option<&StructD> {
        self.struct_at.get(n).map(|i| &self.structs[i as usize])
    }

    pub fn enum_(&self, n: Name) -> Option<&EnumD> {
        self.enum_at.get(n).map(|i| &self.enums[i as usize])
    }

    pub fn fn_(&self, n: Name) -> Option<&Sig> {
        self.fn_at.get(n).map(|i| &self.fns[i as usize])
    }

    /// Whether a permission of this type must be used up. A permission type
    /// that was never declared is linear.
    pub fn perm_linear(&self, k: Name) -> bool {
        self.perm_at.get(k) != Some(0)
    }

    /// The name of the projection of a declared field.
    pub fn proj(&self, field: Name) -> Option<Name> {
        self.proj_at.get(field).map(Name)
    }

    /// The name of the update of a declared field.
    pub fn set(&self, field: Name) -> Option<Name> {
        self.set_at.get(field).map(Name)
    }

    pub fn static_(&self, n: Name) -> Option<&StaticD> {
        self.static_at.get(n).map(|i| &self.statics[i as usize])
    }

    /// The copy and plain marks of a named type: a struct of that name if
    /// there is one, else an enum.
    fn marks(&self, n: Name) -> Option<(bool, bool)> {
        match (self.struct_(n), self.enum_(n)) {
            (Some(d), _) => Some((d.copy, d.plain)),
            (_, Some(d)) => Some((d.copy, d.plain)),
            _ => None,
        }
    }

    /// Whether values of a type, in the store `st`, are copied.
    pub fn is_copy(&self, st: &Store, t: TyId) -> bool {
        match st.ty_node(t) {
            TyNode::Param(n) => self.abstract_at.get(n).is_some_and(|bits| bits & 1 != 0),
            TyNode::Generic(_) => false,
            TyNode::Int(_)
            | TyNode::SInt(_)
            | TyNode::TargetInt(..)
            | TyNode::Bool
            | TyNode::Char
            | TyNode::Float(_)
            | TyNode::Unit
            | TyNode::Ptr(_)
            | TyNode::FnPtr(..)
            | TyNode::ExternFn(..) => true,
            TyNode::Named(n) | TyNode::Indexed(n, _) => self.marks(n).is_some_and(|(copy, _)| copy),
            TyNode::Array(u, _) => self.is_copy(st, u),
            TyNode::Perm(..) | TyNode::Slice(_) | TyNode::Str => false,
            TyNode::Ref(_, exclusive, _) => !exclusive,
        }
    }

    /// Whether values of a type, in the store `st`, may be discarded with
    /// no action.
    pub fn is_plain(&self, st: &Store, t: TyId) -> bool {
        match st.ty_node(t) {
            TyNode::Param(_) | TyNode::Generic(_) => false,
            TyNode::Int(_)
            | TyNode::SInt(_)
            | TyNode::TargetInt(..)
            | TyNode::Bool
            | TyNode::Char
            | TyNode::Float(_)
            | TyNode::Unit
            | TyNode::Ptr(_)
            | TyNode::FnPtr(..)
            | TyNode::ExternFn(..) => true,
            TyNode::Named(n) | TyNode::Indexed(n, _) => {
                self.marks(n).is_some_and(|(_, plain)| plain)
            }
            TyNode::Array(u, _) => self.is_plain(st, u),
            TyNode::Perm(..) | TyNode::Slice(_) | TyNode::Str => false,
            TyNode::Ref(..) => true,
        }
    }
    pub fn type_prepared(&self, st: &Store, t: TyId) -> bool {
        st.is_prepared(t, &|n| self.abstract_at.get(n).is_some())
    }
    pub fn is_discard(&self, st: &Store, t: TyId) -> bool {
        match st.ty_node(t) {
            TyNode::Param(n) => self.abstract_at.get(n).is_some_and(|bits| bits & 2 != 0),
            TyNode::Generic(_) | TyNode::Slice(_) => false,
            TyNode::Named(n) | TyNode::Indexed(n, _) => self
                .discard_at
                .get(n)
                .map_or_else(|| self.marks(n).is_some_and(|(_, plain)| plain), |v| v != 0),
            TyNode::Perm(n, _) => !self.perm_linear(n),
            TyNode::Array(u, _) => self.is_discard(st, u),
            _ => true,
        }
    }
}
