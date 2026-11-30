//! A program's declarations, prepared once and then only read.
//!
//! Every name a declaration mentions is numbered here, the terms and types
//! of declarations go into one store, and each kind of declaration can be
//! found from its name by indexing a table. Functions are then checked
//! against this from any number of threads.

use crate::intern::{NONE, Name, Names};
use crate::store::{G, Store, TermId, TyId, TyNode};
use crate::syntax::{Mode, Program};

pub struct StructD {
    pub name: Name,
    pub fields: Vec<(Name, G<TyId>)>,
    pub copy: bool,
    pub plain: bool,
    /// whether a field has a permission type
    pub holds_perm: bool,
}

pub struct EnumD {
    pub name: Name,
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
    pub mode: Mode,
    pub ty: G<TyId>,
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
    /// whether a runtime parameter has a permission type
    pub perm_param: bool,
}

pub struct Decls<'p> {
    pub names: Names<'p>,
    pub store: Store,
    pub structs: Vec<StructD>,
    pub enums: Vec<EnumD>,
    /// one per function of the program, in its order
    pub fns: Vec<Sig>,
    struct_at: Table,
    enum_at: Table,
    fn_at: Table,
    /// by permission type: 1 if linear, 0 if it may be dropped
    perm_at: Table,
    /// by field name: the name of its projection, `.f`
    proj_at: Table,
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
        let mut names = Names::default();
        let mut store = Store::default();
        let mut projs: Vec<(Name, Name)> = Vec::new();

        let structs: Vec<StructD> = prog
            .structs
            .iter()
            .map(|d| {
                let fields: Vec<(Name, G<TyId>)> = d
                    .fields
                    .iter()
                    .map(|(f, t)| {
                        let field = names.intern(f);
                        projs.push((field, names.intern_owned(format!(".{f}"))));
                        (field, G(store.lower_ty(t, &mut |s| names.intern(s))))
                    })
                    .collect();
                StructD {
                    name: names.intern(&d.name),
                    holds_perm: fields.iter().any(|(_, t)| store.is_perm(t.0)),
                    fields,
                    copy: d.copy,
                    plain: d.plain,
                }
            })
            .collect();

        let enums: Vec<EnumD> = prog
            .enums
            .iter()
            .map(|d| EnumD {
                name: names.intern(&d.name),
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
                        entry: names.intern_owned(format!("#{}", p.name)),
                        fin: names.intern_owned(format!("final {}", p.name)),
                        mode: p.mode,
                        ty: G(store.lower_ty(&p.ty, &mut |s| names.intern(s))),
                    })
                    .collect();
                Sig {
                    name: names.intern(&f.name),
                    perm_param: params.iter().any(|p| store.is_perm(p.ty.0)),
                    params,
                    lparams: f.lparams.iter().map(|x| names.intern(x)).collect(),
                    needs: f
                        .needs
                        .iter()
                        .map(|p| NeedD {
                            name: names.intern(&p.name),
                            mode: p.mode,
                            ty: G(store.lower_ty(&p.ty, &mut |s| names.intern(s))),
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
                }
            })
            .collect();

        // every name is numbered; the tables can be sized
        let len = names.len();
        let numbered = |all: &mut dyn Iterator<Item = Name>| {
            Table::new(len, all.enumerate().map(|(i, n)| (n, i as u32)))
        };
        Decls {
            struct_at: numbered(&mut structs.iter().map(|d| d.name)),
            enum_at: numbered(&mut enums.iter().map(|d| d.name)),
            fn_at: numbered(&mut fns.iter().map(|d| d.name)),
            perm_at: Table::new(
                len,
                perms.iter().map(|(k, linear)| (*k, u32::from(*linear))),
            ),
            proj_at: Table::new(len, projs.iter().map(|(f, p)| (*f, p.0))),
            names,
            store,
            structs,
            enums,
            fns,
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

    /// The copy and plain marks of a named type: a struct of that name if
    /// there is one, else an enum.
    fn marks(&self, n: Name) -> Option<(bool, bool)> {
        match (self.struct_(n), self.enum_(n)) {
            (Some(d), _) => Some((d.copy, d.plain)),
            (_, Some(d)) => Some((d.copy, d.plain)),
            _ => None,
        }
    }

    pub fn is_copy(&self, ty: TyNode) -> bool {
        match ty {
            TyNode::Int(_) | TyNode::Bool | TyNode::Unit | TyNode::Ptr(_) => true,
            TyNode::Named(n) => self.marks(n).is_some_and(|(copy, _)| copy),
            TyNode::Perm(..) => false,
            TyNode::Ref(_, exclusive, _) => !exclusive,
        }
    }

    pub fn is_plain(&self, ty: TyNode) -> bool {
        match ty {
            TyNode::Int(_) | TyNode::Bool | TyNode::Unit | TyNode::Ptr(_) => true,
            TyNode::Named(n) => self.marks(n).is_some_and(|(_, plain)| plain),
            TyNode::Perm(..) => false,
            TyNode::Ref(..) => true,
        }
    }
}
