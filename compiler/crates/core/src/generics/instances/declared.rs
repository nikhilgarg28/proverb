//! What the check reads of a program's declarations: types as shared types
//! over the declaration's own type parameters, and nothing logical.
use super::Follow;
use super::types::{Head, Id, List, NONE, Sym, Types};
use crate::chapter13::{
    self as c, AnyBinder, BinderMarks, Callee, ConstAt, Intrinsic, Len, Name, Operand, RVal, Stmt,
    Ty, TyParam, ValueArg, any::datum_key, erase,
};
use crate::intern::FxSet;
use std::sync::Arc;

/// A bound: a trait, its arguments after the receiver, and the associated
/// types it fixes.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Bound {
    pub r#trait: Sym,
    pub args: List,
    pub fixed: Arc<[(Sym, Id)]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Param {
    pub name: Sym,
    pub bounds: Arc<[Bound]>,
    pub linear: bool,
    pub copy: bool,
}

pub(super) type Params = Arc<[Param]>;

/// Which function an instance is of: an index into `Kept::functions`.
pub(super) type FnId = u32;

/// What a body asks for, over the function's type parameters and the types
/// that its body opens.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Need {
    /// A call of a function, or its address.
    Function(FnId, List),
    /// A call of the member `name` of a trait at `args`, receiver first, and
    /// at the member's own `types`.
    Member {
        r#trait: Sym,
        args: List,
        name: Sym,
        types: List,
    },
    /// A call of a step that hands out the bytes of a mem block, at the
    /// block's size and alignment.
    Bytes(FnId, List),
    /// The end of a value of each type.
    End(List),
    /// A trait value of the type `ty` that hides `types`.
    TraitValue { ty: Id, types: List },
}

/// A trait value type that a body takes apart, and the unknown types that
/// stand for what it hides.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Opened {
    pub ty: Id,
    pub unknown: Box<[Id]>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Body {
    pub opened: Vec<Opened>,
    pub needs: Vec<Need>,
}

#[derive(Debug)]
pub(super) struct Member {
    pub name: Sym,
    /// Its own type parameters, over the trait's and themselves.
    pub params: Params,
    pub runs: bool,
}

#[derive(Debug)]
pub(super) struct Trait {
    /// `Self` meets the trait, so it meets each of these: the trait itself
    /// and all its supertraits.
    pub brings: Vec<Bound>,
    pub params: usize,
    pub members: Vec<Member>,
    pub assocs: Vec<Sym>,
    pub linear_assocs: Vec<Sym>,
    pub copy_assocs: Vec<Sym>,
    pub assoc_bounds: Vec<(Sym, Bound)>,
    pub defaults: Vec<(Sym, Option<FnId>)>,
}

#[derive(Debug)]
pub(super) struct Implementation {
    pub params: Params,
    /// The receiver, then the trait's arguments.
    pub head: List,
    pub assocs: Vec<(Sym, Id)>,
    pub members: Vec<(Sym, Option<FnId>)>,
}

/// A struct, enum or union.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Declared {
    pub drop: Option<FnId>,
    /// `drop` is derived: it ends the fields in order.
    pub derived_drop: bool,
    /// What `drop` borrows after the value, and what it returns, over the
    /// type's parameters.
    pub drop_asks: Vec<Id>,
    /// The types of its fields, each once, without those of which nothing is
    /// asked: no value of them needs an end, and all can be copied.
    pub fields: Vec<Id>,
    pub linear: bool,
    pub copy: bool,
    pub plain: bool,
    pub union: bool,
    /// Two lists of permissions merged.
    pub merged: bool,
}

/// Trait name, number of positional arguments and names of associated
/// equalities. Their types are children of the enclosing type.
type BinderBound = (Sym, usize, Vec<Sym>);

/// Each binder's bounds and whether it is `?Discard`.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Binders(pub Vec<(Vec<BinderBound>, BinderMarks)>);

/// The names of the type parameters that a type is written over, by
/// position.
struct Names<'a>(Vec<&'a str>);

impl<'a> Names<'a> {
    fn of(params: &'a [TyParam]) -> Self {
        Names(params.iter().map(|p| p.name.as_str()).collect())
    }
}

/// The type parameters that a trait's members are written over.
fn lead(t: &c::TraitDecl) -> impl Iterator<Item = &str> {
    std::iter::once("Self").chain(t.params.iter().map(|x| &**x))
}

impl<'p> Follow<'p> {
    fn list(&mut self, ts: &[Ty], names: &Names<'_>) -> List {
        let ts: Vec<Id> = ts.iter().map(|t| self.ty(t, names)).collect();
        self.kept.types.list(&ts)
    }

    /// The type or const parameter `name` where it is written.
    fn parameter(&mut self, name: &str, names: &Names<'_>) -> Id {
        let head = match c::any_binder_parts(name) {
            Some((d, i)) => Head::Binder(d as u32, i as u32),
            None => match names.0.iter().position(|n| *n == name) {
                Some(i) => Head::Param(i as u32),
                // the check of the declaration refuses it
                None => Head::Undefined(false),
            },
        };
        self.kept.types.leaf(head)
    }

    /// The value that the program's table has for a constant.
    pub(super) fn know(&mut self, v: &c::ConstValue) {
        let none = Names(vec![]);
        let at = self.constant(&v.r#const, &none);
        let value = match &v.value {
            c::Datum::Const {
                c: c::Const::Int {
                    value, size: true, ..
                },
            } => Head::Const(value.magnitude() as u64),
            d => Head::Leaf(self.kept.types.sym(&datum_key(d))),
        };
        let value = self.kept.types.leaf(value);
        let at = self.kept.types.node(at);
        if let Head::Constant(k) = at.head {
            self.kept.values.insert((k, at.parts), value);
        }
    }

    fn constant(&mut self, k: &ConstAt, names: &Names<'_>) -> Id {
        let name = self.kept.types.sym(&k.name);
        let args = self.list(&k.args, names);
        self.kept.types.make(Head::Constant(name), args)
    }

    fn length(&mut self, n: &Len, names: &Names<'_>) -> Id {
        match n {
            Len::Lit { n } => self.kept.types.leaf(Head::Const(*n)),
            Len::Param { name } => self.parameter(name, names),
            Len::Named { at } => self.constant(at, names),
        }
    }

    fn ty(&mut self, t: &Ty, names: &Names<'_>) -> Id {
        let types = &mut self.kept.types;
        let leaf = |types: &mut Types, name: &str| {
            let s = types.sym(name);
            types.leaf(Head::Leaf(s))
        };
        let (head, parts) = match t {
            Ty::Int {
                width,
                signed,
                size,
            } => {
                let sign = if *signed { 'i' } else { 'u' };
                return match size {
                    true => leaf(types, &format!("{sign}size")),
                    false => leaf(types, &format!("{sign}{width}")),
                };
            }
            Ty::Float { width } => return leaf(types, &format!("f{width}")),
            Ty::Bool => return leaf(types, "bool"),
            Ty::Char => return leaf(types, "char"),
            Ty::Str => return leaf(types, STR),
            Ty::Never => return leaf(types, NEVER),
            Ty::Logical { form, .. } if self.logical => {
                let mut named = vec![];
                form.each(&mut |t| named.push(t));
                let parts: Vec<Id> = named.iter().map(|t| self.ty(t, names)).collect();
                (Head::Logical, self.kept.types.list(&parts))
            }
            Ty::Logical { .. } => return leaf(types, "logical"),
            Ty::Param { name } => return self.parameter(name, names),
            Ty::Const { arg } => return self.length(arg, names),
            Ty::Value { arg, .. } => {
                return match &**arg {
                    ValueArg::Param { name } => self.parameter(name, names),
                    ValueArg::Data { d } => leaf(types, &datum_key(d)),
                    ValueArg::Named { at } => self.constant(at, names),
                };
            }
            Ty::Named { name, args, .. } => {
                let s = types.sym(name);
                (Head::Named(s), self.list(args, names))
            }
            Ty::Tuple { elems, .. } => (Head::Tuple, self.list(elems, names)),
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                let (i, n) = (types.sym(r#trait), types.sym(name));
                (Head::Assoc(i, n), self.list(args, names))
            }
            Ty::Array { elem, len } => {
                let elem = self.ty(elem, names);
                let len = self.length(len, names);
                (Head::Array, self.kept.types.list(&[elem, len]))
            }
            Ty::Slice { elem } => {
                let elem = self.ty(elem, names);
                (Head::Slice, self.kept.types.list(&[elem]))
            }
            Ty::Ptr { target } => {
                let target = self.ty(target, names);
                (Head::Ptr, self.kept.types.list(&[target]))
            }
            Ty::Static { target } => {
                let target = self.ty(target, names);
                (Head::Static, self.kept.types.list(&[target]))
            }
            Ty::FnPtr { modes, params, ret } => {
                let s = types.sym(&format!("fn {modes:?}"));
                (Head::Fn(s), self.signature(params, ret, names))
            }
            Ty::ExternFn { modes, params, ret } => {
                let s = types.sym(&format!("extern fn {modes:?}"));
                (Head::Fn(s), self.signature(params, ret, names))
            }
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                let form = self.binders(binders, logicals.len());
                let mut parts = vec![];
                for b in binders.iter().flat_map(|b| &b.0) {
                    for t in b.types() {
                        parts.push(self.ty(t, names));
                    }
                }
                parts.push(self.ty(body, names));
                (Head::Any(form), self.kept.types.list(&parts))
            }
        };
        self.kept.types.make(head, parts)
    }

    fn signature(&mut self, params: &[Ty], ret: &Ty, names: &Names<'_>) -> List {
        let mut parts: Vec<Id> = params.iter().map(|t| self.ty(t, names)).collect();
        parts.push(self.ty(ret, names));
        self.kept.types.list(&parts)
    }

    /// The form of a trait value type, without the types it mentions.
    fn binders(&mut self, binders: &[AnyBinder], logicals: usize) -> Sym {
        let types = &mut self.kept.types;
        let form = Binders(
            binders
                .iter()
                .map(|(bounds, linear)| {
                    let bounds = bounds.iter().map(|b| {
                        (
                            types.sym(&b.0),
                            b.1.len(),
                            b.2.iter().map(|(n, _)| types.sym(n)).collect(),
                        )
                    });
                    (bounds.collect(), *linear)
                })
                .collect(),
        );
        let s = types.sym(&format!("any {logicals} {form:?}"));
        self.kept.forms.entry(s).or_insert_with(|| Arc::new(form));
        s
    }

    fn bound(&mut self, b: &c::Bound, names: &Names<'_>) -> Bound {
        let args = self.list(&b.args, names);
        let fixed = b
            .bindings
            .iter()
            .map(|(n, t)| (self.kept.types.sym(n), self.ty(t, names)))
            .collect();
        Bound {
            r#trait: self.kept.types.sym(&b.r#trait),
            args,
            fixed,
        }
    }

    fn params(&mut self, params: &[TyParam], names: &Names<'_>) -> Params {
        params
            .iter()
            .map(|p| Param {
                name: self.kept.types.sym(&p.name),
                bounds: p.bounds.iter().map(|b| self.bound(b, names)).collect(),
                linear: p.maybe_linear,
                copy: p.copy,
            })
            .collect()
    }

    pub(super) fn function_params(&mut self, sig: &c::FnSig) -> Params {
        self.params(&sig.type_params, &Names::of(&sig.type_params))
    }

    /// What the body number `at`, of `name`, asks for, whether or not it can
    /// run.
    pub(super) fn body(&mut self, name: &str, params: &[TyParam], at: usize) -> Body {
        let uses = self.p.bodies.uses(at);
        let mut names = Names::of(params);
        let mut out = Body::default();
        let mut seen: FxSet<Need> = FxSet::default();
        uses.asks(|ask| match ask {
            Ask::Opens { ty, types } => {
                let ty = self.ty(ty, &names);
                let unknown = types
                    .iter()
                    .map(|x| {
                        let s = self.kept.types.sym(&format!("{name}'{x}"));
                        self.kept.types.leaf(Head::Unknown(s, true))
                    })
                    .collect();
                names.0.extend(types.iter().map(String::as_str));
                out.opened.push(Opened { ty, unknown });
            }
            Ask::Needs(ask) => {
                if let Some(need) = self.need(ask, &names)
                    && seen.insert(need)
                {
                    out.needs.push(need);
                }
            }
        });
        out
    }

    /// Where the body `body` first asks for its need number `at`.
    pub(super) fn place_of(
        &mut self,
        params: &[TyParam],
        body: &Stmt,
        at: usize,
    ) -> Option<Vec<u32>> {
        let mut names = Names::of(params);
        let mut seen: FxSet<Need> = FxSet::default();
        let mut found = None;
        asks(body, |ask, path| match ask {
            Ask::Opens { types, .. } => names.0.extend(types.iter().map(String::as_str)),
            Ask::Needs(ask) => {
                if found.is_none()
                    && let Some(need) = self.need(ask, &names)
                    && seen.insert(need)
                    && seen.len() == at + 1
                {
                    found = Some(path.to_vec());
                }
            }
        });
        found
    }

    fn need(&mut self, ask: InstanceUse<'_>, names: &Names<'_>) -> Option<Need> {
        Some(match ask {
            InstanceUse::Call(target) => {
                let types = &target.types;
                match &target.callee {
                    Callee::Fn { g } => match self.callable(g)? {
                        Callable::Function(f) => Need::Function(f, self.list(types, names)),
                        Callable::Drop => Need::End(self.list(types, names)),
                        Callable::Lends(f) => Need::Bytes(f, self.list(types, names)),
                    },
                    Callee::Member {
                        r#trait, args, m, ..
                    } => Need::Member {
                        r#trait: self.kept.types.sym(r#trait),
                        args: self.list(args, names),
                        name: self.kept.types.sym(m),
                        types: self.list(types, names),
                    },
                }
            }
            InstanceUse::Address(g, types) => match self.callable(g)? {
                Callable::Function(f) => Need::Function(f, self.list(types, names)),
                Callable::Drop => return None,
                Callable::Lends(f) => Need::Bytes(f, self.list(types, names)),
            },
            InstanceUse::TraitValue(ty, types) => Need::TraitValue {
                ty: self.ty(ty, names),
                types: self.list(types, names),
            },
            InstanceUse::Lends(..) | InstanceUse::Pointer(..) => return None,
        })
    }

    pub(super) fn read_trait(&mut self, t: &c::TraitDecl) -> Trait {
        let names = Names(lead(t).collect());
        let own: Vec<Id> = (0..names.0.len() as u32)
            .map(|i| self.kept.types.leaf(Head::Param(i)))
            .collect();
        // the trait, then breadth first its supertraits at their arguments
        let mut brings = vec![Bound {
            r#trait: self.kept.types.sym(&t.name),
            args: self.kept.types.list(&own[1..]),
            fixed: Arc::new([]),
        }];
        let mut next = 0;
        while let Some(b) = brings.get(next).cloned() {
            next += 1;
            let args = self.kept.types.parts(b.args).clone();
            let deep = |f: &Self, l| {
                let parts = f.kept.types.parts(l);
                parts
                    .iter()
                    .any(|&t| f.kept.types.node(t).depth > super::NESTING)
            };
            // a cycle of supertraits at ever larger arguments is refused
            // with the declaration
            if deep(self, b.args) {
                continue;
            }
            let Some(d) = self.trait_named(b.r#trait) else {
                continue;
            };
            let at: Vec<Id> = std::iter::once(own[0])
                .chain(args.iter().copied())
                .collect();
            let of = Names(lead(d).collect());
            for s in &d.supers {
                let s = self.bound(s, &of);
                let s = self.replace_bound(&s, &at);
                if !brings.contains(&s) {
                    brings.push(s);
                }
            }
        }
        let members = t
            .members
            .iter()
            .map(|(m, sig)| {
                let own = sig.type_params.iter().map(|p| p.name.as_str());
                let names = Names(lead(t).chain(own).collect());
                Member {
                    name: self.kept.types.sym(m),
                    params: self.params(&sig.type_params, &names),
                    runs: !sig.erased,
                }
            })
            .collect();
        let assoc_bounds = t
            .assoc_bounds
            .iter()
            .map(|(n, b)| (self.kept.types.sym(n), self.bound(b, &names)))
            .collect();
        let mut all = |ns: &[Name]| ns.iter().map(|n| self.kept.types.sym(n)).collect();
        Trait {
            brings,
            params: t.params.len(),
            members,
            assocs: all(&t.assocs),
            linear_assocs: all(&t.maybe_linear_assocs),
            copy_assocs: all(&t.copy_assocs),
            assoc_bounds,
            defaults: self.named(&t.defaults),
        }
    }

    /// Each member with its function, if a program runs that as one.
    fn named(&mut self, members: &[(Name, Name)]) -> Vec<(Sym, Option<FnId>)> {
        members
            .iter()
            .map(|(m, g)| {
                let f = match self.callable(g) {
                    Some(Callable::Function(f)) => Some(f),
                    Some(Callable::Drop | Callable::Lends(_)) | None => None,
                };
                (self.kept.types.sym(m), f)
            })
            .collect()
    }

    /// A constant that names no type parameter.
    pub(super) fn known_constant(&mut self, k: &ConstAt) -> Id {
        self.constant(k, &Names(vec![]))
    }

    /// The type parameters of a declaration.
    pub(super) fn declared_params(&mut self, params: &[TyParam]) -> Params {
        self.params(params, &Names::of(params))
    }

    /// The type `t` over the type parameters `names`.
    pub(super) fn over_names(&mut self, t: &Ty, names: &[&str]) -> Id {
        self.ty(t, &Names(names.to_vec()))
    }

    /// The types and constants that the size of a declared type depends on,
    /// over its type parameters.
    pub(super) fn inline(&mut self, d: Declaration<'p>) -> Vec<Id> {
        let (params, mut types): (_, Vec<&Ty>) = match d {
            Declaration::Struct(d) => (&d.type_params, d.fields.iter().map(|f| &f.1).collect()),
            Declaration::Enum(d) => (
                &d.type_params,
                d.variants.iter().flat_map(|v| &v.1).collect(),
            ),
        };
        if let Declaration::Enum(d) = d {
            types.extend(&d.tag);
        }
        let names = Names::of(params);
        let mut out: Vec<Id> = types.into_iter().map(|t| self.ty(t, &names)).collect();
        if let Declaration::Struct(d) = d
            && let Some(align) = &d.align
        {
            out.push(self.length(align, &names));
        }
        out
    }

    /// The type `t` of a declaration with the type parameters `params`.
    pub(super) fn over(&mut self, t: &Ty, params: &[TyParam]) -> Id {
        self.ty(t, &Names::of(params))
    }

    pub(super) fn read_implementation(&mut self, i: &c::Impl) -> Implementation {
        let names = Names::of(&i.type_params);
        let head: Vec<Id> = std::iter::once(&i.ty)
            .chain(&i.args)
            .map(|t| self.ty(t, &names))
            .collect();
        Implementation {
            params: self.params(&i.type_params, &names),
            head: self.kept.types.list(&head),
            assocs: i
                .assoc_tys
                .iter()
                .map(|(n, t)| (self.kept.types.sym(n), self.ty(t, &names)))
                .collect(),
            members: self.named(&i.members),
        }
    }

    /// The built-in implementation of the scope trait for tuples of `n`
    /// scopes (`gen.scope.tuple`): each associated type is the tuple of the
    /// parts', and each member calls the parts'.
    pub(super) fn scope_of_tuples(&mut self, r#trait: Sym, n: usize) -> Implementation {
        let types = &mut self.kept.types;
        let parts: Vec<Id> = (0..n as u32).map(|i| types.leaf(Head::Param(i))).collect();
        let scope = Bound {
            r#trait,
            args: NONE,
            fixed: Arc::new([]),
        };
        let params: Params = (0..n)
            .map(|i| Param {
                name: types.sym(&format!("A{i}")),
                bounds: Arc::new([scope.clone()]),
                linear: false,
                copy: false,
            })
            .collect();
        let ty = types.of(Head::Tuple, &parts);
        let head = types.list(&[ty]);
        let assocs = match self.declared_trait(r#trait) {
            Some(t) => t.assocs.clone(),
            None => vec![],
        };
        let assocs = assocs
            .into_iter()
            .map(|a| {
                let types = &mut self.kept.types;
                let each: Vec<Id> = parts
                    .iter()
                    .map(|&t| types.of(Head::Assoc(r#trait, a), &[t]))
                    .collect();
                (a, types.of(Head::Tuple, &each))
            })
            .collect();
        let member = |f: &mut Self, m: &str, parts: &mut dyn Iterator<Item = &Id>| {
            let name = f.kept.types.sym(m);
            let needs = parts
                .map(|&t| Need::Member {
                    r#trait,
                    args: f.kept.types.list(&[t]),
                    name,
                    types: NONE,
                })
                .collect();
            let function = f.kept.types.sym(&c::kernel::tuple_scope_name(n, m));
            let body = Body {
                opened: vec![],
                needs,
            };
            (name, Some(f.built_in(function, params.clone(), body)))
        };
        let members = vec![
            member(self, "enter", &mut parts.iter()),
            member(self, "exit", &mut parts.iter().rev()),
        ];
        Implementation {
            params,
            head,
            assocs,
            members,
        }
    }

    /// The built-in implementation of `Drop` for a type that is `Discard`
    /// (`values.drop.discard`): it asks for nothing and gives nothing. Its
    /// member is the primitive `drop`, so there is no function to name.
    pub(super) fn drop_of_discard(&mut self, r#trait: Sym) -> Implementation {
        let types = &mut self.kept.types;
        let of = types.leaf(Head::Param(0));
        let params: Params = Arc::new([Param {
            name: types.sym("T"),
            bounds: Arc::new([]),
            linear: false,
            copy: false,
        }]);
        let head = types.list(&[of]);
        let unit = types.of(Head::Tuple, &[]);
        let declared = self.declared_trait(r#trait);
        let assocs = declared.iter().flat_map(|t| &t.assocs);
        let assocs = assocs.map(|&a| (a, unit)).collect();
        Implementation {
            params,
            head,
            assocs,
            members: vec![],
        }
    }

    pub(super) fn read_declared(&mut self, d: Declaration<'p>) -> Declared {
        let mut out = Declared::default();
        let (params, drop) = match d {
            Declaration::Struct(d) => {
                (out.linear, out.copy, out.plain) = (d.linear, d.copy, d.plain);
                out.derived_drop = d.derived_drop;
                out.merged = d.merged;
                (&d.type_params, &d.drop)
            }
            Declaration::Enum(d) => {
                (out.linear, out.copy, out.plain) = (d.linear, d.copy, d.plain);
                out.derived_drop = d.derived_drop;
                out.union = d.union;
                (&d.type_params, &d.drop)
            }
        };
        let names = Names::of(params);
        let mut field = |f: &mut Self, t: &Ty| {
            let t = f.ty(t, &names);
            let asked = match f.kept.types.node(t).head {
                Head::Leaf(s) => matches!(f.kept.types.name(s), STR | NEVER),
                Head::Ptr | Head::Fn(_) | Head::Const(_) => false,
                _ => true,
            };
            if asked && !out.fields.contains(&t) {
                out.fields.push(t);
            }
        };
        match d {
            Declaration::Struct(d) => d.fields.iter().for_each(|(_, t)| field(self, t)),
            Declaration::Enum(d) => {
                let all = d.variants.iter().flat_map(|v| &v.1);
                all.for_each(|t| field(self, t))
            }
        }
        out.drop = drop.as_ref().and_then(|g| match self.callable(g)? {
            Callable::Function(f) => Some(f),
            Callable::Drop | Callable::Lends(_) => None,
        });
        // the parameters after the value, and the result
        if let Some(sig) = out.drop.and_then(|_| self.signature_of(drop.as_deref()?)) {
            let mut asks: Vec<Id> = (sig.params.iter().skip(1))
                .map(|q| self.ty(&q.1.1, &names))
                .collect();
            if let c::FnResult::Owned { ty } = &sig.ret {
                asks.push(self.ty(ty, &names));
            }
            out.drop_asks = asks;
        }
        out
    }
}

pub(super) const STR: &str = "str";
pub(super) const NEVER: &str = "!";

#[derive(Clone, Copy)]
pub(super) enum Declaration<'p> {
    Struct(&'p c::StructDecl),
    Enum(&'p c::EnumDecl),
}

/// What a call of a function is: that function, or the end of a value. The
/// other primitive operations need no instance, and calls of erased functions
/// are removed.
pub(super) enum Callable {
    Function(FnId),
    Drop,
    /// A step that hands out the bytes of a mem block.
    Lends(FnId),
}

impl Callable {
    pub fn runs(sig: &c::FnSig) -> bool {
        !sig.erased && sig.intrinsic.is_none()
    }

    pub fn ends(sig: &c::FnSig) -> bool {
        !sig.erased && sig.intrinsic == Some(Intrinsic::Drop)
    }

    pub fn lends(sig: &c::FnSig) -> bool {
        matches!(sig.intrinsic, Some(Intrinsic::Mem { op }) if op.lends_bytes())
    }
}

/// A direct or dispatched call, a function address that asks for an instance
/// even if the resulting pointer is never invoked, or a trait value of a type
/// with the types that it hides.
#[derive(Debug)]
pub enum InstanceUse<'a> {
    Call(&'a c::Target),
    Address(&'a str, &'a [Ty]),
    TraitValue(&'a Ty, &'a [Ty]),
    /// The arguments of a call that are tuples of places
    /// (`values.place.tuple`), by position; no target for a call through a
    /// pointer. They need no instance.
    Lends(Option<&'a c::Target>, Vec<usize>),
    /// A call through a pointer held in the local, if it is in one, with
    /// the types that the body declares the local with: none for a
    /// parameter, or for a borrowed place. It needs no instance.
    Pointer(Option<&'a str>, Vec<&'a Ty>),
}

/// What the check reads of a body, in order.
pub(crate) enum Ask<'a> {
    Opens { ty: &'a Ty, types: &'a [String] },
    Needs(InstanceUse<'a>),
}

/// The common inputs to the check of what a program needs and to ABI
/// selection, with the statement that each stands in. Indices do not affect
/// which runtime instance is needed for an address.
pub fn instance_uses<'a>(body: &'a Stmt, mut visit: impl FnMut(InstanceUse<'a>, &[u32])) {
    asks(body, |ask, path| {
        if let Ask::Needs(ask) = ask {
            visit(ask, path);
        }
    });
}

/// The local that a place is in, if it is in one.
fn local_of(p: &c::Place) -> Option<&str> {
    use c::Place as P;
    match p {
        P::Loc { x } => Some(x),
        P::Stat { .. } => None,
        P::Field { p, .. }
        | P::Elem { p, .. }
        | P::Range { p, .. }
        | P::Payload { p, .. }
        | P::AnyPayload { p } => local_of(p),
    }
}

/// The types that a body declares a local with.
fn declared_types<'a>(body: &'a Stmt, local: Option<&str>) -> Vec<&'a Ty> {
    let mut types = vec![];
    erase::statements(body, |s, _| match s {
        Stmt::Var { x, ty, .. } if local == Some(x) => types.push(ty),
        _ => {}
    });
    types
}

pub(crate) fn asks<'a>(body: &'a Stmt, mut visit: impl FnMut(Ask<'a>, &[u32])) {
    erase::statements(body, |s, path| {
        let mut needs = |u| visit(Ask::Needs(u), path);
        if let Some(target) = erase::target(s) {
            needs(InstanceUse::Call(target));
        }
        if let Stmt::HoldCall { args, .. }
        | Stmt::Enter { args, .. }
        | Stmt::Assign {
            r: RVal::Call { args, .. } | RVal::CallPtr { args, .. },
            ..
        } = s
        {
            use c::Arg::{Group, Muts, Shrs};
            let parts: Vec<_> = (args.iter().enumerate())
                .filter_map(|(i, a)| {
                    matches!(a, Shrs { .. } | Muts { .. } | Group { .. }).then_some(i)
                })
                .collect();
            if !parts.is_empty() {
                needs(InstanceUse::Lends(erase::target(s), parts));
            }
        }
        if let Stmt::Assign {
            r:
                RVal::CallPtr {
                    o: Operand::Copy { p } | Operand::Move { p },
                    ..
                },
            ..
        } = s
        {
            let local = local_of(p);
            needs(InstanceUse::Pointer(local, declared_types(body, local)));
        }
        if let Stmt::Assign {
            r: RVal::AnyMk { ty, witnesses, .. },
            ..
        } = s
        {
            needs(InstanceUse::TraitValue(ty, witnesses));
        }
        let mut address = |o: &'a Operand| {
            if let Operand::FnAddr { g, types, .. } = o {
                needs(InstanceUse::Address(g, types));
            }
        };
        fn arguments<'b>(args: &'b [c::Arg], mut address: impl FnMut(&'b Operand)) {
            for arg in args {
                if let c::Arg::Val { o } = arg {
                    address(o);
                }
            }
        }
        match s {
            Stmt::Ret { o, .. } | Stmt::Case { o, .. } | Stmt::SelectVal { o, .. } => address(o),
            Stmt::HoldCall { args, .. } | Stmt::Enter { args, .. } => arguments(args, &mut address),
            Stmt::Assign { r, .. } => match r {
                RVal::Use { o }
                | RVal::Repeated { o, .. }
                | RVal::Replace { o, .. }
                | RVal::Transport { o, .. }
                | RVal::AnyMk { o, .. } => address(o),
                RVal::Call { args, .. } | RVal::CallPtr { args, .. } => {
                    if let RVal::CallPtr { o, .. } = r {
                        address(o);
                    }
                    arguments(args, &mut address);
                }
                RVal::Struct { fields, .. } => fields.iter().for_each(|(_, o)| address(o)),
                RVal::Tuple { elems, .. }
                | RVal::Array { elems, .. }
                | RVal::Variant { fields: elems, .. } => elems.iter().for_each(address),
                RVal::Term { .. } | RVal::Len { .. } => {}
            },
            Stmt::OpenAny { ty, types, .. } => visit(Ask::Opens { ty, types }, path),
            _ => {}
        }
    });
}
