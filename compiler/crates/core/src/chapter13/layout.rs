//! The layout of a run-time type (`mach.value`, `Kernel.layoutTerm`): its
//! size and alignment, computed from its fields as the backends compute
//! them (`proverb_codegen::native_layout`), and stated to proofs as a term
//! of the prelude's `Layout`.
//!
//! A type parameter's layout is a variable, and a type made of one has a
//! term over it. Every other layout is a pair of numbers, folded here as
//! the prelude's definitions would reduce, so that the term of a type
//! without parameters does not grow with its fields. The two forms are
//! convertible: folding saves the kernel the reduction and decides nothing.

use proverb_target::layout as numbers;

use super::tree::{apps, c, nat, var};
use super::typeid;
use super::{EnumDecl, Len, Name, StructDecl, TmTree as Tm, Ty};

/// How deep a type's fields may nest by value (`Kernel.fuel`).
const DEPTH: u32 = 64;

/// What computing a layout reads.
pub trait Declarations<'d> {
    /// The target's pointer width.
    fn width(&self) -> u32;
    /// How the target aligns scalars.
    fn scalar_align(&self) -> proverb_target::ScalarAlign;
    fn r#struct(&self, name: &str) -> Option<&'d StructDecl>;
    fn r#enum(&self, name: &str) -> Option<&'d EnumDecl>;
    /// `t` with its associated types resolved where they are known.
    fn normal(&mut self, t: Ty) -> Ty;
    /// *Phantom* (`types.class.phantom`).
    fn phantom(&mut self, t: &Ty) -> bool;
    /// The type `t` that a declaration writes over its parameters `params`,
    /// at the instance `types` with the evidence `es`
    /// (`Kernel.Program.partTyAt`).
    fn part(
        &mut self,
        params: &[super::TyParam],
        types: &[(Name, Ty)],
        es: &[super::Ev],
        t: &Ty,
    ) -> Ty;
    /// The layout of a type parameter or of an associated type of one;
    /// none where it is not known.
    fn open(&mut self, t: &Ty) -> Option<Tm>;
}

pub use proverb_target::layout::max_size;

/// The type of a layout at the pointer width `w` (`Kernel.layoutType`).
pub fn layout_type(w: u32) -> Tm {
    apps(c("Layout", &[]), [nat(max_size(w))])
}

/// The layout of every logical type: none takes any bytes.
pub fn logical(w: u32) -> Tm {
    call(w, "Layout.zero", [])
}

/// The layout of `t` as a term; none where a part's is not known.
///
/// A length that is a const parameter is a parameter where `t` stands: those
/// of a declaration on the way are replaced by its arguments.
pub fn layout_of<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> Option<Tm> {
    let mut walk = Walk {
        d,
        found: Default::default(),
    };
    let layout = of(&mut walk, DEPTH, t.clone())?;
    Some(rule(walk.d).term(layout))
}

/// A layout, or a term for one.
#[derive(Clone)]
enum Layout {
    Known(numbers::Layout),
    Open(Tm),
}

/// Parts being placed (`Layout.Parts`), or a term for them.
enum Parts {
    Known(numbers::Parts),
    Open(Tm),
}

/// One of the prelude's `Layout` definitions at the pointer width `w`.
fn call(w: u32, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
    let max = std::iter::once(nat(max_size(w)));
    apps(c(name, &[]), max.chain(args))
}

/// The prelude's `Layout` definitions for a target.
#[derive(Clone, Copy)]
struct Rule(numbers::Rule);

fn rule<'d, D: Declarations<'d>>(d: &D) -> Rule {
    Rule(numbers::Rule {
        pointer_bits: d.width(),
        scalars: d.scalar_align(),
    })
}

impl Rule {
    fn call(self, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
        call(self.0.pointer_bits, name, args)
    }

    fn term(self, l: Layout) -> Tm {
        match l {
            Layout::Known(l) if l.count == 0 && l.log == 0 => self.call("Layout.zero", []),
            Layout::Known(l) if l.pointer => self.call("Layout.pointer", [nat(l.log.into())]),
            Layout::Known(l) => self.call("Layout.make", [nat(l.log.into()), nat(l.count)]),
            Layout::Open(t) => t,
        }
    }

    fn parts(self, p: Parts) -> Tm {
        match p {
            Parts::Known(p) => {
                let pointer = c(if p.pointer { "Bool.true" } else { "Bool.false" }, &[]);
                apps(
                    c("Layout.placed", &[]),
                    [nat(p.bytes), nat(p.log.into()), pointer],
                )
            }
            Parts::Open(t) => t,
        }
    }

    /// `Layout.aligned`: a struct of the layout `l` declared with the
    /// alignment `n` (`layout.repr.align`).
    fn aligned(self, n: Len, l: Layout) -> Layout {
        let n = match (&l, n) {
            (Layout::Known(l), _) if l.count == 0 => return Layout::Known(*l),
            (Layout::Known(l), Len::Lit { n }) => return Layout::Known(self.0.aligned(*l, n)),
            (_, Len::Lit { n }) => nat(u128::from(n)),
            (_, Len::Param { name }) => var(&name),
        };
        Layout::Open(self.call("Layout.aligned", [n, self.term(l)]))
    }

    fn array(self, l: Layout, n: &Len) -> Layout {
        let n = match (&l, n) {
            (Layout::Known(l), _) if l.count == 0 => return Layout::Known(numbers::Layout::ZERO),
            (Layout::Known(l), Len::Lit { n }) => return Layout::Known(self.0.array(*l, *n)),
            (_, Len::Lit { n }) => nat(u128::from(*n)),
            (_, Len::Param { name }) => var(name),
        };
        Layout::Open(self.call("Layout.array", [self.term(l), n]))
    }

    fn field(self, p: Parts, l: Layout) -> Parts {
        match (p, l) {
            (Parts::Known(p), Layout::Known(l)) => Parts::Known(p.field(l)),
            (p, l) => Parts::Open(self.call("Layout.field", [self.parts(p), self.term(l)])),
        }
    }

    fn variant(self, p: Parts, l: Layout) -> Parts {
        match (p, l) {
            (Parts::Known(p), Layout::Known(l)) => Parts::Known(p.variant(l)),
            (p, l) => Parts::Open(self.call("Layout.variant", [self.parts(p), self.term(l)])),
        }
    }

    fn whole(self, p: Parts) -> Layout {
        match p {
            Parts::Known(p) => Layout::Known(self.0.whole(p)),
            p => Layout::Open(self.call("Layout.whole", [self.parts(p)])),
        }
    }

    fn tagged(self, p: Parts) -> Layout {
        match p {
            Parts::Known(p) => Layout::Known(self.0.tagged(p)),
            p => Layout::Open(self.call("Layout.tagged", [self.parts(p)])),
        }
    }

    fn either(self, a: Layout, b: Layout) -> Layout {
        match (a, b) {
            (Layout::Known(a), Layout::Known(b)) => Layout::Known(self.0.either(a, b)),
            (a, b) => Layout::Open(self.call("Layout.either", [self.term(a), self.term(b)])),
        }
    }

    fn r#struct(self, fields: impl IntoIterator<Item = Layout>) -> Layout {
        self.whole(
            fields
                .into_iter()
                .fold(Parts::Known(numbers::Parts::NONE), |p, l| self.field(p, l)),
        )
    }
}

/// One computation of a layout: what it reads, and the layouts it has found.
struct Walk<'w, D> {
    d: &'w mut D,
    found: Found,
}

/// Layouts by the type and the depth left, for types with arguments: one that
/// holds its argument twice would double the walk at each level. Two types
/// that differ only in their evidence are equal, and stand here side by side.
type Found = crate::intern::FxMap<(Ty, u32), Vec<(Ty, Option<Layout>)>>;

fn of<'d, D: Declarations<'d>>(w: &mut Walk<'_, D>, depth: u32, t: Ty) -> Option<Layout> {
    let depth = depth.checked_sub(1)?;
    let t = w.d.normal(t);
    if !matches!(&t, Ty::Named { args, .. } if !args.is_empty()) {
        return compute(w, depth, t);
    }
    let key = (t, depth);
    if let Some(same) = w.found.get(&key) {
        let same = super::exactly(|| same.iter().find(|(u, _)| *u == key.0));
        if let Some((_, layout)) = same {
            return layout.clone();
        }
    }
    let layout = compute(w, depth, key.0.clone());
    let t = key.0.clone();
    let same = w.found.entry(key).or_default();
    same.push((t, layout.clone()));
    layout
}

/// The layout of `t`, whose associated types are resolved.
fn compute<'d, D: Declarations<'d>>(w: &mut Walk<'_, D>, depth: u32, t: Ty) -> Option<Layout> {
    let rule = rule(w.d);
    let known = Layout::Known;
    // a declaration's parameters, and the types and evidence it is at
    type At<'t> = (&'t [super::TyParam], &'t [(Name, Ty)], &'t [super::Ev]);
    // the run-time fields in order, at `at` where they are a declaration's;
    // a logical one takes no bytes
    fn fields<'a, 'd, D: Declarations<'d>>(
        w: &mut Walk<'_, D>,
        depth: u32,
        ts: impl IntoIterator<Item = &'a Ty>,
        at: Option<At<'_>>,
    ) -> Option<Layout> {
        let ls = ts
            .into_iter()
            .filter(|t| !matches!(t, Ty::Logical { .. }))
            .map(|t| {
                let t = match at {
                    None => t.clone(),
                    Some((params, types, es)) => w.d.part(params, types, es, t),
                };
                of(w, depth, t)
            })
            .collect::<Option<Vec<_>>>()?;
        Some(self::rule(w.d).r#struct(ls))
    }
    Some(match t {
        // a hidden type of a trait value around it has no layout here
        Ty::Param { name } if super::any_binder_depth(&name).is_some() => return None,
        t @ (Ty::Param { .. } | Ty::Assoc { .. }) => Layout::Open(w.d.open(&t)?),
        Ty::Int { width: 0, .. } | Ty::Int { size: true, .. } => known(rule.0.word()),
        Ty::Int { width, .. } => known(rule.0.int(width)),
        Ty::Float { width } => known(rule.0.float(width)),
        Ty::Bool => known(rule.0.bool()),
        Ty::Char => known(rule.0.char()),
        // the address of a slice or text comes with its length, so nothing is
        // known of an address at a type parameter, which may stand for one
        Ty::Static { target } => match *target {
            Ty::Slice { .. } | Ty::Str => known(rule.0.slice()),
            Ty::Param { .. } | Ty::Assoc { .. } => return None,
            _ => known(rule.0.pointer()),
        },
        // `fn.pointer.extern`: an `Option` of either is a nullable pointer
        Ty::Ptr { .. } | Ty::ExternFn { .. } => known(rule.0.pointer()),
        Ty::FnPtr { .. } => known(rule.0.word()),
        Ty::Slice { .. } | Ty::Str => known(rule.0.slice()),
        Ty::Never | Ty::Logical { .. } => known(numbers::Layout::ZERO),
        Ty::Const { .. } | Ty::Value { .. } => return None,
        Ty::Array { elem, len } => {
            let l = of(w, depth, *elem)?;
            rule.array(l, &len)
        }
        Ty::Tuple { elems, .. } => fields(w, depth, &elems, None)?,
        t @ Ty::Named { .. } => {
            let phantom = w.d.phantom(&t);
            let Ty::Named {
                name,
                args,
                evidence,
                ..
            } = t
            else {
                unreachable!("matched above")
            };
            let types = |ps: &[super::TyParam]| -> Vec<(Name, Ty)> {
                ps.iter().map(|q| q.name).zip(args).collect()
            };
            if let Some(s) = w.d.r#struct(&name) {
                let types = types(&s.type_params);
                let at = (&s.type_params[..], &types[..], &evidence.0[..]);
                let l = fields(w, depth, s.fields.iter().map(|f| &f.1), Some(at))?;
                return Some(match &s.align {
                    Some(n) => rule.aligned(n.subst(&types), l),
                    None => l,
                });
            }
            let e = w.d.r#enum(&name)?;
            // a Phantom enum has no tag (`erase.phantom`)
            if phantom {
                return Some(known(numbers::Layout::ZERO));
            }
            let types = types(&e.type_params);
            let at = (&e.type_params[..], &types[..], &evidence.0[..]);
            let mut variants = e
                .variants
                .iter()
                .map(|(_, ts)| fields(w, depth, ts, Some(at)))
                .collect::<Option<Vec<_>>>()?;
            // a struct of C: the tag, then the union of the payloads
            // (`layout.repr.tag`)
            if let Some(tag) = &e.tag {
                let tag = of(w, depth, tag.clone())?;
                let payloads = variants
                    .into_iter()
                    .fold(Parts::Known(numbers::Parts::NONE), |p, l| {
                        rule.variant(p, l)
                    });
                return Some(rule.r#struct([tag, rule.whole(payloads)]));
            }
            if !e.union && variants.len() == 2 {
                let b = variants.pop().expect("two variants");
                let a = variants.pop().expect("two variants");
                return Some(rule.either(a, b));
            }
            let parts = variants
                .into_iter()
                .fold(Parts::Known(numbers::Parts::NONE), |p, l| {
                    rule.variant(p, l)
                });
            match e.union {
                true => rule.whole(parts),
                false => rule.tagged(parts),
            }
        }
        // the payload and the member tables of its bounds: of a size no
        // proof sees, but one for the same bounds and payload layout
        Ty::Any { binders, body, .. } => {
            let keys = binders
                .iter()
                .map(|(bounds, _)| {
                    let paths = bounds
                        .iter()
                        .map(|(r#trait, args)| args.is_empty().then(|| typeid::path(r#trait)));
                    Some(typeid::spine(1, paths.collect::<Option<_>>()?))
                })
                .collect::<Option<_>>()?;
            let body = of(w, depth, *body)?;
            let args = [typeid::spine(0, keys), rule.term(body)];
            Layout::Open(rule.call("Layout.package", args))
        }
    })
}
