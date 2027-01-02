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

use super::conditions::{Read, read};
use super::tree::{apps, c, nat, var};
use super::typeid;
use super::{EnumDecl, Len, Name, StructDecl, TmTree as Tm, Ty};
use std::cell::Cell;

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
///
/// Putting a type in place of a parameter gives the term of the type there:
/// what evidence, facts and types hold as arguments is compared as written.
/// So whatever a type argument may stand in is written out, also where all
/// of it is known. Only a type without arguments is its size and alignment.
pub fn layout_of<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> Option<Tm> {
    layout_term(d, t, true)
}

/// What [`layout_of`] comes to, as far as it is known: equal for two types
/// whose known parts are laid out alike.
pub(super) fn folded<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> Option<Tm> {
    layout_term(d, t, false)
}

fn layout_term<'d, D: Declarations<'d>>(d: &mut D, t: &Ty, written: bool) -> Option<Tm> {
    let mut walk = Walk {
        d,
        found: Default::default(),
        exceeded: None,
        written,
    };
    let layout = of(&mut walk, DEPTH, t.clone())?;
    Some(rule(walk.d, None, written).term(layout))
}

/// Concrete dimensions, with the same overflow checks as a runtime
/// layout query. A type parameter is not a zero-sized field.
pub fn dimensions<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> Option<(u128, u128)> {
    let exceeded = Cell::new(false);
    let mut walk = Walk {
        d,
        found: Default::default(),
        exceeded: Some(&exceeded),
        written: false,
    };
    let Layout::Known(l) = of(&mut walk, DEPTH, t.clone())? else {
        return None;
    };
    (!exceeded.get()).then_some((l.size(), l.align()))
}

/// An accessor cannot lend storage for a type whose parts do not fit.
/// Inspect the actual calculation, even when proof layout maps an
/// oversized array to zero. Unknown generic sizes stay open.
pub fn exceeds_limit<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> bool {
    let exceeded = Cell::new(false);
    let mut walk = Walk {
        d,
        found: Default::default(),
        exceeded: Some(&exceeded),
        written: false,
    };
    let _ = of(&mut walk, DEPTH, t.clone());
    exceeded.get()
}

/// The size or alignment of a layout fits `usize` by `Layout.fits`
/// (`Kernel.primValue`). The offset of a field is the size of the
/// prefix padded to that field's alignment, bounded by the same rule.
pub fn snapshot(w: u32, layout: Tm, size_query: bool) -> Tm {
    use super::tree::{app, usize_snap};
    let max = max_size(w);
    let at = |f: &str| apps(c(f, &[]), [nat(max), layout.clone()]);
    let (size, align) = (at("Layout.size"), at("Layout.align"));
    let size_fits = apps(c("Nat.le", &[]), [size.clone(), nat(max)]);
    let align_fits = apps(
        c("Nat.le", &[]),
        [align.clone(), app(c("Nat.succ", &[]), nat(max))],
    );
    let (e, bound, part) = if size_query {
        (size, max, "And.left")
    } else {
        (align, max + 1, "And.right")
    };
    let proof = apps(
        c("Nat.le_trans", &[]),
        [
            e.clone(),
            nat(bound),
            nat(super::kernel::usize_max(w)),
            apps(c(part, &[]), [size_fits, align_fits, at("Layout.fits")]),
            apps(
                c("Nat.ble.sound", &[]),
                [
                    nat(bound),
                    nat(super::kernel::usize_max(w)),
                    apps(c("Eq.refl", &[1]), [c("Bool", &[]), c("Bool.true", &[])]),
                ],
            ),
        ],
    );
    usize_snap(w, e, proof)
}

/// A field offset (`layout.offset`). The caller has checked visibility and
/// representation. An oversized record has the empty layout in a proof.
pub struct FieldOffset {
    /// Known in a closed instance, or for a leading field.
    pub bytes: Option<u128>,
    /// The layout of the padded prefix, with the enclosing size limit.
    pub layout: Tm,
    /// A part can exceed the limit even if the record's proof layout
    /// fits after replacing that part by the empty layout.
    pub exceeded: bool,
}

pub fn offset_of<'d, D: Declarations<'d>>(d: &mut D, t: &Ty, field: &str) -> Option<FieldOffset> {
    let exceeded = Cell::new(false);
    let mut walk = Walk {
        d,
        found: Default::default(),
        exceeded: Some(&exceeded),
        written: false,
    };
    let t = walk.d.normal(t.clone());
    let Ty::Named {
        name,
        args,
        evidence,
        ..
    } = &t
    else {
        return None;
    };
    let decl = walk.d.r#struct(name)?;
    // the fields of any other lie in an order that this does not find
    if !decl.fixed_layout {
        return None;
    }
    let types: Vec<_> = decl
        .type_params
        .iter()
        .map(|p| p.name)
        .zip(args.iter().cloned())
        .collect();
    // Check the entire record even for an offset known to be zero.
    // A field after the requested one can make the record oversized.
    let whole = of(&mut walk, DEPTH, t.clone());
    let rule = rule(walk.d, walk.exceeded, false);
    let offset = |n| {
        Some(FieldOffset {
            bytes: Some(n),
            layout: rule.term(rule.sized(rule.numbers.make(0, n), n == 0)),
            exceeded: exceeded.get(),
        })
    };
    let mut placed = Parts::NONE;
    for (name, ty) in &decl.fields {
        if matches!(ty, Ty::Logical { .. }) {
            continue;
        }
        // Zero rounded to any alignment is still zero. This also
        // holds when the enclosing record exceeds the size limit.
        if name == field && matches!(placed, Parts::Known(p) if p.bytes == 0) {
            return offset(0);
        }
        // a place, and no spare value, is asked for
        let ty = walk.d.part(&decl.type_params, &types, &evidence.0, ty);
        let next = of(&mut walk, DEPTH - 1, ty)?;
        if name == field {
            let whole = whole?;
            if matches!(whole, Layout::Known(l) if l.count == 0) {
                return offset(0);
            }
            if let (Parts::Known(p), Layout::Known(l), Layout::Known(_)) = (&placed, &next, &whole)
            {
                return offset(p.bytes.next_multiple_of(l.align()));
            }
            // The record may be oversized only at some instantiations.
            // The prelude tests it before returning the padded prefix.
            return Some(FieldOffset {
                bytes: None,
                layout: rule.call(
                    "Layout.offset",
                    [rule.parts(placed), rule.term(next), rule.term(whole)],
                ),
                exceeded: exceeded.get(),
            });
        }
        placed = rule.field(placed, next);
    }
    None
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

impl Layout {
    const ZERO: Layout = Layout::Known(numbers::Layout::ZERO);
}

impl Parts {
    const NONE: Parts = Parts::Known(numbers::Parts::NONE);
}

/// One of the prelude's `Layout` definitions at the pointer width `w`.
fn call(w: u32, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
    let max = std::iter::once(nat(max_size(w)));
    apps(c(name, &[]), max.chain(args))
}

/// The spare values of a type, of which a size depends on the number alone.
fn niche(spare: Option<numbers::Spare>, never: bool) -> Tm {
    let (at, bytes, count) = match spare {
        None if !never => return c("Layout.nothing", &[]),
        None => (0, 0, 0),
        Some(s) => (s.at, s.bytes.into(), s.count()),
    };
    apps(
        c("Layout.niche", &[]),
        [nat(at), nat(bytes), nat(count), flag(never)],
    )
}

fn flag(b: bool) -> Tm {
    c(if b { "Bool.true" } else { "Bool.false" }, &[])
}

/// The prelude's `Layout` definitions for a target.
#[derive(Clone, Copy)]
struct Rule<'a> {
    numbers: numbers::Rule,
    /// Set where a part is over the largest size, if the caller asks.
    exceeded: Option<&'a Cell<bool>>,
    /// Whether what a type argument may stand in is written out.
    written: bool,
}

fn rule<'a, 'd, D: Declarations<'d>>(
    d: &D,
    exceeded: Option<&'a Cell<bool>>,
    written: bool,
) -> Rule<'a> {
    Rule {
        numbers: numbers::Rule {
            pointer_bits: d.width(),
            scalars: d.scalar_align(),
        },
        exceeded,
        written,
    }
}

impl Rule<'_> {
    /// Proof terms use the empty layout on overflow (mach.value.size).
    /// Keep the build decision separate from that reduction.
    fn oversized(self) -> Layout {
        if let Some(exceeded) = self.exceeded {
            // Offsets keep this information out of band so they can
            // still fold the empty extent and diagnose a runtime use.
            exceeded.set(true);
            Layout::ZERO
        } else {
            // This value has extent zero, but is not a valid zero-sized
            // type. Keep that fact even inside an array of length zero.
            Layout::Open(self.call("Layout.overflow", []))
        }
    }

    /// A computed layout. It is empty where it is over the largest size, and
    /// otherwise only where what it is made of is `empty`.
    fn sized(self, l: numbers::Layout, empty: bool) -> Layout {
        match l.count == 0 && !empty {
            true => self.oversized(),
            false => Layout::Known(l),
        }
    }

    fn call(self, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
        call(self.numbers.pointer_bits, name, args)
    }

    fn term(self, l: Layout) -> Tm {
        match l {
            Layout::Known(l) if l == numbers::Layout::ZERO => self.call("Layout.zero", []),
            Layout::Known(l) if l == numbers::Layout::NEVER => self.call("Layout.never", []),
            Layout::Known(l) if l == self.numbers.pointer() => {
                self.call("Layout.pointer", [nat(l.log.into())])
            }
            Layout::Known(l) => {
                let made = self.call("Layout.make", [nat(l.log.into()), nat(l.count)]);
                match l.spare {
                    None if !l.never => made,
                    spare => self.call("Layout.spared", [niche(spare, l.never), made]),
                }
            }
            Layout::Open(t) => t,
        }
    }

    fn parts(self, p: Parts) -> Tm {
        match p {
            Parts::Known(p) => apps(
                c("Layout.placed", &[]),
                [
                    nat(p.bytes),
                    nat(p.log.into()),
                    nat(p.lead.into()),
                    niche(p.spare, p.never),
                ],
            ),
            Parts::Open(t) => t,
        }
    }

    /// `Layout.aligned`: a struct of the layout `l` declared with the
    /// alignment `n` (`layout.repr.align`).
    fn aligned(self, n: Len, l: Layout) -> Layout {
        if self.written {
            let n = match &n {
                Len::Lit { n } => nat(u128::from(*n)),
                Len::Param { name } => var(name),
            };
            return Layout::Open(self.call("Layout.aligned", [n, self.term(l)]));
        }
        let n = match (&l, n) {
            (Layout::Known(l), _) if l.count == 0 => return Layout::Known(*l),
            (Layout::Known(l), Len::Lit { n }) => {
                return self.sized(self.numbers.aligned(*l, n), false);
            }
            (_, Len::Lit { n }) => nat(u128::from(n)),
            (_, Len::Param { name }) => var(&name),
        };
        Layout::Open(self.call("Layout.aligned", [n, self.term(l)]))
    }

    /// The content of a cell, which gives no spare values (`cell.bytes`): an
    /// enum around one has a tag, also where the content is a pointer.
    fn in_cell(self, l: Layout) -> Layout {
        match l {
            Layout::Known(l) => Layout::Known(l.bare()),
            Layout::Open(l) => Layout::Open(self.call("Layout.bare", [l])),
        }
    }

    fn array(self, l: Layout, n: &Len) -> Layout {
        if self.written {
            let n = match n {
                Len::Lit { n } => nat(u128::from(*n)),
                Len::Param { name } => var(name),
            };
            return Layout::Open(self.call("Layout.array", [self.term(l), n]));
        }
        let n = match (&l, n) {
            (Layout::Known(l), _) if *l == numbers::Layout::ZERO => return Layout::ZERO,
            (Layout::Known(l), Len::Lit { n }) => {
                return self.sized(self.numbers.array(*l, *n), *n == 0 || l.count == 0);
            }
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
            Parts::Known(p) => self.sized(self.numbers.whole(p), p.bytes == 0),
            p => Layout::Open(self.call("Layout.whole", [self.parts(p)])),
        }
    }

    /// An enum whose variants have these fields (`layout.enum`).
    fn r#enum(self, variants: Vec<Vec<Layout>>) -> Layout {
        let known: Option<Vec<Vec<numbers::Layout>>> = (variants.iter())
            .map(|fields| {
                let known = |l: &Layout| match l {
                    Layout::Known(l) => Some(*l),
                    Layout::Open(_) => None,
                };
                fields.iter().map(known).collect()
            })
            .collect();
        if let Some(variants) = known.filter(|_| !self.written) {
            let e = self.numbers.r#enum(&variants);
            let over = |l: numbers::Layout, bytes: u128| l.count == 0 && bytes > 0;
            let variant_over = variants.iter().any(|fields| {
                let (parts, _) = numbers::place(fields, 0, 0);
                over(self.numbers.whole(parts), parts.bytes)
            });
            let bytes = match e.tag {
                numbers::Tag::None { .. } => 0,
                _ => 1,
            };
            if !variant_over && !over(e.layout, bytes) {
                return Layout::Known(e.layout);
            }
            // a variant may be over the largest size where the enum isn't
            if self.exceeded.is_some() {
                return self.oversized();
            }
        }
        let max = || nat(max_size(self.numbers.pointer_bits));
        let variants: Vec<Vec<Tm>> = (variants.into_iter())
            .map(|fields| fields.into_iter().map(|l| self.term(l)).collect())
            .collect();
        let place = |start: Tm, tag: Tm, fields: &[Tm]| match fields.len() {
            ..=1 => self.in_row("Layout.field", start, fields),
            _ => self.ordered(start, tag, fields),
        };
        let parts: Vec<Tm> = (variants.iter())
            .map(|v| place(nat(0), nat(0), v))
            .collect();
        let at = |i: usize| nat(i as u128);
        let scan = (parts.iter().cloned().enumerate())
            .fold(self.call("Layout.scanned", []), |scan, (i, p)| {
                self.call("Layout.scan", [scan, p, at(i)])
            });
        let beside = (parts.iter().cloned().enumerate())
            .fold(c("Layout.beside_none", &[]), |beside, (i, p)| {
                self.call("Layout.beside", [scan.clone(), beside, p, at(i)])
            });
        // up to 256 variants have a tag of one byte, whichever can have values
        let (tag, start) = match variants.len() {
            ..=256 => (nat(0), nat(1)),
            _ => {
                let tag = self.call("Layout.tag_log", [scan.clone()]);
                (tag.clone(), apps(c("pow2", &[]), [tag]))
            }
        };
        let after = parts.into_iter().zip(&variants).fold(
            apps(c("Layout.tag", &[]), [tag.clone()]),
            |after, (p, v)| {
                self.call(
                    "Layout.after",
                    [after, p, place(start.clone(), tag.clone(), v)],
                )
            },
        );
        let whole = |bits: u32| flag(self.numbers.scalars.int(bits) == bits / 8);
        Layout::Open(apps(
            c("Layout.enum", &[]),
            [max(), whole(64), whole(128), scan, beside, after, tag],
        ))
    }

    /// Fields one after another from the byte `start`.
    fn in_row(self, next: &str, start: Tm, fields: &[Tm]) -> Tm {
        let none = apps(
            c("Layout.placed", &[]),
            [start, nat(0), nat(0), c("Layout.nothing", &[])],
        );
        (fields.iter().cloned()).fold(none, |p, l| self.call(next, [p, l]))
    }

    /// Fields in the order that their layouts decide (`layout.order`). `least`
    /// is the exponent of an alignment that the whole has at least.
    fn ordered(self, start: Tm, least: Tm, fields: &[Tm]) -> Tm {
        let layout = layout_type(self.numbers.pointer_bits);
        let none = apps(c("List.Nil", &[1]), [layout.clone()]);
        let list = (fields.iter().rev().cloned()).fold(none, |rest, l| {
            apps(c("List.Cons", &[1]), [layout.clone(), l, rest])
        });
        self.call("Layout.ordered", [start, least, list])
    }

    /// Preserve an open field layout verbatim for a newtype. Multiple identical fields
    /// use the array rule, including its check on the total size.
    fn record(self, mut fields: Vec<Layout>, order: &Order) -> Layout {
        if fields.iter().any(|l| matches!(l, Layout::Open(_))) {
            fields.retain(|l| !matches!(l, Layout::Known(l) if *l == numbers::Layout::ZERO));
            if let [Layout::Open(first), rest @ ..] = &fields[..]
                && rest
                    .iter()
                    .all(|l| matches!(l, Layout::Open(t) if t == first))
            {
                let n = fields.len();
                let field = fields.pop().unwrap();
                return if n == 1 {
                    field
                } else {
                    self.repeated(field, n, order)
                };
            }
        }
        self.r#struct(fields, order)
    }

    /// A struct of `n` fields of the layout `l`, at least two
    /// (`Layout.repeated`).
    fn repeated(self, l: Layout, n: usize, order: &Order) -> Layout {
        if !self.written && matches!((&l, order.least()), (Layout::Known(_), Some(_))) {
            return self.r#struct(vec![l; n], order);
        }
        let args = [order.term(), self.term(l), nat(n as u128)];
        Layout::Open(self.call("Layout.repeated", args))
    }

    /// A struct, a tuple or a variant of these fields, without the alignment
    /// that it is declared with.
    fn r#struct(self, fields: Vec<Layout>, order: &Order) -> Layout {
        let known: Option<Vec<_>> = (fields.iter())
            .map(|l| match l {
                Layout::Known(l) => Some(*l),
                Layout::Open(_) => None,
            })
            .collect();
        let parts = match (known, order.least()) {
            (Some(fields), Some(least)) if !self.written => Parts::Known(
                match order.fixed {
                    true => numbers::as_declared(&fields, least),
                    false => numbers::place(&fields, 0, least),
                }
                .0,
            ),
            _ => {
                let fields: Vec<_> = fields.into_iter().map(|l| self.term(l)).collect();
                let row = |next| self.in_row(next, nat(0), &fields);
                Parts::Open(match (fields.len(), order.fixed) {
                    (..=1, _) => row("Layout.field"),
                    (_, false) => self.ordered(nat(0), order.term(), &fields),
                    (_, true) => apps(
                        c("Layout.better", &[]),
                        [order.term(), row("Layout.field"), row("Layout.field_last")],
                    ),
                })
            }
        };
        self.whole(parts)
    }
}

/// How the fields of a struct lie.
#[derive(Default)]
struct Order {
    /// As they are declared (`layout.repr`), and not as `layout.order` has it.
    fixed: bool,
    /// The alignment that the struct declares (`layout.repr.align`).
    align: Option<Len>,
}

impl Order {
    const FIXED: Order = Order {
        fixed: true,
        align: None,
    };

    /// The exponent of the alignment, where it is known.
    fn least(&self) -> Option<u32> {
        match &self.align {
            None => Some(0),
            Some(Len::Lit { n }) => Some(proverb_target::alignment(*n).map_or(0, u64::ilog2)),
            Some(Len::Param { .. }) => None,
        }
    }

    fn term(&self) -> Tm {
        let n = match &self.align {
            None => return nat(0),
            Some(Len::Lit { n }) => nat(u128::from(*n)),
            Some(Len::Param { name }) => var(name),
        };
        apps(c("Layout.exponent", &[]), [n])
    }
}

/// One computation of a layout: what it reads, and the layouts it has found.
struct Walk<'w, D> {
    d: &'w mut D,
    found: Found,
    exceeded: Option<&'w Cell<bool>>,
    /// Whether what a type argument may stand in is written out.
    written: bool,
}

/// Layouts by the type and the depth left, for types with arguments: one that
/// holds its argument twice would double the walk at each level. Two types
/// that differ only in their evidence are equal, and stand here side by side.
type Found = crate::intern::FxMap<(Ty, u32, bool), Vec<(Ty, Option<Layout>)>>;

fn of<'d, D: Declarations<'d>>(w: &mut Walk<'_, D>, depth: u32, t: Ty) -> Option<Layout> {
    let depth = depth.checked_sub(1)?;
    let t = w.d.normal(t);
    match &t {
        Ty::Named { args, .. } if !args.is_empty() => {}
        // nothing in it can stand for a parameter
        Ty::Named { .. } => {
            let written = std::mem::replace(&mut w.written, false);
            let layout = compute(w, depth, t);
            w.written = written;
            return layout;
        }
        _ => return compute(w, depth, t),
    }
    let key = (t, depth, w.written);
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

/// A declaration's parameters, and the types and evidence it is at.
type At<'t> = (&'t [super::TyParam], &'t [(Name, Ty)], &'t [super::Ev]);

/// The run-time fields of a struct in order, and what a cell holds. The
/// conditions on a number give it its spare values (`core.check.spare`).
fn struct_fields<'d, D: Declarations<'d>>(
    w: &mut Walk<'_, D>,
    depth: u32,
    s: &StructDecl,
    (params, types, es): At<'_>,
) -> Option<Vec<Layout>> {
    let stored = s.stored().filter(|(_, t)| !matches!(t, Ty::Logical { .. }));
    stored
        .map(|(f, t)| {
            let t = w.d.part(params, types, es, t);
            let l = of(w, depth, t.clone())?;
            if s.conditions.is_empty() {
                return Some(l);
            }
            let t = w.d.normal(t);
            let (Read::Spare(spare), Layout::Known(l)) = (read(s, types, f, &t, w.d.width()), &l)
            else {
                return match read(s, types, f, &t, w.d.width()) {
                    Read::Open => None,
                    _ => Some(l),
                };
            };
            Some(Layout::Known(numbers::Layout { spare, ..*l }))
        })
        .collect()
}

/// The layout of `t`, whose associated types are resolved.
fn compute<'d, D: Declarations<'d>>(w: &mut Walk<'_, D>, depth: u32, t: Ty) -> Option<Layout> {
    let rule = rule(w.d, w.exceeded, w.written);
    let known = Layout::Known;
    // the run-time fields in order, at `at` where they are a declaration's;
    // a logical one takes no bytes
    fn fields<'a, 'd, D: Declarations<'d>>(
        w: &mut Walk<'_, D>,
        depth: u32,
        ts: impl IntoIterator<Item = &'a Ty>,
        at: Option<At<'_>>,
    ) -> Option<Vec<Layout>> {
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
        Some(ls)
    }
    Some(match t {
        // a hidden type of a trait value around it has no layout here
        Ty::Param { name } if super::any_binder_depth(&name).is_some() => return None,
        t @ (Ty::Param { .. } | Ty::Assoc { .. }) => Layout::Open(w.d.open(&t)?),
        Ty::Int { width: 0, .. } | Ty::Int { size: true, .. } => known(rule.numbers.word()),
        Ty::Int { width, .. } => known(rule.numbers.int(width)),
        Ty::Float { width } => known(rule.numbers.float(width)),
        Ty::Bool => known(rule.numbers.bool()),
        Ty::Char => known(rule.numbers.char()),
        // the address of a slice or text comes with its length, so nothing is
        // known of an address at a type parameter, which may stand for one
        Ty::Static { target } => match *target {
            Ty::Slice { .. } | Ty::Str => known(rule.numbers.slice()),
            Ty::Param { .. } | Ty::Assoc { .. } => return None,
            _ => known(rule.numbers.pointer()),
        },
        // none of these is null, so an `Option` of one is a nullable pointer
        // (`fn.pointer.extern`)
        Ty::Ptr { .. } | Ty::ExternFn { .. } | Ty::FnPtr { .. } => known(rule.numbers.pointer()),
        Ty::Slice { elem } => {
            let descriptor = known(rule.numbers.slice());
            // Descriptor placement never inspects the borrowed storage.
            // In proofs a slice inherits its element's range condition
            // even when substituted for a trait's abstract Self.
            if w.written {
                let element = of(w, depth, *elem)?;
                Layout::Open(rule.call("Layout.slice", [rule.term(element), rule.term(descriptor)]))
            } else if w.exceeded.is_none()
                && let Layout::Open(element) = of(w, depth, *elem)?
            {
                Layout::Open(rule.call("Layout.slice", [element, rule.term(descriptor)]))
            } else {
                descriptor
            }
        }
        Ty::Str => known(rule.numbers.slice()),
        Ty::Never => known(numbers::Layout::NEVER),
        Ty::Logical { .. } => Layout::ZERO,
        Ty::Const { .. } => return None,
        Ty::Array { elem, len } => {
            let l = of(w, depth, *elem)?;
            rule.array(l, &len)
        }
        Ty::Tuple { elems, .. } => {
            rule.r#struct(fields(w, depth, &elems, None)?, &Order::default())
        }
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
                let field_types = s.parts();
                let ls = struct_fields(w, depth, s, at)?;
                let order = Order {
                    fixed: s.fixed_layout,
                    align: s.align.as_ref().map(|n| n.subst(&types)),
                };
                let l = if w.written {
                    // Decide whether the fields repeat on the declaration.
                    // Substitution can make two distinct parameters equal.
                    let mut ts = field_types.filter(|t| !matches!(t, Ty::Logical { .. }));
                    match ts.next() {
                        None => Layout::ZERO,
                        Some(_) if ls.len() == 1 => ls[0].clone(),
                        Some(t) if s.conditions.is_empty() && ts.all(|u| u == t) => {
                            rule.repeated(ls[0].clone(), ls.len(), &order)
                        }
                        _ => rule.r#struct(ls, &order),
                    }
                } else {
                    rule.record(ls, &order)
                };
                let l = match s.cell {
                    Some(_) => rule.in_cell(l),
                    None => l,
                };
                return Some(match order.align {
                    Some(n) => rule.aligned(n, l),
                    None => l,
                });
            }
            let e = w.d.r#enum(&name)?;
            // a Phantom enum has no tag (`erase.phantom`)
            if phantom {
                return Some(Layout::ZERO);
            }
            let types = types(&e.type_params);
            let at = (&e.type_params[..], &types[..], &evidence.0[..]);
            let variants = (e.variants.iter())
                .map(|(_, ts)| fields(w, depth, ts, Some(at)))
                .collect::<Option<Vec<_>>>()?;
            if !e.union && e.tag.is_none() {
                return Some(rule.r#enum(variants));
            }
            let start = if w.written {
                Parts::Open(rule.parts(Parts::NONE))
            } else {
                Parts::NONE
            };
            let order = Order {
                fixed: e.fixed_layout || e.tag.is_some(),
                align: None,
            };
            let payloads = (variants.into_iter())
                .fold(start, |p, ls| rule.variant(p, rule.r#struct(ls, &order)));
            let union = rule.whole(payloads);
            match &e.tag {
                // a struct of C: the tag, then the union of the payloads
                // (`layout.repr.tag`)
                Some(tag) if !e.union => {
                    let tag = of(w, depth, tag.clone())?;
                    rule.r#struct(vec![tag, union], &Order::FIXED)
                }
                _ => union,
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
                        .map(|b| b.1.is_empty().then(|| typeid::path(&b.0)));
                    Some(typeid::spine(1, paths.collect::<Option<_>>()?))
                })
                .collect::<Option<_>>()?;
            let body = of(w, depth, *body)?;
            let args = [typeid::spine(0, keys), rule.term(body)];
            Layout::Open(rule.call("Layout.package", args))
        }
    })
}
