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

/// The largest size of a value at the pointer width `w`.
pub fn max_size(w: u32) -> u128 {
    (1 << (w - 1)) - 1
}

/// The type of a layout at the pointer width `w` (`Kernel.layoutType`).
pub fn layout_type(w: u32) -> Tm {
    apps(c("Layout", &[]), [nat(max_size(w))])
}

/// The layout of every logical type: none takes any bytes.
pub fn logical(w: u32) -> Tm {
    Rule(w, None, false).term(Layout::ZERO)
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
    Some(Rule(walk.d.width(), None, written).term(layout))
}

/// Concrete dimensions, with the same overflow checks as a runtime
/// layout query. A type parameter is not a zero-sized field.
pub(super) fn dimensions<'d, D: Declarations<'d>>(d: &mut D, t: &Ty) -> Option<(u128, u128)> {
    let exceeded = Cell::new(false);
    let mut walk = Walk {
        d,
        found: Default::default(),
        exceeded: Some(&exceeded),
        written: false,
    };
    let Layout::Known { log, count, .. } = of(&mut walk, DEPTH, t.clone())? else {
        return None;
    };
    (!exceeded.get()).then_some((count << log, 1 << log))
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
    let types: Vec<_> = decl
        .type_params
        .iter()
        .map(|p| p.name.clone())
        .zip(args.iter().cloned())
        .collect();
    // Check the entire record even for an offset known to be zero.
    // A field after the requested one can make the record oversized.
    let whole = of(&mut walk, DEPTH, t.clone());
    let rule = Rule(walk.d.width(), walk.exceeded, false);
    let offset = |n| {
        Some(FieldOffset {
            bytes: Some(n),
            layout: rule.term(rule.make(0, n)),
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
        if name == field && matches!(placed, Parts::Known { bytes: 0, .. }) {
            return offset(0);
        }
        let ty = walk.d.part(&decl.type_params, &types, &evidence.0, ty);
        let next = of(&mut walk, DEPTH - 1, ty)?;
        if name == field {
            let whole = whole?;
            if matches!(whole, Layout::Known { count: 0, .. }) {
                return offset(0);
            }
            if let (Parts::Known { bytes, .. }, Layout::Known { log, .. }, Layout::Known { .. }) =
                (&placed, &next, &whole)
            {
                return offset(units(*bytes, *log) << *log);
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

/// A layout, `count * 2^log` bytes aligned to `2^log`, or a term for one.
/// `pointer` says that a value is one pointer and nothing else: an enum of
/// it or nothing stores no tag.
#[derive(Clone)]
enum Layout {
    Known {
        log: u32,
        count: u128,
        pointer: bool,
    },
    Open(Tm),
}

/// Parts being placed (`Layout.Parts`): the bytes used so far, the exponent
/// of the largest alignment and whether they are one pointer and nothing
/// else, or a term for them.
enum Parts {
    Known {
        bytes: u128,
        log: u32,
        pointer: bool,
    },
    Open(Tm),
}

impl Layout {
    const ZERO: Layout = Layout::Known {
        log: 0,
        count: 0,
        pointer: false,
    };

    /// `Layout.marked`.
    fn marked(self, pointer: bool) -> Layout {
        match self {
            Layout::Known { log, count, .. } => Layout::Known {
                log,
                count,
                pointer,
            },
            l => l,
        }
    }
}

impl Parts {
    const NONE: Parts = Parts::Known {
        bytes: 0,
        log: 0,
        pointer: false,
    };
}

/// How many times `2^log` covers `bytes`.
fn units(bytes: u128, log: u32) -> u128 {
    bytes.div_ceil(1 << log)
}

/// The prelude's `Layout` definitions at a pointer width.
#[derive(Clone, Copy)]
struct Rule<'a>(u32, Option<&'a Cell<bool>>, bool);

impl Rule<'_> {
    /// Proof terms use the empty layout on overflow (mach.value.size).
    /// Keep the build decision separate from that reduction.
    fn oversized(self) -> Layout {
        if let Some(exceeded) = self.1 {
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

    fn call(self, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
        apps(
            c(name, &[]),
            std::iter::once(nat(max_size(self.0))).chain(args),
        )
    }

    fn term(self, l: Layout) -> Tm {
        match l {
            Layout::Known {
                count: 0, log: 0, ..
            } => self.call("Layout.zero", []),
            Layout::Known {
                log, pointer: true, ..
            } => self.call("Layout.pointer", [nat(log.into())]),
            Layout::Known { log, count, .. } => {
                self.call("Layout.make", [nat(log.into()), nat(count)])
            }
            Layout::Open(t) => t,
        }
    }

    fn parts(self, p: Parts) -> Tm {
        match p {
            Parts::Known {
                bytes,
                log,
                pointer,
            } => {
                let pointer = c(if pointer { "Bool.true" } else { "Bool.false" }, &[]);
                apps(
                    c("Layout.placed", &[]),
                    [nat(bytes), nat(log.into()), pointer],
                )
            }
            Parts::Open(t) => t,
        }
    }

    /// `Layout.make`: the empty layout where it is over the largest size.
    fn make(self, log: u32, count: u128) -> Layout {
        let max = max_size(self.0);
        let fits = 1u128 << log <= max + 1 && count.checked_mul(1 << log).is_some_and(|n| n <= max);
        match fits {
            true => Layout::Known {
                log,
                count,
                pointer: false,
            },
            false => self.oversized(),
        }
    }

    /// A value of `bits` aligned to `align` bytes, which divide its size
    /// (`ScalarAlign.valid`).
    fn scalar(self, bits: u32, align: u32) -> Layout {
        self.make(align.ilog2(), u128::from(bits / 8 / align))
    }

    /// `Layout.aligned`: a struct of the layout `l` declared with the
    /// alignment `n` (`layout.repr.align`).
    fn aligned(self, n: Len, l: Layout) -> Layout {
        if self.2 {
            let n = match &n {
                Len::Lit { n } => nat(u128::from(*n)),
                Len::Param { name } => var(name),
            };
            return Layout::Open(self.call("Layout.aligned", [n, self.term(l)]));
        }
        let n = match (&l, n) {
            (Layout::Known { count: 0, .. }, _) => return l,
            (Layout::Known { log, count, .. }, Len::Lit { n }) => {
                let raised = proverb_target::alignment(n).map_or(0, u64::ilog2);
                return match raised <= *log {
                    true => l,
                    false => self.make(raised, units(count << log, raised)),
                };
            }
            (_, Len::Lit { n }) => nat(u128::from(n)),
            (_, Len::Param { name }) => var(&name),
        };
        Layout::Open(self.call("Layout.aligned", [n, self.term(l)]))
    }

    /// A pointer or a `usize`.
    fn word(self) -> Layout {
        self.scalar(self.0, self.0 / 8)
    }

    /// The address and the length of a slice or of text.
    fn descriptor(self) -> Layout {
        Rule(self.0, self.1, false).r#struct([self.word(), self.word()])
    }

    fn array(self, l: Layout, n: &Len) -> Layout {
        if self.2 {
            let n = match n {
                Len::Lit { n } => nat(u128::from(*n)),
                Len::Param { name } => var(name),
            };
            return Layout::Open(self.call("Layout.array", [self.term(l), n]));
        }
        let n = match (&l, n) {
            (Layout::Known { count: 0, .. }, Len::Lit { .. }) => return Layout::ZERO,
            (Layout::Known { log, count, .. }, Len::Lit { n }) => {
                return match count.checked_mul(u128::from(*n)) {
                    Some(0) => Layout::ZERO,
                    None => self.oversized(),
                    Some(count) => self.make(*log, count),
                };
            }
            (_, Len::Lit { n }) => nat(u128::from(*n)),
            (_, Len::Param { name }) => var(name),
        };
        match l {
            Layout::Known { count: 0, .. } => Layout::ZERO,
            l => Layout::Open(self.call("Layout.array", [self.term(l), n])),
        }
    }

    fn field(self, p: Parts, l: Layout) -> Parts {
        match (p, l) {
            (
                Parts::Known {
                    bytes,
                    log: k,
                    pointer: before,
                },
                Layout::Known {
                    log,
                    count,
                    pointer,
                },
            ) => Parts::Known {
                bytes: (units(bytes, log) + count) << log,
                log: k.max(log),
                pointer: match (bytes, count) {
                    (_, 0) => before,
                    (0, _) => pointer,
                    _ => false,
                },
            },
            (p, l) => Parts::Open(self.call("Layout.field", [self.parts(p), self.term(l)])),
        }
    }

    fn variant(self, p: Parts, l: Layout) -> Parts {
        match (p, l) {
            (Parts::Known { bytes, log: k, .. }, Layout::Known { log, count, .. }) => {
                Parts::Known {
                    bytes: bytes.max(count << log),
                    log: k.max(log),
                    pointer: false,
                }
            }
            (p, l) => Parts::Open(self.call("Layout.variant", [self.parts(p), self.term(l)])),
        }
    }

    fn whole(self, p: Parts) -> Layout {
        match p {
            Parts::Known {
                bytes,
                log,
                pointer,
            } => self.make(log, units(bytes, log)).marked(pointer),
            p => Layout::Open(self.call("Layout.whole", [self.parts(p)])),
        }
    }

    /// The variants after a `u32` tag, at 4 rounded up to their alignment.
    fn tagged(self, p: Parts) -> Layout {
        match p {
            Parts::Known { bytes: 0, .. } => self.scalar(32, 4),
            Parts::Known { bytes, log, .. } => {
                let align = log.max(2);
                self.make(align, units((units(4, log) << log) + bytes, align))
            }
            p => Layout::Open(self.call("Layout.tagged", [self.parts(p)])),
        }
    }

    /// An enum of two variants: the pointer alone where one variant is a
    /// pointer and the other has no bytes, which is stored as null.
    fn either(self, a: Layout, b: Layout) -> Layout {
        let known = |l: &Layout| match *l {
            Layout::Known { count, pointer, .. } => Some((count == 0, pointer)),
            Layout::Open(_) => None,
        };
        match (known(&a), known(&b)) {
            (Some((_, true)), Some((true, _))) => a.marked(false),
            (Some((true, _)), Some((_, true))) => b.marked(false),
            (Some(_), Some(_)) => {
                let parts = [a, b]
                    .into_iter()
                    .fold(Parts::NONE, |p, l| self.variant(p, l));
                self.tagged(parts)
            }
            _ => Layout::Open(self.call("Layout.either", [self.term(a), self.term(b)])),
        }
    }

    /// Preserve an open field layout verbatim for a newtype. The pointer
    /// marker belongs to the single field only. Multiple identical fields
    /// use the array rule, including its check on the total size.
    fn record(self, mut fields: Vec<Layout>) -> Layout {
        if fields.iter().any(|l| matches!(l, Layout::Open(_))) {
            fields.retain(|l| !matches!(l, Layout::Known { count: 0, .. }));
            if let [Layout::Open(first), rest @ ..] = &fields[..]
                && rest
                    .iter()
                    .all(|l| matches!(l, Layout::Open(t) if t == first))
            {
                let n = fields.len() as u64;
                let field = fields.pop().unwrap();
                return if n == 1 {
                    field
                } else {
                    self.array(field, &Len::Lit { n })
                };
            }
        }
        self.r#struct(fields)
    }

    fn r#struct(self, fields: impl IntoIterator<Item = Layout>) -> Layout {
        let start = if self.2 {
            Parts::Open(self.parts(Parts::NONE))
        } else {
            Parts::NONE
        };
        self.whole(fields.into_iter().fold(start, |p, l| self.field(p, l)))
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

/// The layout of `t`, whose associated types are resolved.
fn compute<'d, D: Declarations<'d>>(w: &mut Walk<'_, D>, depth: u32, t: Ty) -> Option<Layout> {
    let rule = Rule(w.d.width(), w.exceeded, w.written);
    let align = w.d.scalar_align();
    // a declaration's parameters, and the types and evidence it is at
    type At<'t> = (&'t [super::TyParam], &'t [(Name, Ty)], &'t [super::Ev]);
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
        Ty::Int { width: 0, .. } | Ty::Int { size: true, .. } => rule.word(),
        Ty::Int { width, .. } => rule.scalar(width, align.int(width)),
        Ty::Float { width } => rule.scalar(width, align.float(width)),
        Ty::Bool => rule.scalar(8, 1),
        Ty::Char => rule.scalar(32, 4),
        // the address of a slice or text comes with its length, so nothing is
        // known of an address at a type parameter, which may stand for one
        Ty::Static { target } => match *target {
            Ty::Slice { .. } | Ty::Str => rule.descriptor(),
            Ty::Param { .. } | Ty::Assoc { .. } => return None,
            _ => rule.word().marked(true),
        },
        // `fn.pointer.extern`: an `Option` of either is a nullable pointer
        Ty::Ptr { .. } | Ty::ExternFn { .. } => rule.word().marked(true),
        Ty::FnPtr { .. } => rule.word(),
        Ty::Slice { elem } => {
            let descriptor = rule.descriptor();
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
        Ty::Str => rule.descriptor(),
        Ty::Never | Ty::Logical { .. } => Layout::ZERO,
        Ty::Const { .. } => return None,
        Ty::Array { elem, len } => {
            let l = of(w, depth, *elem)?;
            rule.array(l, &len)
        }
        Ty::Tuple { elems, .. } => rule.r#struct(fields(w, depth, &elems, None)?),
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
                let field_types = s.fields.iter().map(|f| &f.1);
                let ls = fields(w, depth, field_types.clone(), Some(at))?;
                let l = if w.written {
                    // Decide whether the fields repeat on the declaration.
                    // Substitution can make two distinct parameters equal.
                    let mut ts = field_types.filter(|t| !matches!(t, Ty::Logical { .. }));
                    match ts.next() {
                        None => Layout::ZERO,
                        Some(_) if ls.len() == 1 => ls[0].clone(),
                        Some(t) if ts.all(|u| u == t) => {
                            rule.array(ls[0].clone(), &Len::Lit { n: ls.len() as u64 })
                        }
                        _ => rule.r#struct(ls),
                    }
                } else {
                    rule.record(ls)
                };
                return Some(match &s.align {
                    Some(n) => rule.aligned(n.subst(&types), l),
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
            let mut variants = e
                .variants
                .iter()
                .map(|(_, ts)| fields(w, depth, ts, Some(at)).map(|ls| rule.r#struct(ls)))
                .collect::<Option<Vec<_>>>()?;
            // a struct of C: the tag, then the union of the payloads
            // (`layout.repr.tag`)
            let start = if w.written {
                Parts::Open(rule.parts(Parts::NONE))
            } else {
                Parts::NONE
            };
            if let Some(tag) = &e.tag {
                let tag = of(w, depth, tag.clone())?;
                let payloads = variants.into_iter().fold(start, |p, l| rule.variant(p, l));
                return Some(rule.r#struct([tag, rule.whole(payloads)]));
            }
            if !e.union && variants.len() == 2 {
                let b = variants.pop().expect("two variants");
                let a = variants.pop().expect("two variants");
                return Some(rule.either(a, b));
            }
            let parts = variants.into_iter().fold(start, |p, l| rule.variant(p, l));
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
