//! What the arms of a match cover (`ops.match.exhaustive`,
//! `ops.match.unreachable`): the patterns read as [`usefulness`] reads
//! them, the shapes of the checker's types, and the values an error names.

use super::usefulness::{self as u, Ctor, Int, Pat, Shape, Shapes, Usefulness, Witness};
use super::{Fcx, and_list, is_pattern};
use crate::codes;
use crate::items::{AdtKind, Mode, Reader};
use crate::ty::{IntTy, Kind, Store, Ty};
use proverb_resolve::{Def, ItemId, ItemKind, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The values of a constant a pattern names, when its initializer is a
/// literal or names another such constant.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ConstValue {
    Int(i128),
    Char(char),
    Bool(bool),
}

/// What a pattern became: its reading, and whether it names a constant
/// whose value is not known here. Such a pattern covers nothing, and is
/// never reported unreachable.
struct Lowered {
    pat: Pat,
    opaque: bool,
}

/// A pattern an error has been reported for, or that does not fit its
/// type: it covers nothing, and is not itself checked.
fn reported(opaque: &mut bool) -> Pat {
    *opaque = true;
    Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new())
}

const SURROGATES: (Int, Int) = (0xD800, 0xDFFF);

/// The range of an integer type, encoded. `usize` and `isize` reach past
/// every literal, so only `_`, a binding or an open range covers them
/// (`ops.match.exhaustive`).
fn int_domain(t: IntTy) -> (Int, Int) {
    let bits = match t {
        IntTy::I8 | IntTy::U8 => 8,
        IntTy::I16 | IntTy::U16 => 16,
        IntTy::I32 | IntTy::U32 => 32,
        IntTy::I64 | IntTy::U64 => 64,
        IntTy::I128 | IntTy::U128 => 128,
        IntTy::Isize | IntTy::Usize => return (0, Int::MAX),
    };
    if t.signed() {
        let max = if bits == 128 {
            i128::MAX
        } else {
            (1i128 << (bits - 1)) - 1
        };
        (u::signed(-max - 1), u::signed(max))
    } else if bits == 128 {
        (0, u128::MAX)
    } else {
        (0, (1u128 << bits) - 1)
    }
}

fn encode(t: IntTy, v: i128) -> Int {
    if t.signed() || matches!(t, IntTy::Isize) {
        u::signed(v)
    } else {
        v as u128
    }
}

/// The shapes of the checker's types.
struct Types<'a, 'c, 'r> {
    fcx: &'a mut Fcx<'c, 'r>,
}

impl Shapes for Types<'_, '_, '_> {
    type Ty = Ty;
    fn shape(&mut self, ty: Ty) -> Shape<Ty> {
        self.fcx.shape(ty)
    }
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// The kind of `ty` as patterns see it: a run-time struct's or enum's
    /// model `<S<A..> as Model>::M` is matched as `S<A..>` is, its parts
    /// read at their models (`shape`).
    fn pattern_kind(&mut self, ty: Ty) -> Kind {
        match self.model_view(ty) {
            Some((id, l, _)) => Kind::Adt(id, l),
            None => self.kind(ty),
        }
    }

    fn shape(&mut self, ty: Ty) -> Shape<Ty> {
        let Some((id, l, view)) = self.model_view(ty) else {
            return self.own_shape(ty);
        };
        let adt = self.mk(Kind::Adt(id, l));
        let models = |cx: &mut Self, parts: Vec<Ty>| -> Vec<Ty> {
            parts
                .into_iter()
                .map(|t| match cx.kind(t) {
                    // a logical field, not matched here
                    Kind::Var(_) => t,
                    _ => cx.part_model(view, t),
                })
                .collect()
        };
        match self.own_shape(adt) {
            Shape::Variants(vs) => {
                Shape::Variants(vs.into_iter().map(|p| models(self, p)).collect())
            }
            Shape::Single(parts) => Shape::Single(models(self, parts)),
            s => s,
        }
    }

    fn own_shape(&mut self, ty: Ty) -> Shape<Ty> {
        match self.kind(ty) {
            Kind::Bool => Shape::Variants(vec![vec![], vec![]]),
            Kind::Never => Shape::Variants(Vec::new()),
            Kind::Int(t) => Shape::Ints(vec![int_domain(t)]),
            Kind::Char => Shape::Ints(vec![(0, SURROGATES.0 - 1), (SURROGATES.1 + 1, 0x10FFFF)]),
            Kind::Tuple(l) => Shape::Single(self.tys.list(l).to_vec()),
            // one value, the body: what it is matched against is the body's
            // shape, whatever the hidden types are (`gen.any.destructure`)
            Kind::Any(_, body) => Shape::Single(vec![body]),
            Kind::Array(elem, len) => Shape::Slice {
                elem,
                len: self.kind(len).number().map(|n| n as usize),
            },
            Kind::Slice(elem) => Shape::Slice { elem, len: None },
            Kind::Adt(id, l) => {
                let args = self.tys.list(l).to_vec();
                let Some(adt) = self.cx.sigs.adts.get(&id) else {
                    return Shape::Opaque;
                };
                match (adt.kind, adt.variants.is_empty()) {
                    // a union's variants partition its values as an enum's
                    // do; which one a value is, a proof says (`ops.union`)
                    (AdtKind::Enum, _) | (AdtKind::Union, false) => {
                        let variants: Vec<Vec<Ty>> =
                            adt.variants.iter().map(|v| v.payload.clone()).collect();
                        Shape::Variants(
                            variants
                                .into_iter()
                                .map(|p| p.into_iter().map(|t| self.tys.subst(t, &args)).collect())
                                .collect(),
                        )
                    }
                    (AdtKind::Struct, _) => {
                        let fields: Vec<(Ty, bool)> =
                            adt.fields.iter().map(|f| (f.ty, f.logical)).collect();
                        Shape::Single(
                            fields
                                .into_iter()
                                .map(|(t, logical)| {
                                    if logical {
                                        self.unknown()
                                    } else {
                                        self.tys.subst(t, &args)
                                    }
                                })
                                .collect(),
                        )
                    }
                    (AdtKind::Union, true) => Shape::Opaque,
                }
            }
            _ => Shape::Opaque,
        }
    }

    /// The value of a constant, when its initializer is a literal or names
    /// another such constant.
    pub(crate) fn const_value(&self, id: ItemId) -> Option<ConstValue> {
        const_value(&self.cx.reader, id)
    }

    /// A single value of type `ty` as a constructor.
    fn value_ctor(&self, ty: Ty, v: ConstValue) -> Option<Ctor> {
        match (self.kind(ty), v) {
            (Kind::Int(t), ConstValue::Int(n)) => {
                // a value outside the type has been reported
                if n < 0 && !t.signed() {
                    return None;
                }
                let e = encode(t, n);
                let (lo, hi) = int_domain(t);
                (lo <= e && e <= hi).then_some(Ctor::Range(e, e))
            }
            (Kind::Char, ConstValue::Char(c)) => Some(Ctor::Range(c as Int, c as Int)),
            (Kind::Bool, ConstValue::Bool(b)) => Some(Ctor::Variant(usize::from(!b))),
            _ => None,
        }
    }

    /// The value a literal pattern or range end stands for.
    fn literal_value(&self, p: Node<'_>) -> Option<ConstValue> {
        let negative = p.child(K::Minus).is_some();
        let tok = p.children().find(|c| c.kind() != K::Minus)?;
        let text = tok.text(self.text);
        match tok.kind() {
            K::Int => {
                let (v, _) = super::int_value(text)?;
                let v = i128::try_from(v).ok()?;
                Some(ConstValue::Int(if negative { -v } else { v }))
            }
            K::Char => proverb_syntax::lex::char_value(text).map(|c| {
                if text.starts_with('b') {
                    ConstValue::Int(c as i128)
                } else {
                    ConstValue::Char(c)
                }
            }),
            K::True => Some(ConstValue::Bool(true)),
            K::False => Some(ConstValue::Bool(false)),
            _ => None,
        }
    }

    /// The value of a range end or a single name matched against: `None`
    /// when not known, with `opaque` set.
    fn end_value(&self, end: Node<'_>) -> Option<ConstValue> {
        match end.kind() {
            K::LitPat => self.literal_value(end),
            K::IdentPat | K::PathPat => {
                let name = end.children().filter(|c| c.kind() == K::Ident).last()?;
                match self.cx.reader.def(self.file, name.index())? {
                    Def::Item(id) => self.const_value(id),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn variant_of(&mut self, p: Node<'r>, ty: Ty) -> Option<(ItemId, usize)> {
        let name = p
            .children()
            .take_while(|c| !matches!(c.kind(), K::LParen | K::LBrace))
            .filter(|c| c.kind() == K::Ident)
            .last()?;
        match self.def_for(name, Some(ty))? {
            Def::Variant(id, i) => Some((id, i as usize)),
            _ => None,
        }
    }

    /// A pattern of a value of type `ty`, as usefulness reads it.
    fn lower_pat(&mut self, p: Node<'r>, ty: Ty, opaque: &mut bool) -> Pat {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        match p.kind() {
            K::WildPat | K::RestPat => Pat::Wild,
            K::ParenPat | K::RefPat => match subs.first() {
                Some(s) => self.lower_pat(*s, ty, opaque),
                None => reported(opaque),
            },
            K::WitnessPat => match subs.first() {
                Some(s) => self.lower_pat(*s, ty, opaque),
                None => reported(opaque),
            },
            K::OrPat => Pat::Or(
                subs.iter()
                    .map(|s| self.lower_pat(*s, ty, opaque))
                    .collect(),
            ),
            K::BindPat => {
                // `x @ p` matches what `p` does; `Arm @ h` what `Arm` does
                let first = subs.first().copied();
                let binds = first.and_then(|f| f.child(K::Ident)).is_some_and(|n| {
                    matches!(
                        self.cx.reader.def(self.file, n.index()),
                        None | Some(Def::Local(_))
                    )
                });
                match (binds, first, subs.get(1)) {
                    (true, _, Some(s)) => self.lower_pat(*s, ty, opaque),
                    (false, Some(f), _) => self.lower_pat(f, ty, opaque),
                    _ => reported(opaque),
                }
            }
            K::IdentPat => {
                let Some(name) = p.child(K::Ident) else {
                    return reported(opaque);
                };
                match self.def_for(name, Some(ty)) {
                    Some(Def::Variant(..)) => self.lower_variant(p, ty, &subs, opaque),
                    Some(Def::Item(id)) => {
                        match self.const_value(id).and_then(|v| self.value_ctor(ty, v)) {
                            Some(c) => Pat::Ctor(c, Vec::new()),
                            None => {
                                *opaque = true;
                                Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new())
                            }
                        }
                    }
                    // a const generic parameter, reported
                    Some(Def::Local(l)) if l.kind == LocalKind::Generic => reported(opaque),
                    // `Set` or `Unset` for no register, reported
                    Some(Def::Member) => reported(opaque),
                    _ => Pat::Wild,
                }
            }
            K::LitPat => {
                let Some(tok) = p.children().find(|c| c.kind() != K::Minus) else {
                    return reported(opaque);
                };
                match tok.kind() {
                    K::Str | K::Float => {
                        Pat::Ctor(Ctor::Lit(self.literal_id(tok.text(self.text))), Vec::new())
                    }
                    _ => match self.literal_value(p).and_then(|v| self.value_ctor(ty, v)) {
                        Some(c) => Pat::Ctor(c, Vec::new()),
                        // a literal of another type, or out of range, has
                        // been reported: it covers nothing
                        None => {
                            *opaque = true;
                            Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new())
                        }
                    },
                }
            }
            K::RangePat => self.lower_range(p, ty, opaque),
            K::TuplePat => {
                let Kind::Tuple(l) = self.kind(ty) else {
                    return reported(opaque);
                };
                let parts = self.tys.list(l).to_vec();
                Pat::Ctor(Ctor::Single, self.positional(&subs, &parts, opaque))
            }
            K::PathPat | K::TupleStructPat => {
                if self.variant_of(p, ty).is_some() {
                    self.lower_variant(p, ty, &subs, opaque)
                } else {
                    match self.shape(ty) {
                        Shape::Single(parts) => {
                            Pat::Ctor(Ctor::Single, self.positional(&subs, &parts, opaque))
                        }
                        _ => reported(opaque),
                    }
                }
            }
            K::StructPat => {
                let Kind::Adt(id, _) = self.pattern_kind(ty) else {
                    return reported(opaque);
                };
                let Shape::Single(parts) = self.shape(ty) else {
                    return reported(opaque);
                };
                let names: Vec<String> = self.cx.sigs.adts[&id]
                    .fields
                    .iter()
                    .map(|f| f.name.clone())
                    .collect();
                let mut fields = vec![Pat::Wild; parts.len()];
                for f in p.children().filter(|c| c.kind() == K::FieldPat) {
                    let Some(name) = f.child(K::Ident) else {
                        continue;
                    };
                    let Some(i) = names.iter().position(|n| n == name.text(self.text)) else {
                        continue;
                    };
                    if let Some(sub) = f.children().find(|c| is_pattern(c.kind())) {
                        fields[i] = self.lower_pat(sub, parts[i], opaque);
                    }
                }
                Pat::Ctor(Ctor::Single, fields)
            }
            K::SlicePat => self.lower_slice(p, ty, &subs, opaque),
            _ => reported(opaque),
        }
    }

    fn literal_id(&mut self, text: &str) -> u32 {
        match self.pattern_literals.iter().position(|l| l == text) {
            Some(i) => i as u32,
            None => {
                self.pattern_literals.push(text.to_string());
                (self.pattern_literals.len() - 1) as u32
            }
        }
    }

    /// The parts of a tuple, a tuple struct or a variant: `..` stands for
    /// the parts not written.
    fn positional(&mut self, subs: &[Node<'r>], parts: &[Ty], opaque: &mut bool) -> Vec<Pat> {
        let rest = subs.iter().position(|s| s.kind() == K::RestPat);
        let mut out = vec![Pat::Wild; parts.len()];
        let written = subs.len() - usize::from(rest.is_some());
        if written > parts.len() || (rest.is_none() && written != parts.len()) {
            // the count has been reported
            *opaque = true;
            return out;
        }
        for (i, s) in subs.iter().enumerate() {
            let at = match rest {
                Some(r) if i == r => continue,
                Some(r) if i > r => parts.len() - (subs.len() - i),
                _ => i,
            };
            out[at] = self.lower_pat(*s, parts[at], opaque);
        }
        out
    }

    fn lower_variant(&mut self, p: Node<'r>, ty: Ty, subs: &[Node<'r>], opaque: &mut bool) -> Pat {
        let Some((_, i)) = self.variant_of(p, ty) else {
            return reported(opaque);
        };
        let Shape::Variants(vs) = self.shape(ty) else {
            return reported(opaque);
        };
        let Some(parts) = vs.get(i) else {
            return reported(opaque);
        };
        let fields = self.positional(subs, parts, opaque);
        Pat::Ctor(Ctor::Variant(i), fields)
    }

    /// `a..=b`, `a..b`, `a..`, `..=b`, `..b` (`ops.pat.range`). A range that
    /// matches no value of its type is an error.
    fn lower_range(&mut self, p: Node<'r>, ty: Ty, opaque: &mut bool) -> Pat {
        let ends: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let op = p
            .children()
            .find(|c| matches!(c.kind(), K::DotDot | K::DotDotEq));
        let inclusive = op.is_some_and(|o| o.kind() == K::DotDotEq);
        let starts_open = p.children().next().is_some_and(|c| c.is_token());
        let (lo_node, hi_node) = match (starts_open, ends.as_slice()) {
            (true, [hi]) => (None, Some(*hi)),
            (false, [lo]) => (Some(*lo), None),
            (false, [lo, hi]) => (Some(*lo), Some(*hi)),
            _ => return reported(opaque),
        };
        let domain = match self.shape(ty) {
            Shape::Ints(d) => d,
            // a range of another type has been reported
            _ => {
                *opaque = true;
                return Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new());
            }
        };
        let (min, max) = (domain[0].0, domain[domain.len() - 1].1);
        let value = |s: &Self, n: Option<Node<'r>>| -> Option<Option<Int>> {
            let Some(n) = n else { return Some(None) };
            match s.end_value(n).and_then(|v| s.value_ctor(ty, v)) {
                Some(Ctor::Range(v, _)) => Some(Some(v)),
                _ => None,
            }
        };
        let (Some(lo), Some(hi)) = (value(self, lo_node), value(self, hi_node)) else {
            *opaque = true;
            return Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new());
        };
        let lo = lo.unwrap_or(min);
        let hi = match hi {
            None => Some(max),
            Some(h) if inclusive => Some(h),
            Some(h) => h.checked_sub(1),
        };
        let empty = match hi {
            None => true,
            Some(hi) => lo > hi || domain.iter().all(|&(a, b)| hi < a || lo > b),
        };
        if empty {
            let shown = self.show(ty);
            let text = &self.text[p.span().start as usize..p.span().end as usize];
            self.report(
                Diagnostic::new(
                    codes::EMPTY_RANGE,
                    format!("the range `{text}` matches nothing"),
                    p.span(),
                    format!("no `{shown}` is in it"),
                )
                .note("`a..=b` matches the values from `a` to `b`, both included; `a..b` leaves out `b`")
                .help("write the smaller end first"),
            );
            *opaque = true;
            return Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new());
        }
        Pat::Ctor(Ctor::Range(lo, hi.unwrap_or(max)), Vec::new())
    }

    /// `[p, .., q]` (`ops.pat.slice`).
    fn lower_slice(&mut self, _p: Node<'r>, ty: Ty, subs: &[Node<'r>], opaque: &mut bool) -> Pat {
        let elem = match self.kind(ty) {
            Kind::Array(e, _) | Kind::Slice(e) => e,
            _ => return reported(opaque),
        };
        let is_rest = |s: &Node<'_>| {
            s.kind() == K::RestPat
                || (s.kind() == K::BindPat && s.children().any(|c| c.kind() == K::RestPat))
        };
        let rest = subs.iter().position(is_rest);
        let parts: Vec<Pat> = subs
            .iter()
            .filter(|s| !is_rest(s))
            .map(|s| self.lower_pat(*s, elem, opaque))
            .collect();
        let len = parts.len();
        // a pattern of the wrong length for its array has been reported
        if let Kind::Array(_, n) = self.kind(ty)
            && let Some(n) = self.kind(n).number()
            && (len as u64 > n || (rest.is_none() && len as u64 != n))
        {
            *opaque = true;
            return Pat::Ctor(Ctor::Lit(u32::MAX), Vec::new());
        }
        Pat::Ctor(
            Ctor::Slice {
                len,
                var: rest.is_some(),
                prefix: rest.unwrap_or(len),
            },
            parts,
        )
    }

    /// A witness as the source writes the value.
    fn render(&mut self, w: &Witness, ty: Ty) -> String {
        let Witness::Ctor(c, fields) = w else {
            return "_".into();
        };
        match (self.pattern_kind(ty), c) {
            (Kind::Bool, Ctor::Variant(i)) => (if *i == 0 { "true" } else { "false" }).into(),
            (Kind::Int(t), Ctor::Range(v, _)) => {
                if matches!(t, IntTy::Usize | IntTy::Isize) {
                    let n = if t == IntTy::Isize {
                        u::unsigned_to_signed(*v)
                    } else if *v > u64::MAX as u128 {
                        return "_".into();
                    } else {
                        *v as i128
                    };
                    if t == IntTy::Isize && (n > i64::MAX as i128 || n < i64::MIN as i128) {
                        return "_".into();
                    }
                    return n.to_string();
                }
                if t.signed() {
                    u::unsigned_to_signed(*v).to_string()
                } else {
                    v.to_string()
                }
            }
            (Kind::Char, Ctor::Range(v, _)) => match char::from_u32(*v as u32) {
                Some(c) => format!("{:?}", c),
                None => "_".into(),
            },
            (Kind::Tuple(l), Ctor::Single) => {
                let parts = self.tys.list(l).to_vec();
                let shown: Vec<String> = fields
                    .iter()
                    .zip(parts)
                    .map(|(f, t)| self.render(f, t))
                    .collect();
                if shown.len() == 1 {
                    format!("({},)", shown[0])
                } else {
                    format!("({})", shown.join(", "))
                }
            }
            (Kind::Adt(id, _), c) => {
                let adt = &self.cx.sigs.adts[&id];
                let (name, tuple, field_names) = match c {
                    Ctor::Variant(i) if adt.variants[*i].unlisted => return "_".into(),
                    Ctor::Variant(i) => (adt.variants[*i].name.clone(), true, Vec::new()),
                    _ => (
                        adt.name.clone(),
                        adt.tuple,
                        adt.fields
                            .iter()
                            .map(|f| f.name.clone())
                            .collect::<Vec<_>>(),
                    ),
                };
                let types = match (self.shape(ty), c) {
                    (Shape::Variants(vs), Ctor::Variant(i)) => vs[*i].clone(),
                    (Shape::Single(ps), _) => ps,
                    _ => return "_".into(),
                };
                if fields.is_empty() {
                    return if tuple || matches!(c, Ctor::Variant(_)) {
                        name
                    } else {
                        format!("{name} {{ .. }}")
                    };
                }
                let shown: Vec<String> = fields
                    .iter()
                    .zip(types)
                    .map(|(f, t)| self.render(f, t))
                    .collect();
                if tuple {
                    format!("{name}({})", shown.join(", "))
                } else {
                    let named: Vec<String> = field_names
                        .iter()
                        .zip(&shown)
                        .filter(|(_, s)| *s != "_")
                        .map(|(n, s)| format!("{n}: {s}"))
                        .collect();
                    if named.is_empty() {
                        format!("{name} {{ .. }}")
                    } else {
                        format!("{name} {{ {}, .. }}", named.join(", "))
                    }
                }
            }
            (Kind::Array(elem, _) | Kind::Slice(elem), Ctor::Slice { var, .. }) => {
                let mut shown: Vec<String> = fields.iter().map(|f| self.render(f, elem)).collect();
                if *var {
                    shown.push("..".into());
                }
                format!("[{}]", shown.join(", "))
            }
            _ => "_".into(),
        }
    }

    /// The arms of a `match` on a value of type `sty`: every value is
    /// matched by an unguarded arm, and every arm and alternative matches
    /// a value the ones before it do not.
    pub(super) fn check_arms(&mut self, n: Node<'r>, sty: Ty, arms: &[Node<'r>]) {
        match self.kind(sty) {
            Kind::Proof => return self.check_proof_arms(n, arms),
            Kind::Unknown | Kind::Error | Kind::Var(_) | Kind::Param(_) => return,
            _ => {}
        }
        let mut rows: Vec<Pat> = Vec::new();
        for arm in arms {
            let Some(p) = arm.children().find(|c| is_pattern(c.kind())) else {
                continue;
            };
            let guarded = arm.child(K::If).is_some();
            let mut opaque = false;
            let pat = self.lower_pat(p, sty, &mut opaque);
            let lowered = Lowered { pat, opaque };
            if !lowered.opaque {
                self.reachable(p, &lowered.pat, &rows, sty);
            }
            if !guarded {
                rows.push(lowered.pat);
            }
        }
        let missing = self.missing(&rows, sty, 3);
        if missing.is_empty() {
            return;
        }
        let shown = self.show(sty);
        let list = and_list(&missing);
        let mut d = Diagnostic::new(
            codes::NOT_EXHAUSTIVE,
            format!(
                "{list} {} not matched by the `match` on `{shown}`",
                if missing.len() == 1 { "is" } else { "are" }
            ),
            n.children().next().map_or(n.span(), |m| m.span()),
            if missing.len() == 1 {
                "a value no arm matches".to_string()
            } else {
                "values no arm matches".to_string()
            },
        );
        if let Kind::Adt(id, _) = self.kind(sty)
            && let adt = &self.cx.sigs.adts[&id]
            && adt.variants.iter().any(|v| v.unlisted)
        {
            d = d.note(format!(
                "`{}` has other forms, which have no name: only `_` or a binding matches them",
                adt.name
            ));
        }
        if missing.iter().any(|m| m.contains('_'))
            && matches!(self.kind(sty), Kind::Int(IntTy::Usize | IntTy::Isize))
        {
            d = d.note("the size of `usize` and `isize` depends on the target, so only `_`, a binding or a range open at its end matches all of them");
        }
        if arms.iter().any(|a| a.child(K::If).is_some()) {
            d = d.note("an arm with a guard does not count, since its guard may be false");
        }
        d = d.help(format!(
            "add an arm for {list}, or `_ => ..` for every value not matched"
        ));
        self.report(d);
    }

    /// Up to `most` values no row matches, as the source writes them.
    fn missing(&mut self, rows: &[Pat], ty: Ty, most: usize) -> Vec<String> {
        let mut rows: Vec<Pat> = rows.to_vec();
        let mut out = Vec::new();
        while out.len() < most {
            let refs: Vec<Vec<&Pat>> = rows.iter().map(|p| vec![p]).collect();
            let w = {
                let mut shapes = Types { fcx: self };
                let mut useful = Usefulness {
                    shapes: &mut shapes,
                };
                useful.useful(&refs, &[&Pat::Wild], &[ty])
            };
            let Some(mut w) = w else { break };
            let w = w.remove(0);
            out.push(self.render(&w, ty));
            if w == Witness::Wild {
                break;
            }
            rows.push(w.to_pat());
        }
        out
    }

    /// Whether `pat`, or one of its alternatives, matches nothing `rows`
    /// do not: an error at it if so.
    fn reachable(&mut self, p: Node<'r>, pat: &Pat, rows: &[Pat], ty: Ty) {
        let useful = |s: &mut Self, rows: &[Pat], q: &Pat| {
            let refs: Vec<Vec<&Pat>> = rows.iter().map(|p| vec![p]).collect();
            let mut shapes = Types { fcx: s };
            let mut u = Usefulness {
                shapes: &mut shapes,
            };
            u.useful(&refs, &[q], &[ty]).is_some()
        };
        if !useful(self, rows, pat) {
            self.unreachable(p, "arm");
            return;
        }
        // each alternative of the top against the arms and alternatives
        // before it
        if let (K::OrPat, Pat::Or(alts)) = (p.kind(), pat) {
            let nodes: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
            let mut before = rows.to_vec();
            for (alt, node) in alts.iter().zip(nodes) {
                if !useful(self, &before, alt) {
                    self.unreachable(node, "alternative");
                }
                before.push(alt.clone());
            }
        }
    }

    pub(super) fn unreachable(&mut self, p: Node<'r>, what: &str) {
        self.report(
            Diagnostic::new(
                codes::UNREACHABLE,
                format!("no value reaches this {what}"),
                p.span(),
                "every value it matches is matched before it",
            )
            .note("the arms are tried in order, and an arm with a guard matches only when its guard is true")
            .help(format!("remove the {what}, or move it before the ones that match its values")),
        );
    }

    /// The values of `ty` the pattern `p` does not match, as the source
    /// writes them, up to three; `None` when its type has no shape here or
    /// the pattern has an error.
    fn unmatched(&mut self, p: Node<'r>, ty: Ty) -> Option<Vec<String>> {
        if matches!(
            self.kind(ty),
            Kind::Proof | Kind::Unknown | Kind::Error | Kind::Var(_) | Kind::Param(_)
        ) {
            return None;
        }
        let mut opaque = false;
        let pat = self.lower_pat(p, ty, &mut opaque);
        if opaque {
            return None;
        }
        Some(self.missing(&[pat], ty, 3))
    }

    /// Whether `p` matches every value of `ty`; a name alone or `_` does
    /// whatever its type.
    fn cannot_fail(&mut self, p: Node<'r>, ty: Ty) -> bool {
        match self.unmatched(p, ty) {
            Some(missing) => missing.is_empty(),
            None => match p.kind() {
                K::WildPat => true,
                K::IdentPat => p.child(K::Ident).is_some_and(|n| {
                    matches!(
                        self.cx.reader.def(self.file, n.index()),
                        None | Some(Def::Local(_))
                    )
                }),
                _ => false,
            },
        }
    }

    /// `let p = e;`, a `for` pattern, a parameter: `p` matches every value
    /// (`ops.pat.refutable`).
    pub(super) fn require_irrefutable(&mut self, p: Node<'r>, ty: Ty, what: &str) {
        if self.kind(ty) == Kind::Proof {
            return self.only_arm(p);
        }
        let Some(missing) = self.unmatched(p, ty) else {
            return;
        };
        if missing.is_empty() {
            return;
        }
        let list = and_list(&missing);
        self.report(
            Diagnostic::new(
                codes::NOT_EXHAUSTIVE,
                format!(
                    "{list} {} not matched by the pattern of this {what}",
                    if missing.len() == 1 { "is" } else { "are" }
                ),
                p.span(),
                "a pattern that can fail",
            )
            .note(format!("the pattern of a {what} must match every value, since nothing runs when it does not"))
            .help("use `let .. else { .. }`, `if let` or `match` to handle the other values"),
        );
    }

    /// `let p = e else { .. }`, `if let`, `while let`: `p` can fail, or the
    /// `else` or the loop's end is never reached (`ops.pat.refutable`).
    pub(super) fn require_refutable(&mut self, p: Node<'r>, ty: Ty, what: &str) {
        if self.unmatched(p, ty).is_some_and(|m| m.is_empty()) {
            self.report(
                Diagnostic::new(
                    codes::UNREACHABLE,
                    format!("no value reaches {what}"),
                    p.span(),
                    "this pattern matches every value",
                )
                .help("bind the value with `let p = e;`"),
            );
        }
    }

    /// `matches!(e, p)` and `matches!(e, p if g)` (`logic.matches`,
    /// `ops.matches`): a proposition in logical code, a `bool` at run time.
    /// A run-time place is matched where it is, its bindings shared
    /// borrows; `p` must be able to fail.
    pub(super) fn matches_form(&mut self, n: Node<'r>) -> Ty {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (e, p, g) = (parts.next(), parts.next(), parts.next());
        let logic = self.logic;
        let t = match e {
            Some(e) => self.check(e, None),
            None => self.unknown(),
        };
        if let Some(p) = p.filter(|p| is_pattern(p.kind())) {
            if logic {
                self.logical_pattern(p);
            }
            let mode = if !logic && e.is_some_and(|e| self.is_place(e)) {
                Mode::Shr
            } else {
                Mode::Val
            };
            self.pattern(p, t, mode);
            self.require_refutable(p, t, "the rest of `matches!`");
        }
        let result = if logic {
            self.mk(Kind::Prop)
        } else {
            self.bool()
        };
        if let Some(g) = g {
            let exp = super::Exp {
                ty: result,
                why: None,
            };
            self.check(g, Some(&exp));
        }
        result
    }

    /// Whether a run-time condition states a proposition a name can prove
    /// (`ops.match.named`): a comparison, `&&`, `||` or `!` of such, a
    /// `bool` place or literal, or `matches!`. A call states none.
    pub(super) fn states_prop(&self, n: Node<'r>) -> bool {
        match n.kind() {
            K::Lit | K::PathExpr | K::FieldExpr | K::MatchesExpr | K::ChainExpr => true,
            K::ParenExpr | K::NamedCond | K::PrefixExpr => n
                .children()
                .find(|c| !c.is_token())
                .is_some_and(|c| self.states_prop(c)),
            K::BinExpr => match self.operator(n).0.as_str() {
                "<" | "<=" | ">" | ">=" | "==" | "!=" | "===" | "!==" => true,
                "&&" | "||" => n
                    .children()
                    .filter(|c| !c.is_token())
                    .all(|c| self.states_prop(c)),
                _ => false,
            },
            _ => false,
        }
    }

    /// A pattern of logical code (`logic.matches`): logical values are not
    /// borrowed and have no slices.
    fn logical_pattern(&mut self, p: Node<'r>) {
        let what = match p.kind() {
            K::SlicePat => Some("a slice pattern"),
            K::RefPat => Some("a reference pattern"),
            K::WitnessPat => Some("a proof pattern"),
            K::IdentPat if p.child(K::Mut).is_some() => Some("a binding mode"),
            K::LitPat if p.children().any(|t| t.kind() == K::Str) => Some("a string literal"),
            _ => None,
        };
        if let Some(what) = what {
            self.report(
                Diagnostic::new(
                    codes::LOGICAL_PATTERN,
                    format!("{what} is not a pattern of logical code"),
                    p.span(),
                    "here",
                )
                .note("`matches!` in logical code matches a model, which is not borrowed, has no slices and holds no proofs"),
            );
            return;
        }
        for c in p
            .children()
            .filter(|c| is_pattern(c.kind()) || c.kind() == K::FieldPat)
        {
            if c.kind() == K::FieldPat {
                for f in c.children().filter(|f| is_pattern(f.kind())) {
                    self.logical_pattern(f);
                }
            } else {
                self.logical_pattern(c);
            }
        }
    }

    /// `h: p =>` (`ops.match.named`): `h` proves the scrutinee, a place,
    /// equals `p`, a pattern that can fail and has no alternatives or range.
    pub(super) fn named_arm(
        &mut self,
        h: Node<'r>,
        p: Option<Node<'r>>,
        guard: Option<Node<'r>>,
        ty: Ty,
        place: bool,
    ) {
        let proof = self.mk(Kind::Proof);
        self.bind(h, proof, false, Mode::Val);
        let Some(p) = p else {
            return;
        };
        let mut top = p;
        while top.kind() == K::ParenPat {
            match top.children().find(|c| is_pattern(c.kind())) {
                Some(inner) => top = inner,
                None => break,
            }
        }
        let why = if !place {
            Some((
                "an arm can be named only in a `match` on a place",
                "the `match` is on a value",
            ))
        } else if matches!(self.kind(ty), Kind::Array(..) | Kind::Slice(_)) {
            Some((
                "an arm of a `match` on an array or a slice cannot be named",
                "a slice's model is not a value of this shape",
            ))
        } else if self.cannot_fail(p, ty) {
            Some((
                "this arm's pattern cannot fail, so a name proves nothing",
                "matches every value",
            ))
        } else {
            None
        };
        let (why, at) = match (why, guard) {
            (None, Some(g)) if !self.states_prop(g) => (
                Some((
                    "this arm's guard states no proposition, so a name cannot prove it",
                    "a guard the name would leave out",
                )),
                g,
            ),
            (why, _) => (why, p),
        };
        if let Some((message, label)) = why {
            self.report(
                Diagnostic::new(codes::NAMED_BRANCH, message, h.span(), "named here")
                    .also(at.span(), label)
                    .note("`h: p =>` names a proof that the scrutinee has the shape `p`, which needs a place")
                    .help("remove the name"),
            );
        }
    }

    /// Whether values of `ty` must be used exactly once
    /// (`types.class.discard`): a type declared `!Discard`, or built of one.
    pub(super) fn linear_ty(&mut self, ty: Ty) -> bool {
        match self.kind(ty) {
            Kind::Tuple(l) => {
                let parts = self.tys.list(l).to_vec();
                parts.into_iter().any(|t| self.linear_ty(t))
            }
            Kind::Array(e, _) | Kind::Slice(e) => self.linear_ty(e),
            Kind::Adt(id, l) => {
                let Some(adt) = self.cx.sigs.adts.get(&id) else {
                    return false;
                };
                if adt.not_discard {
                    return true;
                }
                let open: Vec<bool> = adt.generics.iter().map(|g| g.maybe_linear).collect();
                let args = self.tys.list(l).to_vec();
                args.into_iter()
                    .zip(open)
                    .any(|(t, open)| open && self.linear_ty(t))
            }
            _ => false,
        }
    }

    /// Whether values of `ty` are copied rather than moved.
    fn copy_ty(&mut self, ty: Ty) -> bool {
        match self.kind(ty) {
            Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Never => true,
            Kind::Std(crate::ty::Std::Ptr, _) | Kind::FnPtr(..) => true,
            Kind::Tuple(l) => {
                let parts = self.tys.list(l).to_vec();
                parts.into_iter().all(|t| self.copy_ty(t))
            }
            Kind::Array(e, _) => self.copy_ty(e),
            Kind::Adt(id, _) => self.cx.sigs.adts.get(&id).is_some_and(|a| a.copy),
            Kind::Param(i) => self.f.generics.get(i as usize).is_some_and(|g| g.copy),
            Kind::Associated(..) => self.f.projected_copy.contains(&ty),
            _ => false,
        }
    }

    /// Whether a pattern binds a part that is not `Copy` by value, which
    /// moves it out of the scrutinee (`values.match.move`).
    pub(super) fn binds_owned(&mut self, p: Node<'r>) -> bool {
        let mut names = Vec::new();
        super::binders(p, &mut names);
        names.into_iter().any(|n| {
            let Some(local) = self.locals.get(&n).map(|l| (l.mode, l.ty)) else {
                return false;
            };
            local.0 == Mode::Val && !self.copy_ty(local.1)
        })
    }

    /// A pattern that consumes its scrutinee leaves no part of a linear
    /// type under `_` or `..`, which would drop it (`ops.pat.linear`). It
    /// consumes a value that is not a place, and a place when the pattern
    /// (or an arm of its `match`) moves a part out of it
    /// (`values.match.move`). One error, at the first such part.
    pub(super) fn require_kept(&mut self, p: Node<'r>, ty: Ty, consumed: bool) {
        // logical values are models, copied and dropped freely
        if !consumed || self.logic {
            return;
        }
        if let Some((what, at)) = self.dropped_part(p, ty) {
            self.report(
                Diagnostic::new(
                    codes::LINEAR_UNBOUND,
                    format!("{what} is linear, and the pattern would drop it"),
                    at,
                    "left unbound here",
                )
                .note("a value of a `!Discard` type must be used exactly once, and a part a pattern taken by value does not bind is dropped")
                .help("bind it and use it, or match by `&` to leave it in place"),
            );
        }
    }

    /// The first linear part a by-value pattern leaves under `_` or `..`:
    /// how to name it, and where.
    fn dropped_part(&mut self, p: Node<'r>, ty: Ty) -> Option<(String, Span)> {
        let subs: Vec<Node<'r>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        match p.kind() {
            K::WildPat => self
                .linear_ty(ty)
                .then(|| (format!("the `{}`", self.show(ty)), p.span())),
            K::ParenPat | K::WitnessPat => subs.first().and_then(|s| self.dropped_part(*s, ty)),
            K::OrPat => subs.iter().find_map(|s| self.dropped_part(*s, ty)),
            K::TuplePat => {
                let Kind::Tuple(l) = self.kind(ty) else {
                    return None;
                };
                let parts = self.tys.list(l).to_vec();
                self.positional_dropped(&subs, &parts, |i| format!("part {i}"))
            }
            K::TupleStructPat | K::PathPat => match self.shape(ty) {
                Shape::Variants(vs) => {
                    let (_, i) = self.variant_of(p, ty)?;
                    let parts = vs.get(i)?.clone();
                    self.positional_dropped(&subs, &parts, |i| format!("part {i} of the payload"))
                }
                Shape::Single(parts) => {
                    self.positional_dropped(&subs, &parts, |i| format!("`{i}`"))
                }
                _ => None,
            },
            K::StructPat => {
                let Kind::Adt(id, _) = self.pattern_kind(ty) else {
                    return None;
                };
                let Shape::Single(parts) = self.shape(ty) else {
                    return None;
                };
                let names: Vec<String> = self.cx.sigs.adts[&id]
                    .fields
                    .iter()
                    .map(|f| f.name.clone())
                    .collect();
                let mut named = vec![false; parts.len()];
                for f in p.children().filter(|c| c.kind() == K::FieldPat) {
                    let Some(name) = f.child(K::Ident) else {
                        continue;
                    };
                    let Some(i) = names.iter().position(|n| n == name.text(self.text)) else {
                        continue;
                    };
                    named[i] = true;
                    if let Some(sub) = f.children().find(|c| is_pattern(c.kind()))
                        && let Some(found) = self.dropped_part(sub, parts[i])
                    {
                        return Some(found);
                    }
                }
                let rest = p.children().find(|c| c.kind() == K::RestPat)?;
                (0..parts.len())
                    .find(|&i| !named[i] && self.linear_ty(parts[i]))
                    .map(|i| (format!("`{}`", names[i]), rest.span()))
            }
            K::SlicePat => {
                let (elem, len) = match self.kind(ty) {
                    Kind::Array(e, n) => (e, self.kind(n).number()),
                    _ => return None,
                };
                for s in &subs {
                    if s.kind() == K::RestPat {
                        let written = subs.len() as u64 - 1;
                        if len.is_some_and(|n| n > written) && self.linear_ty(elem) {
                            let shown = self.show(elem);
                            return Some((format!("each `{shown}` under `..`"), s.span()));
                        }
                    } else if s.kind() != K::BindPat
                        && let Some(found) = self.dropped_part(*s, elem)
                    {
                        return Some(found);
                    }
                }
                None
            }
            // a binding takes the value whole; `&p` borrows
            _ => None,
        }
    }

    /// The parts of a tuple, a tuple struct or a variant a pattern leaves
    /// under `_` or `..`.
    fn positional_dropped(
        &mut self,
        subs: &[Node<'r>],
        parts: &[Ty],
        name: impl Fn(usize) -> String,
    ) -> Option<(String, Span)> {
        let rest = subs.iter().position(|s| s.kind() == K::RestPat);
        let written = subs.len() - usize::from(rest.is_some());
        if written > parts.len() || (rest.is_none() && written != parts.len()) {
            return None;
        }
        for (i, s) in subs.iter().enumerate() {
            match rest {
                Some(r) if i == r => {
                    let covered = r..r + (parts.len() - written);
                    if let Some(k) = covered.clone().find(|&k| self.linear_ty(parts[k])) {
                        return Some((name(k), s.span()));
                    }
                }
                _ => {
                    let at = match rest {
                        Some(r) if i > r => parts.len() - (subs.len() - i),
                        _ => i,
                    };
                    if let Some(found) = self.dropped_part(*s, parts[at]) {
                        return Some(found);
                    }
                }
            }
        }
        None
    }
}

/// The value of a constant, when its initializer is a literal or names
/// another such constant.
pub(crate) fn const_value(reader: &Reader<'_>, id: ItemId) -> Option<ConstValue> {
    if reader.resolved().world.item(id).kind != ItemKind::Const {
        return None;
    }
    literal_initializer(reader, id)
}

/// The first item can also be an immutable static. Subsequent hops
/// must be constants. A static read always refers to storage.
pub(crate) fn literal_initializer(reader: &Reader<'_>, mut id: ItemId) -> Option<ConstValue> {
    for depth in 0..64 {
        let world = &reader.resolved().world;
        let item = world.item(id);
        if item.kind != ItemKind::Const
            && !(depth == 0
                && item.kind == ItemKind::Static
                && reader.node(item.file, item.node).child(K::Mut).is_none())
        {
            return None;
        }
        match initializer(reader, item.file, reader.tree(item.file).node(item.node))? {
            Initializer::Value(v) => return Some(v),
            Initializer::Names(next) => id = next,
        }
    }
    None
}

/// What a constant's declaration is initialized with: a literal's value,
/// or another constant it names.
pub(crate) enum Initializer {
    Value(ConstValue),
    Names(ItemId),
}

/// The initializer of the constant declared at `decl` in `file`, when it
/// is a literal or names a constant.
pub(crate) fn initializer(
    reader: &Reader<'_>,
    file: proverb_resolve::FileId,
    decl: proverb_syntax::Node<'_>,
) -> Option<Initializer> {
    let text = reader.text(file);
    let init = decl
        .children()
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| !c.is_token())?;
    let (negative, lit) = match init.kind() {
        K::PrefixExpr if init.child(K::Minus).is_some() => {
            (true, init.children().find(|c| c.kind() == K::Lit)?)
        }
        K::Lit => (false, init),
        K::PathExpr => {
            let seg = init.children().filter(|c| c.kind() == K::PathSeg).last()?;
            let tok = seg.children().find(|c| c.kind() == K::Ident)?;
            return match reader.def(file, tok.index())? {
                Def::Item(next) => Some(Initializer::Names(next)),
                _ => None,
            };
        }
        _ => return None,
    };
    let tok = lit.children().next()?;
    let value = match tok.kind() {
        K::Int => {
            let (v, _) = crate::check::int_value(tok.text(text))?;
            let v = i128::try_from(v).ok()?;
            ConstValue::Int(if negative { -v } else { v })
        }
        K::Char if !negative => proverb_syntax::lex::char_value(tok.text(text)).map(|c| {
            if tok.text(text).starts_with('b') {
                ConstValue::Int(c as i128)
            } else {
                ConstValue::Char(c)
            }
        })?,
        K::True if !negative => ConstValue::Bool(true),
        K::False if !negative => ConstValue::Bool(false),
        _ => return None,
    };
    Some(Initializer::Value(value))
}

/// The value of an implementation's associated constant, `usize::MAX`
/// ([`crate::items::path_const`]), when it is a literal or names such a
/// constant.
pub(crate) fn associated_value(
    reader: &Reader<'_>,
    sigs: &crate::items::Sigs,
    imp: crate::items::ImplId,
    k: usize,
) -> Option<ConstValue> {
    let i = &sigs.impls[imp.0 as usize];
    match initializer(reader, i.file, reader.tree(i.file).node(i.consts[k].1))? {
        Initializer::Value(v) => Some(v),
        Initializer::Names(next) => literal_initializer(reader, next),
    }
}
