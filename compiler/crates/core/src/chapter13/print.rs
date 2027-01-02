//! A program of the chapter 13 core as text, in the notation of
//! `core.syntax`, for reading: a debug form, not an input.
//!
//! The model's printer (`CoreSpec.Print`) writes the same text for the same
//! program. `export chapter13` writes its text beside each fixture as
//! `<name>.core`, and the corpus test compares it with this printer's. The
//! notation chapter 13 does not give is chosen in `CoreSpec.Print`, and this
//! file follows it line for line, including the hashing of long closed
//! terms (`@h`, listed after the text).

use super::conditions::{BoundOp, Condition, NumBound};
use super::terms::{unfold, unfold_shape};
use super::*;
use crate::proof_kernel::Term;
use proverb_store::terms::Store;
use proverb_target::layout::Compare;
use std::sync::Arc;
type TTm = super::TmTree;
type TShape = super::ShapeTree;

fn commas(xs: impl IntoIterator<Item = String>) -> String {
    xs.into_iter().collect::<Vec<_>>().join(", ")
}

/// `<T..; t..>`, nothing when both are empty.
fn generics(tys: Vec<String>, tms: Vec<String>) -> String {
    match (tys.is_empty(), tms.is_empty()) {
        (true, true) => String::new(),
        (_, true) => format!("<{}>", commas(tys)),
        _ => format!("<{}; {}>", commas(tys), commas(tms)),
    }
}

/// `(a..; b..)`, without the semicolon when `b` is empty.
fn groups(a: Vec<String>, b: Vec<String>) -> String {
    if b.is_empty() {
        format!("({})", commas(a))
    } else {
        format!("({}; {})", commas(a), commas(b))
    }
}

/// A string literal: `\\`, `\"`, `\n`, `\r`, `\t`, other control
/// characters as `\u{hex}`, the rest as written.
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f || c == '⟦' || c == '⟧' => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn levels(name: &str, ls: &[crate::proof_kernel::Level]) -> String {
    if ls.is_empty() {
        name.to_string()
    } else {
        format!("{name}.{{{}}}", commas(ls.iter().map(ToString::to_string)))
    }
}

/// A term with no free variable longer than this is printed by hash.
const HASH_FROM: usize = 60;

/// The term, marked `⟦..⟧` for hashing when it is closed and long.
fn t_term(t: &TTm) -> String {
    let s = t_raw(t);
    if t_closed(t) && s.chars().count() > HASH_FROM {
        format!("⟦{s}⟧")
    } else {
        s
    }
}

/// No variable of `L` occurs in the term (`KTm.anyVar`).
fn t_closed(t: &TTm) -> bool {
    match t {
        TTm::Var { .. } => false,
        TTm::App { f, a } => t_closed(f) && t_closed(a),
        TTm::Lam { domain, body } | TTm::Pi { domain, body } => t_closed(domain) && t_closed(body),
        TTm::LetE { ty, value, body } => t_closed(ty) && t_closed(value) && t_closed(body),
        TTm::Field { t, .. } | TTm::IsBool { t, .. } => t_closed(t),
        TTm::SetField { t, v, .. } => t_closed(t) && t_closed(v),
        TTm::Record { s, values } | TTm::Variant { s, values, .. } => {
            shape_closed(s) && values.iter().all(t_closed)
        }
        TTm::ShapeTy { s } => shape_closed(s),
        TTm::Cases { s, t, r, arms, .. } => {
            shape_closed(s) && t_closed(t) && t_closed(r) && arms.iter().all(t_closed)
        }
        TTm::Model { t, r } => t_closed(t) && t_closed(r),
        _ => true,
    }
}

fn shape_closed(s: &TShape) -> bool {
    match s {
        TShape::Scalar { r#type } | TShape::Proof { prop: r#type } => t_closed(r#type),
        TShape::Record { fields, .. } => fields.iter().all(|(_, s)| shape_closed(s)),
        TShape::Named { args, .. } => args.iter().all(t_closed),
    }
}

fn t_raw(t: &TTm) -> String {
    match t {
        TTm::Var { x } => x.clone(),
        TTm::Bound { i } => format!("#{i}"),
        TTm::Sort { u } => format!("Sort {u}"),
        TTm::Const { name, levels: ls } => levels(name, ls),
        TTm::App { .. } => {
            let mut args = Vec::new();
            let mut head = t;
            while let TTm::App { f, a } = head {
                args.push(t_atom(a));
                head = f;
            }
            args.push(t_atom(head));
            args.reverse();
            args.join(" ")
        }
        TTm::Lam { domain, body } => format!("fun _: {} => {}", t_term(domain), t_term(body)),
        TTm::Pi { domain, body } => format!("(_: {}) -> {}", t_term(domain), t_term(body)),
        TTm::LetE { ty, value, body } => {
            format!(
                "let _: {} := {}; {}",
                t_term(ty),
                t_term(value),
                t_term(body)
            )
        }
        TTm::Nat { n } => n.clone(),
        TTm::Field { t, f } => format!("{}.{f}", t_atom(t)),
        TTm::SetField { t, f, v } => format!("{}{{{f} := {}}}", t_atom(t), t_term(v)),
        TTm::Record { s, values } => {
            format!("{}{{{}}}", t_shape(s), commas(values.iter().map(t_term)))
        }
        TTm::Variant { s, v, values } => {
            format!("{}::{v}({})", t_shape(s), commas(values.iter().map(t_term)))
        }
        TTm::IsBool { t, value } => format!("@({} === {value})", t_term(t)),
        TTm::ShapeTy { s } => format!("Snap({})", t_shape(s)),
        TTm::Cases { t, r, u, arms, .. } => format!(
            "cases {} : {}{} {{{}}}",
            t_atom(t),
            t_atom(r),
            if *u == 1.into() {
                String::new()
            } else {
                format!(" in Sort {u}")
            },
            commas(arms.iter().map(t_term))
        ),
        TTm::Model { t, r } => format!("model {} : {}", t_atom(t), t_atom(r)),
        TTm::Unrepresented { what } => format!("unrepresented({what})"),
        TTm::Hole { id } => format!("?{id}"),
        TTm::Now { id, x } => format!("now{id}({x})"),
    }
}

/// A term in an argument position.
fn t_atom(t: &TTm) -> String {
    let s = t_term(t);
    if s.starts_with('⟦') {
        return s;
    }
    match t {
        TTm::Sort { .. }
        | TTm::App { .. }
        | TTm::Lam { .. }
        | TTm::Pi { .. }
        | TTm::LetE { .. } => {
            format!("({s})")
        }
        _ => s,
    }
}

/// A snapshot type: the term of a scalar's type, or a declaration's name.
fn t_shape(s: &TShape) -> String {
    match s {
        TShape::Scalar { r#type } | TShape::Proof { prop: r#type } => t_atom(r#type),
        TShape::Record { name, .. } => name.clone(),
        TShape::Named { name, args } => {
            format!(
                "{name}{}",
                generics(args.iter().map(t_term).collect(), vec![])
            )
        }
    }
}

/// The term in the store, printed.
pub fn term(st: &Store, t: &Tm) -> String {
    t_term(&unfold(st, *t))
}

fn shape(st: &Store, s: &Shape) -> String {
    t_shape(&unfold_shape(st, *s))
}

pub fn logical_ty(st: &Store, a: &LogicalTy) -> String {
    match a {
        LogicalTy::Ty { r#type } => term(st, r#type),
        LogicalTy::Snap { s } => format!("Snap({})", shape(st, s)),
        LogicalTy::None => "none".into(),
        LogicalTy::Defined { r#type, value } => {
            format!("{} := {}", logical_ty(st, r#type), term(st, value))
        }
    }
}

/// A kernel term, as a term of the logic (`Kernel.embed`).
fn embed(t: &Term) -> TTm {
    let b = |t: &Term| Arc::new(embed(t));
    match t {
        Term::Sort { level } => TTm::Sort { u: level.clone() },
        Term::Bound { index } => TTm::Bound { i: *index },
        Term::Constant { name, levels } => TTm::Const {
            name: name.clone(),
            levels: levels.clone(),
        },
        Term::App { r#fn, arg } => TTm::App {
            f: b(r#fn),
            a: b(arg),
        },
        Term::Lam { domain, body } => TTm::Lam {
            domain: b(domain),
            body: b(body),
        },
        Term::Pi { domain, body } => TTm::Pi {
            domain: b(domain),
            body: b(body),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => TTm::LetE {
            ty: b(r#type),
            value: b(value),
            body: b(body),
        },
        // The model reads the numeral as a number.
        Term::Nat { value } => {
            let digits = value.trim_start_matches('0');
            TTm::Nat {
                n: if digits.is_empty() {
                    "0".into()
                } else {
                    digits.into()
                },
            }
        }
    }
}

fn mode(m: Mode) -> &'static str {
    match m {
        Mode::Val => "",
        Mode::Shr => "&",
        Mode::Mut => "&mut ",
    }
}

fn sign(signed: bool) -> &'static str {
    if signed { "i" } else { "u" }
}

/// The width part of an integer type's name: `size` for `usize`/`isize`.
fn int_width(width: u32, size: bool) -> String {
    if size {
        "size".into()
    } else {
        width.to_string()
    }
}

fn const_arg(n: &Len) -> String {
    match n {
        Len::Lit { n } => n.to_string(),
        Len::Param { name } => name.to_string(),
    }
}

pub fn ty(st: &Store, t: &Ty) -> String {
    match t {
        Ty::Int {
            width,
            signed,
            size,
        } => format!("{}{}", sign(*signed), int_width(*width, *size)),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Float { width } => format!("f{width}"),
        Ty::Ptr { target } => format!("Ptr<{}>", ty(st, target)),
        Ty::Static { target } => format!("static {}", ty(st, target)),
        Ty::Array { elem, len } => format!("[{}; {}]", ty(st, elem), const_arg(len)),
        Ty::Const { arg } => const_arg(arg),
        Ty::Slice { elem } => format!("[{}]", ty(st, elem)),
        Ty::Str => "str".into(),
        Ty::Tuple { elems, .. } if elems.len() == 1 => format!("({},)", ty(st, &elems[0])),
        Ty::Tuple { elems, .. } => format!("({})", commas(elems.iter().map(|x| ty(st, x)))),
        Ty::Named {
            name,
            args,
            indices,
            ..
        } => {
            format!(
                "{name}{}",
                generics(
                    args.iter().map(|x| ty(st, x)).collect(),
                    indices.iter().map(|x| term(st, x)).collect()
                )
            )
        }
        Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => format!(
            "{}fn({}) -> {}",
            if matches!(t, Ty::ExternFn { .. }) {
                "extern "
            } else {
                ""
            },
            commas(
                modes
                    .iter()
                    .zip(params)
                    .map(|(m, p)| format!("{}{}", mode(*m), ty(st, p)))
            ),
            ty(st, ret)
        ),
        // binders are printed by their position names (`core.any.type`)
        Ty::Any {
            binders,
            logicals,
            body,
        } => {
            let tys = binders.iter().enumerate().map(|(i, (bounds, marks))| {
                let bs: Vec<String> = [
                    (marks.maybe_linear, "?Discard"),
                    (marks.maybe_local, "?Send"),
                ]
                .into_iter()
                .filter(|m| m.0)
                .map(|m| m.1.to_string())
                .chain(bounds.iter().map(|b| bound(st, &b.clone().bound())))
                .collect();
                let name = super::any_binder(0, i);
                if bs.is_empty() {
                    name
                } else {
                    format!("{name}: {}", bs.join(" + "))
                }
            });
            let ls = logicals
                .iter()
                .enumerate()
                .map(|(j, a)| format!("{}: {}", super::any_logical(0, j), logical_ty(st, a)));
            let binders = if logicals.is_empty() {
                commas(tys)
            } else {
                format!("{}; {}", commas(tys), commas(ls))
            };
            format!("Any<|{binders}| {}>", ty(st, body))
        }
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
            ..
        } => format!(
            "{}::{name}{}",
            r#trait,
            generics(
                args.iter().map(|x| ty(st, x)).collect(),
                indices.iter().map(|x| term(st, x)).collect()
            )
        ),
        Ty::Never => "!".into(),
        Ty::Param { name } => name.to_string(),
        Ty::Logical { ty: a, .. } => logical_ty(st, a),
    }
}

pub fn datum(d: &Datum) -> String {
    let all = |xs: &[Datum]| xs.iter().map(datum).collect::<Vec<_>>().join(", ");
    match d {
        Datum::Const { c } => constant(c),
        Datum::Fields { xs } => format!("({})", all(xs)),
        Datum::Variant { v, xs } => format!("{v}({})", all(xs)),
        Datum::Array { xs } => format!("[{}]", all(xs)),
        Datum::Repeated { x } => format!("[{}; _]", datum(x)),
        Datum::Within { m, x } => format!("{m}{{{}}}", datum(x)),
        Datum::Address { x } => format!("&static {x}"),
    }
}

pub fn constant(c: &Const) -> String {
    match c {
        Const::Int {
            value,
            width,
            signed,
            size,
        } => format!("{value}{}{}", sign(*signed), int_width(*width, *size)),
        Const::Bool { value } => value.to_string(),
        Const::Char { scalar } => format!("char({scalar})"),
        Const::Unit => "()".into(),
        Const::Str { value } => quote(value),
    }
}

pub fn place(st: &Store, p: &Place) -> String {
    match p {
        Place::Loc { x } => x.clone(),
        Place::Stat { x } => format!("static {x}"),
        Place::Field { p, f } => format!("{}.{f}", place(st, p)),
        Place::ElemAt { p, index, proof } => {
            format!("{}[{}; {}]", place(st, p), term(st, index), term(st, proof))
        }
        Place::Elem { p, index, proof } => {
            format!(
                "{}[{}; {}]",
                place(st, p),
                operand(st, index),
                term(st, proof)
            )
        }
        Place::Fixed { p, width, proof } => format!(
            "{}[; {}; {}]",
            place(st, p),
            const_arg(width),
            term(st, proof)
        ),
        Place::Range { p, lo, hi, proof } => {
            format!(
                "{}[{}..{}; {}]",
                place(st, p),
                operand(st, lo),
                operand(st, hi),
                term(st, proof)
            )
        }
        Place::Payload { p, variant } => format!("{}@{variant}", place(st, p)),
        Place::AnyPayload { p } => format!("{}@any", place(st, p)),
    }
}

pub fn operand(st: &Store, o: &Operand) -> String {
    match o {
        Operand::Copy { p } => format!("copy {}", place(st, p)),
        Operand::Move { p } => format!("move {}", place(st, p)),
        Operand::Const { c } => constant(c),
        Operand::OffsetOf { record, field } => format!("offset_of!({}, {field})", ty(st, record)),
        Operand::Param { n } => n.clone(),
        Operand::StaticAddr { p } => format!("&static {}", place(st, p)),
        Operand::FnAddr {
            g, types, indices, ..
        } => format!(
            "fn {g}{}",
            generics(
                types.iter().map(|x| ty(st, x)).collect(),
                indices.iter().map(|x| term(st, x)).collect()
            )
        ),
    }
}

fn places(st: &Store, ps: &[Place]) -> String {
    format!("({})", commas(ps.iter().map(|x| place(st, x))))
}

fn grouped(st: &Store, g: &super::Grouped<'_, &Place>) -> String {
    let (parts, proofs) = match g {
        super::Grouped::Leaf(p) => return place(st, p),
        super::Grouped::Node { parts, proofs } => (parts, proofs),
    };
    let parts = commas(parts.iter().map(|g| grouped(st, g)));
    if proofs.is_empty() {
        return format!("({parts})");
    }
    let proofs = commas(proofs.iter().map(|t| term(st, t)));
    format!("({parts}; {proofs})")
}

fn addr_sum(st: &Store, a: &AddrSum) -> String {
    let index = a.index.as_ref();
    let index = index.map_or_else(String::new, |(i, k)| format!(" + {} * {k}", operand(st, i)));
    let disp = match a.disp {
        0 => String::new(),
        n if n < 0 => format!(" - {}", n.unsigned_abs()),
        n => format!(" + {n}"),
    };
    format!("{}{index}{disp}", operand(st, &a.base))
}

fn arg(st: &Store, a: &Arg) -> String {
    match a {
        Arg::Val { o } => operand(st, o),
        Arg::Shr { p } => format!("&{}", place(st, p)),
        Arg::Mut { p } => format!("&mut {}", place(st, p)),
        Arg::Group { ps, shape, proofs } => format!(
            "&{}",
            super::group_places(shape, proofs, ps.iter())
                .map_or_else(|| "?".into(), |g| grouped(st, &g))
        ),
        Arg::Shrs { ps } => format!("&{}", places(st, ps)),
        Arg::Muts { ps, shape } if shape.is_empty() => format!("&mut {}", places(st, ps)),
        Arg::Muts { ps, shape } => {
            let parts = ps.iter().map(|p| place(st, p));
            let joined = super::group_fold(shape, parts, |j, parts| {
                let name = if j == super::Join::Merged {
                    "merged"
                } else {
                    ""
                };
                Some(format!("{name}({})", commas(parts.into_iter())))
            });
            format!("&mut {}", joined.unwrap_or_else(|| "?".into()))
        }
        Arg::Mem { m, p } => format!("mem {}{}", mode(*m), place(st, p)),
        Arg::MemAt { m, p, at } => {
            let (at, proof) = (addr_sum(st, &at.sum), term(st, &at.proof));
            format!("mem {}{} at {at} # {proof}", mode(*m), place(st, p))
        }
        Arg::Part { ty: t, p, proof } => {
            let proof = proof.map_or_else(String::new, |h| format!(" # {}", term(st, &h)));
            format!("part {} {}{proof}", ty(st, t), place(st, p))
        }
        Arg::Addr { sum } => format!("addr {}", addr_sum(st, sum)),
    }
}

fn larg(st: &Store, a: &LArg) -> String {
    match a {
        LArg::Term { t } => term(st, t),
    }
}

fn target(st: &Store, f: &Target) -> String {
    let head = match &f.callee {
        Callee::Fn { g } => g.to_string(),
        Callee::Member {
            r#trait,
            args,
            m,
            indices,
        } => {
            format!(
                "{}{}::{m}",
                r#trait,
                generics(
                    args.iter().map(|x| ty(st, x)).collect(),
                    indices.iter().map(|x| term(st, x)).collect()
                )
            )
        }
    };
    head + &generics(
        f.types.iter().map(|x| ty(st, x)).collect(),
        f.indices.iter().map(|x| term(st, x)).collect(),
    )
}

/// ` -> (x..)`, nothing when there is none.
fn binds(xs: &[String]) -> String {
    if xs.is_empty() {
        String::new()
    } else {
        format!(" -> ({})", xs.join(", "))
    }
}

/// ` apart (t..)`, nothing when there is none.
fn apart(st: &Store, ts: &[Tm]) -> String {
    if ts.is_empty() {
        String::new()
    } else {
        format!(" apart ({})", commas(ts.iter().map(|x| term(st, x))))
    }
}

fn call(st: &Store, f: &Target, args: &[Arg], largs: &[LArg], bs: &[String], ap: &[Tm]) -> String {
    format!(
        "{}{}{}{}",
        target(st, f),
        groups(
            args.iter().map(|x| arg(st, x)).collect(),
            largs.iter().map(|x| larg(st, x)).collect()
        ),
        binds(bs),
        apart(st, ap)
    )
}

pub fn rval(st: &Store, r: &RVal) -> String {
    match r {
        RVal::Term { value } => format!("term {}", term(st, value)),
        RVal::Use { o } => operand(st, o),
        RVal::Call {
            f,
            args,
            largs,
            binds: bs,
            apart: ap,
        } => call(st, f, args, largs, bs, ap),
        RVal::CallPtr { o, args } => {
            format!(
                "call {}({})",
                operand(st, o),
                commas(args.iter().map(|x| arg(st, x)))
            )
        }
        RVal::Struct {
            ty: t,
            fields,
            logical,
        } => {
            let rt = commas(
                fields
                    .iter()
                    .map(|(f, o)| format!("{f} = {}", operand(st, o))),
            );
            let lt = commas(
                logical
                    .iter()
                    .map(|(f, t)| format!("{f} = {}", term(st, t))),
            );
            if logical.is_empty() {
                format!("{} {{ {rt} }}", ty(st, t))
            } else {
                format!("{} {{ {rt}; {lt} }}", ty(st, t))
            }
        }
        RVal::Variant {
            ty: t,
            v,
            fields,
            logical,
        } => format!(
            "{}::{v}{}",
            ty(st, t),
            groups(
                fields.iter().map(|x| operand(st, x)).collect(),
                logical.iter().map(|x| term(st, x)).collect()
            )
        ),
        RVal::Tuple { elems, .. } if elems.len() == 1 => format!("({},)", operand(st, &elems[0])),
        RVal::Tuple { elems, .. } => format!("({})", commas(elems.iter().map(|x| operand(st, x)))),
        RVal::Array { elem, elems } => {
            format!(
                "array<{}>[{}]",
                ty(st, elem),
                commas(elems.iter().map(|x| operand(st, x)))
            )
        }
        RVal::Repeated { o, n } => format!("[{}; {}]", operand(st, o), const_arg(n)),
        RVal::Transport { o, ty: t, proofs } => format!(
            "{} by ({}) as {}",
            operand(st, o),
            commas(proofs.iter().map(|x| term(st, x))),
            ty(st, t)
        ),
        RVal::Addr { q } => format!("addr {q}"),
        RVal::AddrOf { p } => format!("addr copy {}", place(st, p)),
        RVal::Ptr { ty: t, p, q, h } => format!(
            "ptr {} {} as {} # {}",
            ty(st, t),
            place(st, p),
            term(st, q),
            term(st, h)
        ),
        RVal::Len { p } => format!("len(&{})", place(st, p)),
        RVal::Replace { p, o } => format!("replace(&mut {}, {})", place(st, p), operand(st, o)),
        RVal::AnyMk {
            ty: t,
            witnesses,
            logical,
            o,
            ..
        } => format!(
            "{}({})",
            any_built(st, t, witnesses, logical),
            operand(st, o)
        ),
    }
}

/// `Any<..>[C..; t..]`, a trait value type with the witnesses it is built
/// with.
fn any_built(st: &Store, t: &Ty, witnesses: &[Ty], logical: &[Tm]) -> String {
    format!(
        "{}[{}; {}]",
        ty(st, t),
        commas(witnesses.iter().map(|x| ty(st, x))),
        commas(logical.iter().map(|x| term(st, x)))
    )
}

/// `[x -> v, ..]`, with `x -> v := t` for a defined variable, nothing
/// when nothing is listed.
fn listed(st: &Store, xs: &[super::Listed]) -> String {
    if xs.is_empty() {
        String::new()
    } else {
        format!(
            "[{}]",
            commas(xs.iter().map(|l| match &l.value {
                None => format!("{} -> {}", l.shown(), l.var),
                Some(t) => format!("{} -> {} := {}", l.shown(), l.var, term(st, t)),
            }))
        )
    }
}

fn params(st: &Store, ps: &[(String, LogicalTy)]) -> String {
    format!(
        "({})",
        commas(
            ps.iter()
                .map(|(y, a)| format!("{y}: {}", logical_ty(st, a)))
        )
    )
}

fn indent(out: &mut String, d: usize) {
    for _ in 0..d {
        out.push_str("    ");
    }
}

fn line(out: &mut String, d: usize, text: &str) {
    indent(out, d);
    out.push_str(text);
    out.push('\n');
}

/// The statement as lines at depth `d`, each ending in a newline. The rest
/// of a block is written by the loop, so a long body does not recurse.
pub fn stmt(st: &Store, out: &mut String, d: usize, mut s: &Stmt) {
    loop {
        let (text, rest): (String, &Stmt) = match s {
            Stmt::Var { x, ty: t, rest } => (format!("var {x}: {};", ty(st, t)), rest),
            Stmt::Assign { p, r, rest } => (format!("{} := {};", place(st, p), rval(st, r)), rest),
            Stmt::LetE {
                x,
                ty: a,
                value,
                rest,
            } => (
                format!("let {x}: {} := {};", logical_ty(st, a), term(st, value)),
                rest,
            ),
            Stmt::Unpack { p, rest } => (format!("unpack {};", place(st, p)), rest),
            Stmt::Destruct { p, rest } => (format!("destruct {};", place(st, p)), rest),
            Stmt::Pack { p, proofs, rest } if proofs.is_empty() => {
                (format!("pack {};", place(st, p)), rest)
            }
            Stmt::Pack { p, proofs, rest } => (
                format!(
                    "pack {} using ({});",
                    place(st, p),
                    commas(proofs.iter().map(|x| term(st, x)))
                ),
                rest,
            ),
            Stmt::Case { o, h, arms } => {
                line(out, d, &format!("case {} as {h} of {{", operand(st, o)));
                for (v, (xs, body)) in arms {
                    let head = match xs {
                        None => v.clone(),
                        Some(xs) => format!("{v}({})", xs.join(", ")),
                    };
                    arm(st, out, d, &head, body);
                }
                line(out, d, "}");
                return;
            }
            Stmt::CasePlace {
                exclusive,
                p,
                h,
                arms,
            } => {
                let m = if *exclusive { "&mut " } else { "&" };
                line(out, d, &format!("case {m}{} as {h} of {{", place(st, p)));
                for (v, body) in arms {
                    arm(st, out, d, v, body);
                }
                line(out, d, "}");
                return;
            }
            Stmt::Asm {
                arch,
                inputs,
                new,
                rest,
            } => (
                format!(
                    "asm {arch} [{}] new [{}];",
                    inputs.join(", "),
                    new.join(", ")
                ),
                rest,
            ),
            Stmt::EndAsm { gone, rest } => (format!("end asm [{}];", gone.join(", ")), rest),
            Stmt::Address { q, h, p, rest } => {
                (format!("let {q}, {h} = address {};", place(st, p)), rest)
            }
            Stmt::Select {
                p,
                v,
                proof,
                h,
                rest,
            } => (
                format!(
                    "select {} as {v} using {} as {h};",
                    place(st, p),
                    term(st, proof)
                ),
                rest,
            ),
            Stmt::SelectVal {
                o,
                v,
                proof,
                h,
                binds,
                rest,
            } => (
                format!(
                    "select {} as {v}({}) using {} as {h};",
                    operand(st, o),
                    binds.join(", "),
                    term(st, proof)
                ),
                rest,
            ),
            Stmt::Join {
                j,
                listed: ls,
                params: ps,
                body,
                rest,
            } => {
                line(
                    out,
                    d,
                    &format!("join {j}{}{} = {{", listed(st, ls), params(st, ps)),
                );
                stmt(st, out, d + 1, body);
                line(out, d, "} in");
                s = rest;
                continue;
            }
            Stmt::Labels { points, rest } => {
                line(out, d, "labels {");
                for (l, body) in points {
                    let gone = match &l.gone[..] {
                        [] => String::new(),
                        gone => format!(" gone [{}]", gone.join(", ")),
                    };
                    let (ls, ps) = (listed(st, &l.listed), params(st, &l.params));
                    let head = format!("{}: {}{ls}{gone}{ps} = {{", l.order, l.name);
                    line(out, d + 1, &head);
                    stmt(st, out, d + 2, body);
                    line(out, d + 1, "}");
                }
                line(out, d, "} in");
                s = rest;
                continue;
            }
            Stmt::Branch { r, h, taken, rest } => {
                line(out, d, &format!("branch {} as {h} {{", rval(st, r)));
                stmt(st, out, d + 1, taken);
                line(out, d, "};");
                s = rest;
                continue;
            }
            Stmt::Goto { r, taken } => {
                line(out, d, &format!("goto {} {{", rval(st, r)));
                stmt(st, out, d + 1, taken);
                line(out, d, "}");
                return;
            }
            Stmt::Jump { j, args } => {
                line(
                    out,
                    d,
                    &format!("jump {j}({})", commas(args.iter().map(|x| larg(st, x)))),
                );
                return;
            }
            Stmt::Loop {
                l,
                listed: ls,
                params: ps,
                inits,
                exit_listed,
                exit_params,
                body,
                rest,
            } => {
                let ps =
                    commas(ps.iter().zip(inits).map(|((y, a), i)| {
                        format!("{y}: {} := {}", logical_ty(st, a), larg(st, i))
                    }));
                line(
                    out,
                    d,
                    &format!(
                        "loop {l}{}({ps}) exit {}{} {{",
                        listed(st, ls),
                        listed(st, exit_listed),
                        params(st, exit_params)
                    ),
                );
                stmt(st, out, d + 1, body);
                line(out, d, "};");
                s = rest;
                continue;
            }
            Stmt::Continue { l, args } => {
                line(
                    out,
                    d,
                    &format!("continue {l}({})", commas(args.iter().map(|x| larg(st, x)))),
                );
                return;
            }
            Stmt::Break { l, args } => {
                line(
                    out,
                    d,
                    &format!("break {l}({})", commas(args.iter().map(|x| larg(st, x)))),
                );
                return;
            }
            Stmt::Ret { o, gives } => {
                line(
                    out,
                    d,
                    &format!(
                        "return {}",
                        groups(
                            vec![operand(st, o)],
                            gives.iter().map(|x| larg(st, x)).collect()
                        )
                    ),
                );
                return;
            }
            Stmt::RetPlaces { ps, gives } => {
                let text = groups(
                    ps.iter().map(|x| place(st, x)).collect(),
                    gives.iter().map(|x| larg(st, x)).collect(),
                );
                line(out, d, &format!("return places {text}"));
                return;
            }
            Stmt::Absurd { t } => {
                line(out, d, &format!("absurd {}", term(st, t)));
                return;
            }
            Stmt::EndE { x, rest } => (format!("end {x};"), rest),
            Stmt::Clear { p, rest } => (format!("clear {};", place(st, p)), rest),
            Stmt::Bind { x, p, rest } => (format!("bind {x} := {};", place(st, p)), rest),
            Stmt::Hold {
                x,
                exclusive,
                p,
                apart: ap,
                rest,
            } => {
                let m = if *exclusive { "&mut " } else { "&" };
                (
                    format!("hold {x} = {m}{}{};", place(st, p), apart(st, ap)),
                    rest,
                )
            }
            Stmt::HoldCall {
                x,
                f,
                args,
                largs,
                binds: bs,
                apart: ap,
                rest,
            } => (
                format!("hold {x} = {};", call(st, f, args, largs, bs, ap)),
                rest,
            ),
            Stmt::Release { x, binds: bs, rest } => (format!("release {x}{};", binds(bs)), rest),
            Stmt::Enter {
                v,
                f,
                x,
                args,
                binds: bs,
                rest,
            } => (
                format!(
                    "enter {v} := {}({}) -> ({});",
                    target(st, f),
                    std::iter::once(format!("&{x}"))
                        .chain(args.iter().map(|a| arg(st, a)))
                        .collect::<Vec<_>>()
                        .join(", "),
                    bs.join(", "),
                ),
                rest,
            ),
            Stmt::OpenAny {
                p,
                ty: t,
                types,
                logicals,
                body,
            } => {
                let names = commas(types.iter().chain(logicals).cloned());
                line(
                    out,
                    d,
                    &format!("open {}: {} as <{names}> {{", place(st, p), ty(st, t)),
                );
                stmt(st, out, d + 1, body);
                line(out, d, "}");
                return;
            }
        };
        line(out, d, &text);
        s = rest;
    }
}

fn arm(st: &Store, out: &mut String, d: usize, head: &str, body: &Stmt) {
    line(out, d + 1, &format!("{head} => {{"));
    stmt(st, out, d + 2, body);
    line(out, d + 1, "}");
}

/// `I`, or `I<T, ..>` with its arguments.
pub fn bound(st: &Store, b: &Bound) -> String {
    if b.args.is_empty() && b.bindings.is_empty() {
        b.r#trait.to_string()
    } else {
        let args = b.args.iter().map(|x| ty(st, x));
        let bindings = b
            .bindings
            .iter()
            .map(|(n, t)| format!("{n} = {}", ty(st, t)));
        format!(
            "{}<{}>",
            b.r#trait,
            commas(args.chain(bindings).collect::<Vec<_>>())
        )
    }
}

fn ty_param(st: &Store, p: &TyParam) -> String {
    if p.r#const {
        return format!("const {}: usize", p.name);
    }
    let mut bounds: Vec<&str> = Vec::new();
    if p.maybe_linear {
        bounds.push("?Discard");
    }
    if p.maybe_local {
        bounds.push("?Send");
    }
    if p.copy {
        bounds.push("Copy");
    }
    if p.maybe_foreign {
        bounds.push("?Foreign");
    }
    let named: Vec<String> = p.bounds.iter().map(|x| bound(st, x)).collect();
    bounds.extend(named.iter().map(String::as_str));
    if bounds.is_empty() {
        p.name.to_string()
    } else {
        format!("{}: {}", p.name, bounds.join(" + "))
    }
}

fn needs(st: &Store, n: &NeedsParam) -> String {
    let ty = logical_ty(st, &n.ty);
    match (&n.place, &n.form) {
        (Some((x, w)), _) => {
            let way: String = w.iter().map(|f| format!(".{f}")).collect();
            format!("{}: {ty} = ptr {x}{way}", n.name)
        }
        (None, Some(x)) => format!("{}: {ty} = form {x}", n.name),
        (None, None) => format!("{}: {ty}", n.name),
    }
}

fn result(st: &Store, r: &FnResult) -> String {
    let component =
        |(x, t): &(bool, Ty)| format!("{}{}", if *x { "&mut " } else { "&" }, ty(st, t));
    match r {
        FnResult::Owned { ty: t } => format!("val {}", ty(st, t)),
        FnResult::Places { components } if components.len() == 1 => component(&components[0]),
        FnResult::Places { components } => {
            format!("({})", commas(components.iter().map(component)))
        }
    }
}

fn op_mode(m: OpMode) -> &'static str {
    match m {
        OpMode::Proved => "proved",
        OpMode::Wrapping => "wrapping",
        OpMode::Overflowing => "overflowing",
    }
}

fn intrinsic(i: Intrinsic) -> String {
    match i {
        Intrinsic::Arith { op, mode: m } => {
            let op = match op {
                ArithOp::Add => "add",
                ArithOp::Sub => "sub",
                ArithOp::Mul => "mul",
                ArithOp::Div => "div",
                ArithOp::Rem => "rem",
                ArithOp::Shl => "shl",
                ArithOp::Shr => "shr",
                ArithOp::And => "and",
                ArithOp::Or => "or",
                ArithOp::Xor => "xor",
            };
            format!("{op} {}", op_mode(m))
        }
        Intrinsic::Cmp { op } => match op {
            CmpOp::Eq => "eq",
            CmpOp::Ne => "ne",
            CmpOp::Lt => "lt",
            CmpOp::Le => "le",
            CmpOp::Gt => "gt",
            CmpOp::Ge => "ge",
        }
        .into(),
        Intrinsic::CharFrom => "char_from".into(),
        Intrinsic::CharCode => "char_code".into(),
        Intrinsic::FloatBits => "float_bits".into(),
        Intrinsic::Not => "not".into(),
        Intrinsic::Neg { mode: m } => format!("neg {}", op_mode(m)),
        Intrinsic::Convert { mode: m } => format!("convert {}", op_mode(m)),
        Intrinsic::Drop => "drop".into(),
        Intrinsic::Abort => "abort".into(),
        Intrinsic::Bits { op } => match op {
            BitsOp::CountOnes => "count_ones",
            BitsOp::CountZeros => "count_zeros",
            BitsOp::LeadingZeros => "leading_zeros",
            BitsOp::TrailingZeros => "trailing_zeros",
            BitsOp::RotateLeft => "rotate_left",
            BitsOp::RotateRight => "rotate_right",
            BitsOp::SwapBytes => "swap_bytes",
        }
        .into(),
        Intrinsic::Bytes { op } => match op {
            BytesOp::ToLe => "to_le_bytes",
            BytesOp::ToBe => "to_be_bytes",
            BytesOp::FromLe => "from_le_bytes",
            BytesOp::FromBe => "from_be_bytes",
        }
        .into(),
        Intrinsic::Mem { op } => match op {
            MemOp::Load => "load",
            MemOp::Take => "take",
            MemOp::Store => "store",
            MemOp::Copy => "copy",
            MemOp::Move => "move",
            MemOp::WriteBytes => "write_bytes",
            MemOp::Offset => "offset",
            MemOp::PtrAddress => "ptr_address",
            MemOp::TagSet => "tag_set",
            MemOp::TagClear => "tag_clear",
            MemOp::TagBits => "tag_bits",
            MemOp::GrantsAligned => "grants_aligned",
            MemOp::CoerceCells => "coerce_cells",
            MemOp::Recast => "recast",
            MemOp::PtrCast => "ptr_cast",
            MemOp::View => "view",
            MemOp::ViewMut => "view_mut",
            MemOp::Zeroed => "zeroed",
            MemOp::Common => "common",
            MemOp::Transmute => "transmute",
            MemOp::Coerce => "coerce",
            MemOp::CoerceRef => "coerce_ref",
            MemOp::CoerceMut => "coerce_mut",
            MemOp::StaticGet => "static_get",
            MemOp::SharedStatic { x } => return format!("shared_static {x}"),
            MemOp::FreshEmpty => "fresh_empty",
            MemOp::ReserveSystem => "reserve_system",
            MemOp::ReturnSystem => "return_system",
            MemOp::EnterInline => "enter_inline",
            MemOp::SliceBound => "slice_bound",
            MemOp::LeaveInline => "leave_inline",
            MemOp::InlineBytes => "inline_bytes",
            MemOp::InlineBlock => "inline_block",
            MemOp::StaticMark => "static_mark",
            MemOp::StaticStorage => "static_storage",
            MemOp::StaticUnmark => "static_unmark",
            MemOp::CellNew => "cell_new",
            MemOp::CellInto => "cell_into",
            MemOp::CellAt => "cell_at",
            MemOp::CellGet => "cell_get",
            MemOp::CellGetMut => "cell_get_mut",
            MemOp::Via => "via",
            MemOp::ViaMut => "via_mut",
            MemOp::SizeOf => "size_of",
            MemOp::SameType => "same_type",
            MemOp::ViewStride => "view_stride",
            MemOp::AlignOf => "align_of",
        }
        .into(),
        Intrinsic::Atomic { op } => match op {
            AtomicOp::Load => "atomic load",
            AtomicOp::Store => "atomic store",
            AtomicOp::Swap => "atomic swap",
            AtomicOp::CompareExchange => "atomic compare_exchange",
            AtomicOp::Add => "atomic add",
            AtomicOp::Sub => "atomic sub",
            AtomicOp::And => "atomic and",
            AtomicOp::Or => "atomic or",
            AtomicOp::Xor => "atomic xor",
            AtomicOp::Min => "atomic min",
            AtomicOp::Max => "atomic max",
            AtomicOp::Fence => "atomic fence",
        }
        .into(),
    }
}

/// The attribute lines of a signature's flags.
fn flags(s: &FnSig) -> String {
    let mut out = String::new();
    let intrinsic = s
        .intrinsic
        .map(|i| format!("#[intrinsic({})]", intrinsic(i)));
    let instruction = s.instruction.as_ref().map(|i| {
        let jump = i.jump.iter().map(|x| format!(", jump {x}"));
        format!(
            "#[instruction({}, {:?}{})]",
            i.arch,
            i.text,
            jump.collect::<String>()
        )
    });
    for (on, attr) in [
        (s.erased, "#[erased]".to_string()),
        (intrinsic.is_some(), intrinsic.unwrap_or_default()),
        (instruction.is_some(), instruction.unwrap_or_default()),
        (s.c_abi, "#[c_abi]".into()),
        (s.drop_def, "#[drop_def]".into()),
    ] {
        if on {
            out.push_str(&attr);
            out.push('\n');
        }
    }
    out
}

/// `fn name<a: I, ..; y: A, ..>(x: M T, ..; z: A, ..) -> (r: R; w: A, ..)`.
fn signature(st: &Store, kw: &str, name: &str, s: &FnSig) -> String {
    let generic = generics(
        s.type_params.iter().map(|x| ty_param(st, x)).collect(),
        s.generic
            .iter()
            .map(|(y, a)| format!("{y}: {}", logical_ty(st, a)))
            .collect(),
    );
    let ps = s
        .params
        .iter()
        .map(|(x, (m, t))| format!("{x}: {}{}", mode(*m), ty(st, t)))
        .collect();
    let gs = s
        .gives
        .iter()
        .map(|(w, a)| format!("{w}: {}", logical_ty(st, a)))
        .collect();
    format!(
        "{}{kw} {name}{generic}{} -> {}",
        flags(s),
        groups(ps, s.needs.iter().map(|x| needs(st, x)).collect()),
        groups(vec![format!("{}: {}", s.result, result(st, &s.ret))], gs)
    )
}

fn body(st: &Store, b: Option<&Stmt>) -> String {
    match b {
        None => ";\n".into(),
        Some(s) => {
            let mut out = String::from(" {\n");
            stmt(st, &mut out, 1, s);
            out.push_str("}\n");
            out
        }
    }
}

fn definition(x: &Definition) -> String {
    format!(
        "{}{}: {} := {}\n",
        if x.opaque_body { "opaque def " } else { "def " },
        x.name,
        t_term(&embed(&x.r#type)),
        t_term(&embed(&x.value))
    )
}

/// `#[drop(f)]`: the type's `Drop` implementation's `drop` is `f`.
fn drop_attr(drop: &Option<String>) -> String {
    drop.as_ref()
        .map_or(String::new(), |f| format!("#[drop({f})]\n"))
}

fn num_bound(b: &NumBound) -> String {
    match b {
        NumBound::Lit { n } => n.to_string(),
        NumBound::Param { name } => name.to_string(),
        NumBound::Neg { a } => format!("-{}", num_bound(a)),
        NumBound::Op { o, a, b } => {
            let o = match o {
                BoundOp::Add => "+",
                BoundOp::Sub => "-",
                BoundOp::Mul => "*",
                BoundOp::Div => "/",
                BoundOp::Rem => "%",
                BoundOp::Shl => "<<",
            };
            format!("({} {o} {})", num_bound(a), num_bound(b))
        }
    }
}

/// `#[number(n < 5)]`: a proof of the struct bounds its field `n`.
fn condition(st: &Store, k: &Condition) -> String {
    let at = (k.given.as_ref()).map_or(String::new(), |t| format!(": {}", ty(st, t)));
    let o = match k.compare {
        Compare::Lt => "<",
        Compare::Le => "<=",
        Compare::Gt => ">",
        Compare::Ge => ">=",
        Compare::Eq => "==",
        Compare::Ne => "!=",
    };
    format!("#[number({}{at} {o} {})]\n", k.field, num_bound(&k.bound))
}

fn struct_decl(st: &Store, s: &StructDecl) -> String {
    format!(
        "{}{}{}{}{}{}struct {}{} {{ {} }}\n",
        (s.conditions.iter())
            .map(|k| condition(st, k))
            .collect::<String>(),
        if s.plain { "#[plain]\n" } else { "" },
        if s.linear { "#[linear]\n" } else { "" },
        if s.copy { "#[copy]\n" } else { "" },
        drop_attr(&s.drop),
        if s.c_abi { "#[c_abi]\n" } else { "" },
        s.name,
        generics(
            s.type_params.iter().map(|x| ty_param(st, x)).collect(),
            (s.indices.iter())
                .map(|(x, a)| format!("{x}: {}", logical_ty(st, a)))
                .collect()
        ),
        commas(s.fields.iter().map(|(f, t)| format!("{f}: {}", ty(st, t))))
    )
}

fn enum_decl(st: &Store, e: &EnumDecl) -> String {
    let variants = e.variants.iter().map(|(v, ts)| {
        if ts.is_empty() {
            v.clone()
        } else {
            format!("{v}({})", commas(ts.iter().map(|x| ty(st, x))))
        }
    });
    format!(
        "{}{}{}{}{}enum {}{} {{ {} }}\n",
        if e.plain { "#[plain]\n" } else { "" },
        if e.linear { "#[linear]\n" } else { "" },
        if e.copy { "#[copy]\n" } else { "" },
        e.tag
            .as_ref()
            .map_or(String::new(), |t| format!("#[repr(C, {})]\n", ty(st, t))),
        drop_attr(&e.drop),
        e.name,
        generics(
            e.type_params.iter().map(|x| ty_param(st, x)).collect(),
            vec![]
        ),
        commas(variants)
    )
}

fn trait_decl(st: &Store, t: &TraitDecl) -> String {
    // As in the model, print the declared parameters after Self. Only
    // Self's bound needs the indices.
    let params = kernel::lead_at(t, vec![])
        .iter()
        .skip(1)
        .map(|p| ty_param(st, p))
        .collect();
    let mut bounds: Vec<String> = t.supers.iter().map(|x| bound(st, x)).collect();
    if t.maybe_local {
        bounds.insert(0, "?Send".to_string());
    }
    let supers = if bounds.is_empty() {
        String::new()
    } else {
        format!(": {}", bounds.join(" + "))
    };
    let mut out = format!("trait {}{}{supers} {{\n", t.name, generics(params, vec![]));
    line(
        &mut out,
        1,
        &format!("interface := {};", term(st, &t.interface)),
    );
    for n in &t.assocs {
        let mut bounds = vec![];
        if t.maybe_linear_assocs.contains(n) {
            bounds.push("?Discard".to_string());
        }
        if t.maybe_local_assocs.contains(n) {
            bounds.push("?Send".to_string());
        }
        if t.copy_assocs.contains(n) {
            bounds.push("Copy".to_string());
        }
        for (name, b) in &t.assoc_bounds {
            if name == n {
                bounds.push(bound(st, b));
            }
        }
        let sep = if bounds.is_empty() { "" } else { ": " };
        line(
            &mut out,
            1,
            &format!("type {n}{sep}{};", bounds.join(" + ")),
        );
    }
    for (m, s) in &t.members {
        for l in format!("{};", signature(st, "fn", m, s)).split('\n') {
            line(&mut out, 1, l);
        }
    }
    for (m, f) in &t.defaults {
        line(&mut out, 1, &format!("default {m} = {f};"));
    }
    out.push_str("}\n");
    out
}

fn impl_decl(st: &Store, i: &Impl) -> String {
    let mut out = format!(
        "impl{} {}{} for {} {{\n",
        generics(
            i.type_params.iter().map(|x| ty_param(st, x)).collect(),
            vec![]
        ),
        i.r#trait,
        generics(i.args.iter().map(|x| ty(st, x)).collect(), vec![]),
        ty(st, &i.ty)
    );
    line(
        &mut out,
        1,
        &format!("witness := {};", term(st, &i.witness)),
    );
    for (n, t) in &i.assoc_tys {
        line(&mut out, 1, &format!("type {n} = {};", ty(st, t)));
    }
    for (m, f) in &i.members {
        line(&mut out, 1, &format!("{m} = {f};"));
    }
    out.push_str("}\n");
    out
}

fn static_decl(st: &Store, s: &StaticDecl) -> String {
    format!(
        "static {}{}: {} = {};\n",
        match (s.mutable, s.shared) {
            (true, _) => "mut ",
            (_, true) => "shared ",
            _ => "",
        },
        s.name,
        ty(st, &s.ty),
        datum(&s.init)
    )
}

/// Print signatures in declaration order within each group. Orphan
/// bodies are printed last, even when the input fails admission.
pub fn program(st: &Store, p: &Program) -> String {
    let functions = super::Functions::new(p);
    let lookup = |n: &str| Some(functions.ordinary_by_name(n)?.body?.1.read());
    let mut decls: Vec<String> = Vec::new();
    decls.extend(p.definitions.iter().map(definition));
    decls.extend(p.structs.iter().map(|x| struct_decl(st, x)));
    decls.extend(p.enums.iter().map(|x| enum_decl(st, x)));
    decls.extend(p.traits.iter().map(|x| trait_decl(st, x)));
    decls.extend(p.impls.iter().map(|x| impl_decl(st, x)));
    decls.extend(p.statics.iter().map(|x| static_decl(st, x)));
    decls.extend(
        functions
            .erased()
            .map(|(n, s, b)| signature(st, "erased fn", n, s) + &body(st, b)),
    );
    decls.extend(
        functions
            .ordinary()
            .map(|(n, s, _)| signature(st, "fn", n, s) + &body(st, lookup(n).as_deref())),
    );
    decls.extend(
        p.bodies
            .iter()
            .filter(|row| functions.ordinary_by_name(row.name()).is_none())
            .map(|row| format!("body {}{}", row.name(), body(st, Some(&row.read())))),
    );
    hashed(&decls.join("\n"))
}

/// FNV-1a, 64 bits, over the UTF-8 bytes of `s`; its low 32 bits as 8 hex
/// digits.
fn hash(s: &str) -> String {
    let h = s.bytes().fold(14695981039346656037u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(1099511628211)
    });
    format!("{:08x}", h & 0xffff_ffff)
}

/// Replace each innermost `⟦t⟧` by `@h`, then list each `@h := t` once, in
/// the order first met, after the text.
fn hashed(s: &str) -> String {
    let mut stack = vec![String::new()];
    let mut seen = Vec::new();
    let mut table = String::new();
    for c in s.chars() {
        match c {
            '⟦' => stack.push(String::new()),
            '⟧' if stack.len() >= 2 => {
                let inner = stack.pop().expect("an open term");
                let h = hash(&inner);
                if !seen.contains(&h) {
                    table.push_str(&format!("@{h} := {inner}\n"));
                    seen.push(h.clone());
                }
                stack
                    .last_mut()
                    .expect("the text")
                    .push_str(&format!("@{h}"));
            }
            '⟧' => {}
            c => stack.last_mut().expect("the text").push(c),
        }
    }
    let text = stack.swap_remove(0);
    if table.is_empty() {
        text
    } else {
        format!("{text}\n{table}")
    }
}

/// A body as text, its long closed terms hashed.
pub fn body_text(st: &Store, s: &Stmt) -> String {
    let mut out = String::new();
    stmt(st, &mut out, 0, s);
    hashed(&out)
}
