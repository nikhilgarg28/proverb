//! A program of the chapter 13 core as text, in the notation of
//! `core.syntax`, for reading: a debug form, not an input.
//!
//! The model's printer (`CoreSpec.Print`) writes the same text for the same
//! program. `export chapter13` writes its text beside each fixture as
//! `<name>.core`, and the corpus test compares it with this printer's. The
//! notation chapter 13 does not give is chosen in `CoreSpec.Print`, and this
//! file follows it line for line, including the hashing of long closed
//! terms (`@h`, listed after the text).

use super::*;
use crate::proof_kernel::Term;
use std::fmt;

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

fn levels(name: &str, ls: &[u32]) -> String {
    if ls.is_empty() {
        name.to_string()
    } else {
        format!("{name}.{{{}}}", commas(ls.iter().map(u32::to_string)))
    }
}

/// A term with no free variable longer than this is printed by hash.
const HASH_FROM: usize = 60;

/// The term, marked `⟦..⟧` for hashing when it is closed and long.
pub fn term(t: &Tm) -> String {
    let s = raw(t);
    if closed(t) && s.chars().count() > HASH_FROM {
        format!("⟦{s}⟧")
    } else {
        s
    }
}

/// No variable of `L` occurs in the term (`KTm.anyVar`).
fn closed(t: &Tm) -> bool {
    match t {
        Tm::Var { .. } => false,
        Tm::App { f, a } => closed(f) && closed(a),
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => closed(domain) && closed(body),
        Tm::LetE { ty, value, body } => closed(ty) && closed(value) && closed(body),
        Tm::Field { t, .. } | Tm::IsBool { t, .. } => closed(t),
        Tm::SetField { t, v, .. } => closed(t) && closed(v),
        Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
            shape_closed(s) && values.iter().all(closed)
        }
        Tm::ShapeTy { s } => shape_closed(s),
        Tm::Cases { s, t, r, arms } => {
            shape_closed(s) && closed(t) && closed(r) && arms.iter().all(closed)
        }
        Tm::Model { t, r } => closed(t) && closed(r),
        _ => true,
    }
}

fn shape_closed(s: &Shape) -> bool {
    match s {
        Shape::Scalar { r#type } => closed(r#type),
        Shape::Record { fields, .. }
        | Shape::Enum {
            variants: fields, ..
        } => fields.iter().all(|(_, s)| shape_closed(s)),
    }
}

fn raw(t: &Tm) -> String {
    match t {
        Tm::Var { x } => x.clone(),
        Tm::Bound { i } => format!("#{i}"),
        Tm::Sort { u } => format!("Sort {u}"),
        Tm::Const { name, levels: ls } => levels(name, ls),
        Tm::App { .. } => {
            let mut args = Vec::new();
            let mut head = t;
            while let Tm::App { f, a } = head {
                args.push(atom(a));
                head = f;
            }
            args.push(atom(head));
            args.reverse();
            args.join(" ")
        }
        Tm::Lam { domain, body } => format!("fun _: {} => {}", term(domain), term(body)),
        Tm::Pi { domain, body } => format!("(_: {}) -> {}", term(domain), term(body)),
        Tm::LetE { ty, value, body } => {
            format!("let _: {} := {}; {}", term(ty), term(value), term(body))
        }
        Tm::Nat { n } => n.clone(),
        Tm::Field { t, f } => format!("{}.{f}", atom(t)),
        Tm::SetField { t, f, v } => format!("{}{{{f} := {}}}", atom(t), term(v)),
        Tm::Record { s, values } => format!("{}{{{}}}", shape(s), commas(values.iter().map(term))),
        Tm::Variant { s, v, values } => {
            format!("{}::{v}({})", shape(s), commas(values.iter().map(term)))
        }
        Tm::IsBool { t, value } => format!("@({} === {value})", term(t)),
        Tm::ShapeTy { s } => format!("Snap({})", shape(s)),
        Tm::Cases { t, r, arms, .. } => format!(
            "cases {} : {} {{{}}}",
            atom(t),
            atom(r),
            commas(arms.iter().map(term))
        ),
        Tm::Model { t, r } => format!("model {} : {}", atom(t), atom(r)),
        Tm::Unrepresented { what } => format!("unrepresented({what})"),
        Tm::Hole { id } => format!("?{id}"),
        Tm::Now { id, x } => format!("now{id}({x})"),
    }
}

/// A term in an argument position.
fn atom(t: &Tm) -> String {
    let s = term(t);
    if s.starts_with('⟦') {
        return s;
    }
    match t {
        Tm::Sort { .. } | Tm::App { .. } | Tm::Lam { .. } | Tm::Pi { .. } | Tm::LetE { .. } => {
            format!("({s})")
        }
        _ => s,
    }
}

/// A snapshot type: the term of a scalar's type, or a declaration's name.
fn shape(s: &Shape) -> String {
    match s {
        Shape::Scalar { r#type } => atom(r#type),
        Shape::Record { name, .. } | Shape::Enum { name, .. } => name.clone(),
    }
}

pub fn logical_ty(a: &LogicalTy) -> String {
    match a {
        LogicalTy::Ty { r#type } => term(r#type),
        LogicalTy::Snap { s } => format!("Snap({})", shape(s)),
        LogicalTy::Perm { name, indices } if indices.is_empty() => name.clone(),
        LogicalTy::Perm { name, indices } => {
            format!("{name}({})", commas(indices.iter().map(term)))
        }
        LogicalTy::Root { r } => match r {
            crate::chapter13::RootPerm::Abort => "Abort",
            crate::chapter13::RootPerm::Heap => "Heap",
            crate::chapter13::RootPerm::Globals => "Globals",
        }
        .into(),
        LogicalTy::None => "none".into(),
        LogicalTy::Defined { r#type, value } => {
            format!("{} := {}", logical_ty(r#type), term(value))
        }
    }
}

/// A kernel term, as a term of the logic (`Kernel.embed`).
fn embed(t: &Term) -> Tm {
    let b = |t: &Term| Box::new(embed(t));
    match t {
        Term::Sort { level } => Tm::Sort { u: *level },
        Term::Bound { index } => Tm::Bound { i: *index },
        Term::Constant { name, levels } => Tm::Const {
            name: name.clone(),
            levels: levels.clone(),
        },
        Term::App { r#fn, arg } => Tm::App {
            f: b(r#fn),
            a: b(arg),
        },
        Term::Lam { domain, body } => Tm::Lam {
            domain: b(domain),
            body: b(body),
        },
        Term::Pi { domain, body } => Tm::Pi {
            domain: b(domain),
            body: b(body),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Tm::LetE {
            ty: b(r#type),
            value: b(value),
            body: b(body),
        },
        // The model reads the numeral as a number.
        Term::Nat { value } => {
            let digits = value.trim_start_matches('0');
            Tm::Nat {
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

pub fn ty(t: &Ty) -> String {
    match t {
        Ty::Int {
            width,
            signed,
            size,
        } => format!("{}{}", sign(*signed), int_width(*width, *size)),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Float { width } => format!("f{width}"),
        Ty::Ptr { target } => format!("Ptr<{}>", ty(target)),
        Ty::Array {
            elem,
            len: Len::Lit { n },
        } => format!("[{}; {n}]", ty(elem)),
        Ty::Array {
            elem,
            len: Len::Param { name },
        } => format!("[{}; {name}]", ty(elem)),
        Ty::Slice { elem } => format!("[{}]", ty(elem)),
        Ty::Str => "str".into(),
        Ty::Tuple { elems } if elems.len() == 1 => format!("({},)", ty(&elems[0])),
        Ty::Tuple { elems } => format!("({})", commas(elems.iter().map(ty))),
        Ty::Named {
            name,
            args,
            indices,
        } => {
            format!(
                "{name}{}",
                generics(
                    args.iter().map(ty).collect(),
                    indices.iter().map(term).collect()
                )
            )
        }
        Ty::FnPtr { modes, params, ret } => format!(
            "fn({}) -> {}",
            commas(
                modes
                    .iter()
                    .zip(params)
                    .map(|(m, p)| format!("{}{}", mode(*m), ty(p)))
            ),
            ty(ret)
        ),
        Ty::ExternFn { params, ret } => {
            format!(
                "extern fn({}) -> {}",
                commas(params.iter().map(ty)),
                ty(ret)
            )
        }
        // binders are printed by their position names (`core.any.type`)
        Ty::Any {
            binders,
            logicals,
            body,
        } => {
            let tys = binders
                .iter()
                .enumerate()
                .map(|(i, (bounds, maybe_linear))| {
                    let bs: Vec<String> = maybe_linear
                        .then(|| "?Discard".to_string())
                        .into_iter()
                        .chain(bounds.iter().map(|(i, args)| {
                            if args.is_empty() {
                                i.clone()
                            } else {
                                format!("{i}<{}>", commas(args.iter().map(ty)))
                            }
                        }))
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
                .map(|(j, a)| format!("{}: {}", super::any_logical(0, j), logical_ty(a)));
            let binders = if logicals.is_empty() {
                commas(tys)
            } else {
                format!("{}; {}", commas(tys), commas(ls))
            };
            format!("Any<|{binders}| {}>", ty(body))
        }
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        } => format!(
            "{}::{name}{}",
            r#trait,
            generics(
                args.iter().map(ty).collect(),
                indices.iter().map(term).collect()
            )
        ),
        Ty::Never => "!".into(),
        Ty::Param { name } => name.clone(),
        Ty::Logical { ty: a } => logical_ty(a),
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

pub fn place(p: &Place) -> String {
    match p {
        Place::Loc { x } => x.clone(),
        Place::Stat { x } => format!("static {x}"),
        Place::Field { p, f } => format!("{}.{f}", place(p)),
        Place::Elem { p, index, proof } => {
            format!("{}[{}; {}]", place(p), operand(index), term(proof))
        }
        Place::Range { p, lo, hi, proof } => {
            format!(
                "{}[{}..{}; {}]",
                place(p),
                operand(lo),
                operand(hi),
                term(proof)
            )
        }
        Place::Payload { p, variant } => format!("{}@{variant}", place(p)),
        Place::AnyPayload { p } => format!("{}@any", place(p)),
    }
}

pub fn operand(o: &Operand) -> String {
    match o {
        Operand::Copy { p } => format!("copy {}", place(p)),
        Operand::Move { p } => format!("move {}", place(p)),
        Operand::Const { c } => constant(c),
        Operand::FnAddr { g, types, indices } => format!(
            "fn {g}{}",
            generics(
                types.iter().map(ty).collect(),
                indices.iter().map(term).collect()
            )
        ),
    }
}

fn places(ps: &[Place]) -> String {
    format!("({})", commas(ps.iter().map(place)))
}

fn arg(a: &Arg) -> String {
    match a {
        Arg::Val { o } => operand(o),
        Arg::Shr { p } => format!("&{}", place(p)),
        Arg::Mut { p } => format!("&mut {}", place(p)),
        Arg::Shrs { ps } => format!("&{}", places(ps)),
        Arg::Muts { ps } => format!("&mut {}", places(ps)),
    }
}

fn larg(a: &LArg) -> String {
    match a {
        LArg::Term { t } => term(t),
        LArg::Perm { k, mode: Mode::Val } => format!("perm {k}"),
        LArg::Perm { k, mode: m } => format!("{}{k}", mode(*m)),
        LArg::Place { p, exclusive } => {
            format!("{}{}", if *exclusive { "&mut " } else { "&" }, place(p))
        }
    }
}

fn target(f: &Target) -> String {
    let head = match &f.callee {
        Callee::Fn { g } => g.clone(),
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
                    args.iter().map(ty).collect(),
                    indices.iter().map(term).collect()
                )
            )
        }
    };
    head + &generics(
        f.types.iter().map(ty).collect(),
        f.indices.iter().map(term).collect(),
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
fn apart(ts: &[Tm]) -> String {
    if ts.is_empty() {
        String::new()
    } else {
        format!(" apart ({})", commas(ts.iter().map(term)))
    }
}

fn call(f: &Target, args: &[Arg], largs: &[LArg], bs: &[String], ap: &[Tm]) -> String {
    format!(
        "{}{}{}{}",
        target(f),
        groups(
            args.iter().map(arg).collect(),
            largs.iter().map(larg).collect()
        ),
        binds(bs),
        apart(ap)
    )
}

pub fn rval(r: &RVal) -> String {
    match r {
        RVal::Use { o } => operand(o),
        RVal::Call {
            f,
            args,
            largs,
            binds: bs,
            apart: ap,
        } => call(f, args, largs, bs, ap),
        RVal::CallPtr { o, args } => {
            format!("call {}({})", operand(o), commas(args.iter().map(arg)))
        }
        RVal::Struct {
            ty: t,
            fields,
            logical,
        } => {
            let rt = commas(fields.iter().map(|(f, o)| format!("{f} = {}", operand(o))));
            let lt = commas(logical.iter().map(|(f, t)| format!("{f} = {}", term(t))));
            if logical.is_empty() {
                format!("{} {{ {rt} }}", ty(t))
            } else {
                format!("{} {{ {rt}; {lt} }}", ty(t))
            }
        }
        RVal::Variant {
            ty: t,
            v,
            fields,
            logical,
        } => format!(
            "{}::{v}{}",
            ty(t),
            groups(
                fields.iter().map(operand).collect(),
                logical.iter().map(term).collect()
            )
        ),
        RVal::Tuple { elems } if elems.len() == 1 => format!("({},)", operand(&elems[0])),
        RVal::Tuple { elems } => format!("({})", commas(elems.iter().map(operand))),
        RVal::Array { elem, elems } => {
            format!("array<{}>[{}]", ty(elem), commas(elems.iter().map(operand)))
        }
        RVal::Repeated { o, n } => format!("[{}; {n}]", operand(o)),
        RVal::Len { p } => format!("len(&{})", place(p)),
        RVal::AnyMk {
            ty: t,
            witnesses,
            logical,
            o,
        } => format!("{}({})", any_built(t, witnesses, logical), operand(o)),
    }
}

/// `Any<..>[C..; t..]`, a trait value type with the witnesses it is built
/// with.
fn any_built(t: &Ty, witnesses: &[Ty], logical: &[Tm]) -> String {
    format!(
        "{}[{}; {}]",
        ty(t),
        commas(witnesses.iter().map(ty)),
        commas(logical.iter().map(term))
    )
}

/// `[x -> v, ..]`, nothing when nothing is listed.
fn listed(xs: &[(String, String)]) -> String {
    if xs.is_empty() {
        String::new()
    } else {
        format!(
            "[{}]",
            commas(xs.iter().map(|(x, v)| format!("{x} -> {v}")))
        )
    }
}

fn params(ps: &[(String, LogicalTy)]) -> String {
    format!(
        "({})",
        commas(ps.iter().map(|(y, a)| format!("{y}: {}", logical_ty(a))))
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
pub fn stmt(out: &mut String, d: usize, mut s: &Stmt) {
    loop {
        let (text, rest): (String, &Stmt) = match s {
            Stmt::Var { x, ty: t, rest } => (format!("var {x}: {};", ty(t)), rest),
            Stmt::Assign { p, r, rest } => (format!("{} := {};", place(p), rval(r)), rest),
            Stmt::LetE {
                x,
                ty: a,
                value,
                rest,
            } => (
                format!("let {x}: {} := {};", logical_ty(a), term(value)),
                rest,
            ),
            Stmt::Take { k, p, rest } => (format!("take {k} := {};", place(p)), rest),
            Stmt::Put { p, k, rest } => (format!("put {} := {k};", place(p)), rest),
            Stmt::Unpack { p, rest } => (format!("unpack {};", place(p)), rest),
            Stmt::Destruct { p, rest } => (format!("destruct {};", place(p)), rest),
            Stmt::Pack { p, proofs, rest } if proofs.is_empty() => {
                (format!("pack {};", place(p)), rest)
            }
            Stmt::Pack { p, proofs, rest } => (
                format!(
                    "pack {} using ({});",
                    place(p),
                    commas(proofs.iter().map(term))
                ),
                rest,
            ),
            Stmt::Case { o, h, arms } => {
                line(out, d, &format!("case {} as {h} of {{", operand(o)));
                for (v, (xs, body)) in arms {
                    let head = match xs {
                        None => v.clone(),
                        Some(xs) => format!("{v}({})", xs.join(", ")),
                    };
                    arm(out, d, &head, body);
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
                line(out, d, &format!("case {m}{} as {h} of {{", place(p)));
                for (v, body) in arms {
                    arm(out, d, v, body);
                }
                line(out, d, "}");
                return;
            }
            Stmt::Select { p, v, proof, rest } => (
                format!("select {} as {v} using {};", place(p), term(proof)),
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
                    &format!("join {j}{}{} = {{", listed(ls), params(ps)),
                );
                stmt(out, d + 1, body);
                line(out, d, "} in");
                s = rest;
                continue;
            }
            Stmt::Jump { j, args } => {
                line(
                    out,
                    d,
                    &format!("jump {j}({})", commas(args.iter().map(larg))),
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
                let ps = commas(
                    ps.iter()
                        .zip(inits)
                        .map(|((y, a), i)| format!("{y}: {} := {}", logical_ty(a), larg(i))),
                );
                line(
                    out,
                    d,
                    &format!(
                        "loop {l}{}({ps}) exit {}{} {{",
                        listed(ls),
                        listed(exit_listed),
                        params(exit_params)
                    ),
                );
                stmt(out, d + 1, body);
                line(out, d, "};");
                s = rest;
                continue;
            }
            Stmt::Continue { l, args } => {
                line(
                    out,
                    d,
                    &format!("continue {l}({})", commas(args.iter().map(larg))),
                );
                return;
            }
            Stmt::Break { l, args } => {
                line(
                    out,
                    d,
                    &format!("break {l}({})", commas(args.iter().map(larg))),
                );
                return;
            }
            Stmt::Ret { o, gives } => {
                line(
                    out,
                    d,
                    &format!(
                        "return {}",
                        groups(vec![operand(o)], gives.iter().map(larg).collect())
                    ),
                );
                return;
            }
            Stmt::RetPlaces { ps, gives } => {
                let text = groups(
                    ps.iter().map(place).collect(),
                    gives.iter().map(larg).collect(),
                );
                line(out, d, &format!("return places {text}"));
                return;
            }
            Stmt::Abort { k } => {
                line(out, d, &format!("abort &{k}"));
                return;
            }
            Stmt::Absurd { t } => {
                line(out, d, &format!("absurd {}", term(t)));
                return;
            }
            Stmt::EndE { x, rest } => (format!("end {x};"), rest),
            Stmt::Clear { p, rest } => (format!("clear {};", place(p)), rest),
            Stmt::Hold {
                x,
                exclusive,
                p,
                apart: ap,
                rest,
            } => {
                let m = if *exclusive { "&mut " } else { "&" };
                (format!("hold {x} = {m}{}{};", place(p), apart(ap)), rest)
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
                format!("hold {x} = {};", call(f, args, largs, bs, ap)),
                rest,
            ),
            Stmt::Release { x, binds: bs, rest } => (format!("release {x}{};", binds(bs)), rest),
            Stmt::Enter {
                v,
                f,
                x,
                key,
                pin,
                rest,
            } => (
                format!("enter {v} := {}(&{x}) -> ({key}, {pin});", target(f)),
                rest,
            ),
            Stmt::AnyHold {
                x,
                ty: t,
                witnesses,
                logical,
                k,
                rest,
            } => (
                format!("{x} := {}({k});", any_built(t, witnesses, logical)),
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
                    &format!("open {}: {} as <{names}> {{", place(p), ty(t)),
                );
                stmt(out, d + 1, body);
                line(out, d, "}");
                return;
            }
        };
        line(out, d, &text);
        s = rest;
    }
}

fn arm(out: &mut String, d: usize, head: &str, body: &Stmt) {
    line(out, d + 1, &format!("{head} => {{"));
    stmt(out, d + 2, body);
    line(out, d + 1, "}");
}

/// `I`, or `I<T, ..>` with its arguments.
pub fn bound(b: &Bound) -> String {
    if b.args.is_empty() {
        b.r#trait.clone()
    } else {
        format!(
            "{}<{}>",
            b.r#trait,
            commas(b.args.iter().map(ty).collect::<Vec<_>>())
        )
    }
}

fn ty_param(p: &TyParam) -> String {
    let mut bounds: Vec<&str> = Vec::new();
    if p.maybe_linear {
        bounds.push("?Discard");
    }
    if p.copy {
        bounds.push("Copy");
    }
    let named: Vec<String> = p.bounds.iter().map(bound).collect();
    bounds.extend(named.iter().map(String::as_str));
    if bounds.is_empty() {
        p.name.clone()
    } else {
        format!("{}: {}", p.name, bounds.join(" + "))
    }
}

fn needs(n: &NeedsParam) -> String {
    if n.perm {
        let after = n
            .after
            .as_ref()
            .map(|a| format!(" -> {}", logical_ty(a)))
            .unwrap_or_default();
        format!(
            "perm {}: {}{}{after}",
            n.name,
            mode(n.mode),
            logical_ty(&n.ty)
        )
    } else {
        format!("{}: {}", n.name, logical_ty(&n.ty))
    }
}

fn result(r: &FnResult) -> String {
    let component = |(x, t): &(bool, Ty)| format!("{}{}", if *x { "&mut " } else { "&" }, ty(t));
    match r {
        FnResult::Owned { ty: t } => format!("val {}", ty(t)),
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
        Intrinsic::Not => "not".into(),
        Intrinsic::Neg { mode: m } => format!("neg {}", op_mode(m)),
        Intrinsic::Convert { mode: m } => format!("convert {}", op_mode(m)),
        Intrinsic::Drop => "drop".into(),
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
    }
}

/// The attribute lines of a signature's flags.
fn flags(s: &FnSig) -> String {
    let mut out = String::new();
    let intrinsic = s
        .intrinsic
        .map(|i| format!("#[intrinsic({})]", intrinsic(i)));
    for (on, attr) in [
        (s.erased, "#[erased]".to_string()),
        (intrinsic.is_some(), intrinsic.unwrap_or_default()),
        (s.scope_enter, "#[scope_enter]".into()),
        (s.scope_exit, "#[scope_exit]".into()),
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
fn signature(kw: &str, name: &str, s: &FnSig) -> String {
    let generic = generics(
        s.type_params.iter().map(ty_param).collect(),
        s.generic
            .iter()
            .map(|(y, a)| format!("{y}: {}", logical_ty(a)))
            .collect(),
    );
    let ps = s
        .params
        .iter()
        .map(|(x, (m, t))| format!("{x}: {}{}", mode(*m), ty(t)))
        .collect();
    let gs = s
        .gives
        .iter()
        .map(|(w, a)| format!("{w}: {}", logical_ty(a)))
        .collect();
    format!(
        "{}{kw} {name}{generic}{} -> {}",
        flags(s),
        groups(ps, s.needs.iter().map(needs).collect()),
        groups(vec![format!("{}: {}", s.result, result(&s.ret))], gs)
    )
}

fn body(b: Option<&Stmt>) -> String {
    match b {
        None => ";\n".into(),
        Some(s) => {
            let mut out = String::from(" {\n");
            stmt(&mut out, 1, s);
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
        term(&embed(&x.r#type)),
        term(&embed(&x.value))
    )
}

/// `#[drop(f)]`: the type's `Drop` implementation's `drop` is `f`.
fn drop_attr(drop: &Option<String>) -> String {
    drop.as_ref()
        .map_or(String::new(), |f| format!("#[drop({f})]\n"))
}

fn struct_decl(s: &StructDecl) -> String {
    format!(
        "{}{}{}{}struct {}{} {{ {} }}\n",
        if s.plain { "#[plain]\n" } else { "" },
        if s.linear { "#[linear]\n" } else { "" },
        if s.copy { "#[copy]\n" } else { "" },
        drop_attr(&s.drop),
        s.name,
        generics(
            s.type_params.iter().map(ty_param).collect(),
            s.indices.clone()
        ),
        commas(s.fields.iter().map(|(f, t)| format!("{f}: {}", ty(t))))
    )
}

fn enum_decl(e: &EnumDecl) -> String {
    let variants = e.variants.iter().map(|(v, ts)| {
        if ts.is_empty() {
            v.clone()
        } else {
            format!("{v}({})", commas(ts.iter().map(ty)))
        }
    });
    format!(
        "{}{}{}enum {}{} {{ {} }}\n",
        if e.plain { "#[plain]\n" } else { "" },
        if e.copy { "#[copy]\n" } else { "" },
        drop_attr(&e.drop),
        e.name,
        generics(e.type_params.iter().map(ty_param).collect(), vec![]),
        commas(variants)
    )
}

fn trait_decl(t: &TraitDecl) -> String {
    let supers = if t.supers.is_empty() {
        String::new()
    } else {
        format!(
            ": {}",
            t.supers.iter().map(bound).collect::<Vec<_>>().join(" + ")
        )
    };
    let mut out = format!(
        "trait {}{}{supers} {{\n",
        t.name,
        generics(t.params.clone(), vec![])
    );
    line(
        &mut out,
        1,
        &format!("interface := {};", term(&t.interface)),
    );
    for n in &t.assocs {
        line(&mut out, 1, &format!("type {n};"));
    }
    for (m, s) in &t.members {
        for l in format!("{};", signature("fn", m, s)).split('\n') {
            line(&mut out, 1, l);
        }
    }
    for (m, f) in &t.defaults {
        line(&mut out, 1, &format!("default {m} = {f};"));
    }
    out.push_str("}\n");
    out
}

fn impl_decl(i: &Impl) -> String {
    let mut out = format!(
        "impl{} {}{} for {} {{\n",
        generics(i.type_params.iter().map(ty_param).collect(), vec![]),
        i.r#trait,
        generics(i.args.iter().map(ty).collect(), vec![]),
        ty(&i.ty)
    );
    line(&mut out, 1, &format!("witness := {};", term(&i.witness)));
    for (n, t) in &i.assoc_tys {
        line(&mut out, 1, &format!("type {n} = {};", ty(t)));
    }
    for (m, f) in &i.members {
        line(&mut out, 1, &format!("{m} = {f};"));
    }
    out.push_str("}\n");
    out
}

fn record(r: &PermRecord) -> String {
    format!(
        "{}perm record {}({}) {{ {}; {} }}\n",
        if r.linear { "linear " } else { "" },
        r.name,
        commas(r.indices.iter().map(|(i, t)| format!("{i}: {}", term(t)))),
        commas(r.values.iter().map(|(v, t)| format!("{v}: {}", term(t)))),
        commas(
            r.fields
                .iter()
                .map(|(f, a)| format!("{f}: {}", logical_ty(a)))
        )
    )
}

fn static_decl(s: &StaticDecl) -> String {
    format!(
        "static {}{}: {} = {};\n",
        if s.mutable { "mut " } else { "" },
        s.name,
        ty(&s.ty),
        constant(&s.init)
    )
}

/// The program's declarations, one after another with a blank line
/// between: definitions, permission types, records, roots, structs, enums,
/// traits, implementations, statics, trusted declarations, erased
/// functions, then functions, each with its body when it has one and the
/// bodies with no signature after them.
pub fn program(p: &Program) -> String {
    let lookup = |n: &str| p.bodies.iter().find(|(m, _)| m == n).map(|(_, b)| b);
    let mut decls: Vec<String> = Vec::new();
    decls.extend(p.definitions.iter().map(definition));
    decls.extend(
        p.perms
            .iter()
            .map(|(n, l)| format!("{}perm {n};\n", if *l { "linear " } else { "" })),
    );
    decls.extend(p.records.iter().map(record));
    decls.extend(p.structs.iter().map(struct_decl));
    decls.extend(p.enums.iter().map(enum_decl));
    decls.extend(p.traits.iter().map(trait_decl));
    decls.extend(p.impls.iter().map(impl_decl));
    decls.extend(p.statics.iter().map(static_decl));
    decls.extend(
        p.trusted
            .iter()
            .map(|(n, s)| format!("{};\n", signature("trusted fn", n, s))),
    );
    decls.extend(
        p.erased_fns
            .iter()
            .map(|(n, (s, b))| signature("erased fn", n, s) + &body(b.as_ref())),
    );
    decls.extend(
        p.fns
            .iter()
            .map(|(n, s)| signature("fn", n, s) + &body(lookup(n))),
    );
    decls.extend(
        p.bodies
            .iter()
            .filter(|(n, _)| !p.fns.iter().any(|(m, _)| m == n))
            .map(|(n, b)| format!("body {n}{}", body(Some(b)))),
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

impl fmt::Display for Program {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&program(self))
    }
}

impl fmt::Display for Stmt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        stmt(&mut out, 0, self);
        f.write_str(&hashed(&out))
    }
}
