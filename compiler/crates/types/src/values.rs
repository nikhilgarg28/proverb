//! Arguments for const parameters of other types than `usize`
//! (`types.param.const`): the value that one stands for, as a type holds it
//! (`Kind::Value`). Equal values are one type (`types.arg.const.same`).

use crate::arithmetic;
use crate::codes;
use crate::constants::{self, ConstCx, ConstValue};
use crate::count::{NoCount, computed, is_const, sole};
use crate::items::{Generic, GenericKind, last_segment};
use crate::ty::{Form, IntTy, Kind, List, Std, Store, Ty, View};
use proverb_resolve::{Def, FileId, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use proverb_typed as t;

/// The const parameter of `scope` that the argument `n` is, `N` or `{ N }`,
/// by its position.
pub(crate) fn parameter(
    cx: ConstCx<'_, '_>,
    scope: &[Generic],
    file: FileId,
    n: Node<'_>,
) -> Option<usize> {
    let only = sole(n);
    if !matches!(only.kind(), K::PathType | K::PathExpr) {
        return None;
    }
    let Def::Local(l) = cx.reader.def(file, last_segment(only)?.index())? else {
        return None;
    };
    scope
        .iter()
        .position(|g| g.decl == l.decl && g.kind == GenericKind::Const)
}

/// Read the argument `n` of `file` for a const parameter of the type `of`:
/// the constant expression that it is, worked out (`types.arg.const`).
pub(crate) fn read<S: Store>(
    cx: ConstCx<'_, '_>,
    store: &mut S,
    file: FileId,
    n: Node<'_>,
    of: Ty,
) -> Result<Ty, NoCount> {
    let n = sole(n);
    let wrong = |d| NoCount::Wrong(Box::new(d));
    if n.kind().is_type_node() && !matches!(n.kind(), K::PathType) {
        return Err(not_a_value(cx, file, n));
    }
    if let Some((name, at)) = names_parameter(cx, file, n) {
        return Err(computed(name, at));
    }
    let (value, found) = constants::const_argument(cx, store.view(), (file, n), of)
        .map_err(|e| cx.why(file, n, e))?;
    let mismatch = |store: &S, found: String| {
        let want = crate::show_in(cx.reader, store, &[], of);
        wrong(Diagnostic::new(
            codes::MISMATCH,
            format!("expected `{want}`, found {found}"),
            n.span(),
            format!("this is {found}"),
        ))
    };
    if let Some(found) = found {
        return Err(mismatch(store, found));
    }
    match hold(cx, store, &value, of) {
        Ok(ty) => Ok(ty),
        Err(Misfit::Range(value, int)) => {
            let why = match value < 0 && !int.signed() {
                true => arithmetic::Stop::LessThanZero,
                false => arithmetic::Stop::OutOfRange,
            };
            let written = value.to_string();
            let d = arithmetic::no_value(&written, n.span(), int, cx.target, why);
            Err(wrong(d))
        }
        Err(Misfit::Kind(found, part)) if part == of => Err(mismatch(store, found)),
        Err(Misfit::Kind(found, part)) => {
            let part = crate::show_in(cx.reader, &*store, &[], part);
            Err(wrong(Diagnostic::new(
                codes::MISMATCH,
                format!("expected `{part}`, found {found}"),
                n.span(),
                format!("this holds {found} where a `{part}` is needed"),
            )))
        }
        Err(Misfit::Open) => Err(NoCount::Open),
    }
}

/// A const parameter that the argument `n` computes with, and where.
fn names_parameter<'a>(
    cx: ConstCx<'a, '_>,
    file: FileId,
    n: Node<'a>,
) -> Option<(&'a str, Node<'a>)> {
    if matches!(n.kind(), K::PathExpr | K::PathType)
        && let Some(last) = last_segment(n)
        && let Some(Def::Local(l)) = cx.reader.def(file, last.index())
        && l.kind == LocalKind::Generic
        && is_const(cx.reader, file, l.decl)
    {
        return Some((last.text(cx.reader.text(file)), n));
    }
    n.children().find_map(|c| names_parameter(cx, file, c))
}

/// What `value` is, where no value of the type `of` is written.
fn misfit(value: &ConstValue, of: Ty) -> Misfit {
    let count = |n: usize, one: &str| match n {
        1 => format!("1 {one}"),
        n => format!("{n} {one}s"),
    };
    Misfit::Kind(
        match value {
            ConstValue::Int(_) => "an integer".into(),
            ConstValue::Char(_) => "a `char`".into(),
            ConstValue::Bool(_) => "a `bool`".into(),
            ConstValue::Tuple(parts) => format!("a tuple of {}", count(parts.len(), "value")),
            ConstValue::Array(parts) => format!("an array of {}", count(parts.len(), "element")),
            ConstValue::Repeat(_, Some(n)) => {
                format!("an array of {}", count(*n as usize, "element"))
            }
            ConstValue::Repeat(_, None) => "an array".into(),
            ConstValue::Text(_) => "a `str`".into(),
            ConstValue::Proof => "a proof".into(),
            ConstValue::Placed(..) | ConstValue::Static(..) => "a `Static`".into(),
            ConstValue::Struct(_) | ConstValue::Variant(..) => return Misfit::Open,
        },
        of,
    )
}

fn not_a_value(cx: ConstCx<'_, '_>, file: FileId, n: Node<'_>) -> NoCount {
    let written = n.text(cx.reader.text(file));
    NoCount::Wrong(Box::new(
        Diagnostic::new(
            codes::NOT_A_VALUE,
            format!("`{written}` is a type, where a value is needed"),
            n.span(),
            "not a value",
        )
        .help("write a value, a constant or the name of a const parameter"),
    ))
}

/// Why a value is none of a type.
enum Misfit {
    /// a number out of the range of its integer type
    Range(i128, IntTy),
    /// it is one of another type than this
    Kind(String, Ty),
    /// This compiler does not hold values of the type yet.
    Open,
}

/// The argument that `value` is for a parameter of the type `of`.
fn hold<S: Store>(
    cx: ConstCx<'_, '_>,
    store: &mut S,
    value: &ConstValue,
    of: Ty,
) -> Result<Ty, Misfit> {
    let scalar = |store: &mut S, bits: u128| {
        let halves = [bits as u64, (bits >> 64) as u64].map(|n| store.mk(Kind::Numeral(n)));
        (Form::Scalar, store.mk_list(&halves))
    };
    let (form, parts) = match (value, store.kind(of)) {
        (ConstValue::Int(v), Kind::Int(int)) => {
            let fits = int.fits_literal(v.unsigned_abs(), *v < 0, cx.target);
            if !fits {
                return Err(Misfit::Range(*v, int));
            }
            scalar(store, *v as u128)
        }
        (ConstValue::Bool(b), Kind::Bool) => scalar(store, u128::from(*b)),
        (ConstValue::Char(c), Kind::Char) => scalar(store, u128::from(u32::from(*c))),
        (ConstValue::Text(text), Kind::Str) => {
            let bytes: Vec<Ty> = text
                .bytes()
                .map(|b| store.mk(Kind::Numeral(b.into())))
                .collect();
            (Form::Text, store.mk_list(&bytes))
        }
        (ConstValue::Tuple(values), Kind::Tuple(types)) if values.len() == store.len(types) => {
            let mut parts = Vec::with_capacity(values.len());
            for (i, value) in values.iter().enumerate() {
                let of = store.at(types, i);
                parts.push(hold(cx, store, value, of)?);
            }
            (Form::Parts, store.mk_list(&parts))
        }
        (ConstValue::Array(values), Kind::Array(elem, count)) => {
            if store.kind(count).number() != Some(values.len() as u64) {
                return Err(misfit(value, of));
            }
            let mut parts = Vec::with_capacity(values.len());
            for value in values {
                parts.push(hold(cx, store, value, elem)?);
            }
            array(store, &parts)
        }
        (ConstValue::Repeat(part, written), Kind::Array(elem, count)) => {
            let count = store.kind(count).number();
            if written.zip(count).is_some_and(|(a, b)| a != b) {
                return Err(misfit(value, of));
            }
            let part = hold(cx, store, part, elem)?;
            match count {
                Some(0) => array(store, &[]),
                Some(_) => array(store, &[part]),
                None => return Err(Misfit::Open),
            }
        }
        (ConstValue::Placed(_, len) | ConstValue::Static(_, len), Kind::Std(Std::Static, l)) => {
            let mut target = store.at(l, 0);
            if let (Kind::Slice(elem), Some(len)) = (store.kind(target), len) {
                let count = store.mk(Kind::Numeral(*len));
                target = store.mk(Kind::Array(elem, count));
            }
            // a handle holds its content and names no static
            // (`core.syntax.const.arg`)
            let content = match value {
                ConstValue::Placed(value, _) => hold(cx, store, value, target)?,
                ConstValue::Static(id, _) => {
                    let value = constants::item(cx, *id).map_err(|_| Misfit::Open)?;
                    hold(cx, store, &value, target)?
                }
                _ => return Err(Misfit::Open),
            };
            (Form::Handle, store.mk_list(&[content]))
        }
        (_, Kind::Adt(..) | Kind::Unknown | Kind::Error) => return Err(Misfit::Open),
        _ => return Err(misfit(value, of)),
    };
    Ok(store.mk(Kind::Value(of, form, parts)))
}

/// An array of these elements. One whose elements are all the same is the
/// repeated value (`core.check.const.arg`).
fn array<S: Store>(store: &mut S, parts: &[Ty]) -> (Form, List) {
    match parts {
        [first, rest @ ..] if rest.iter().all(|p| p == first) => {
            (Form::Repeated, store.mk_list(&[*first]))
        }
        _ => (Form::Parts, store.mk_list(parts)),
    }
}

/// The bits of a scalar with these parts.
pub(crate) fn bits(types: View<'_>, parts: List) -> u128 {
    let half = |i| {
        types
            .kind(types.list(parts)[i])
            .number()
            .map_or(0, u128::from)
    };
    half(0) | half(1) << 64
}

/// The text of these bytes.
pub(crate) fn text(types: View<'_>, parts: List) -> String {
    let byte = |i| types.kind(types.list(parts)[i]).number().unwrap_or(0) as u8;
    String::from_utf8_lossy(&(0..types.list(parts).len()).map(byte).collect::<Vec<_>>())
        .into_owned()
}

/// The value as the typed tree has it.
pub fn data(types: View<'_>, of: Ty, form: Form, parts: List) -> t::Data {
    let part = |i| match types.kind(types.list(parts)[i]) {
        Kind::Value(of, form, parts) => data(types, of, form, parts),
        _ => unreachable!("a part of a value is a value"),
    };
    let all = || (0..types.list(parts).len()).map(part).collect();
    match (form, types.kind(of)) {
        (Form::Scalar, Kind::Bool) => t::Data::Bool(bits(types, parts) != 0),
        (Form::Scalar, Kind::Char) => t::Data::Char(bits(types, parts) as u32),
        (Form::Scalar, _) => t::Data::Int(show(types, of, form, parts)),
        (Form::Text, _) => t::Data::Str(text(types, parts)),
        (Form::Repeated, _) => t::Data::Repeated(Box::new(part(0))),
        (Form::Parts, Kind::Tuple(_)) => t::Data::Tuple(all()),
        (Form::Parts, _) => t::Data::Array(all()),
        (Form::Handle, Kind::Std(_, l)) => {
            let to = Box::new(part(0));
            let slice = matches!(types.kind(types.list(l)[0]), Kind::Slice(_));
            match types.kind(types.list(parts)[0]) {
                Kind::Value(of, ..)
                    if slice
                        && let Kind::Array(_, count) = types.kind(of)
                        && let Some(len) = types.kind(count).number() =>
                {
                    t::Data::Slice { len, data: to }
                }
                _ => t::Data::Handle(to),
            }
        }
        (Form::Handle, _) => t::Data::Handle(Box::new(part(0))),
    }
}

/// The value as the source writes it.
pub(crate) fn show(types: View<'_>, of: Ty, form: Form, parts: List) -> String {
    let part = |i| match types.kind(types.list(parts)[i]) {
        Kind::Value(of, form, parts) => show(types, of, form, parts),
        _ => "_".to_string(),
    };
    let all = || {
        let parts: Vec<_> = (0..types.list(parts).len()).map(part).collect();
        parts.join(", ")
    };
    match (form, types.kind(of)) {
        (Form::Scalar, Kind::Bool) => (bits(types, parts) != 0).to_string(),
        (Form::Scalar, Kind::Char) => {
            let c =
                char::from_u32(bits(types, parts) as u32).unwrap_or(char::REPLACEMENT_CHARACTER);
            format!("{c:?}")
        }
        (Form::Scalar, Kind::Int(int)) if int.signed() => (bits(types, parts) as i128).to_string(),
        (Form::Scalar, _) => bits(types, parts).to_string(),
        (Form::Text, _) => format!("{:?}", text(types, parts)),
        (Form::Handle, _) => part(0),
        (Form::Repeated, Kind::Array(_, count)) => {
            let count = types.kind(count).number().unwrap_or(0);
            format!("[{}; {count}]", part(0))
        }
        (Form::Parts, Kind::Tuple(_)) if types.list(parts).len() == 1 => format!("({},)", all()),
        (Form::Parts, Kind::Tuple(_)) => format!("({})", all()),
        (Form::Parts | Form::Repeated, _) => format!("[{}]", all()),
    }
}
