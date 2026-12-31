//! How a Rust value crosses: a list of plain values, the same on both sides.
//! The code that takes a value apart and puts it together is printed twice,
//! once in Rust and once in Proverb.

#[derive(Clone, Debug, PartialEq)]
pub enum Form {
    Unit,
    /// The same type in both languages, and its C name.
    Scalar(&'static str, &'static str),
    Char,
    /// `f32` or `f64`, as its bits: the compiler can't compare one with a C header yet.
    Float(u8),
    /// `&str`, or `&[T]` for the element. With a key it is a value, `Str<k>`;
    /// without one it is how a parameter or a result is passed.
    Text {
        of: Option<Element>,
        key: Option<String>,
        exclusive: bool,
    },
    /// A value that stays Rust's, behind a pointer. `rust` is its Rust type.
    Own {
        name: String,
        keys: Vec<String>,
        rust: String,
    },
    /// A reference to such a value.
    Lent {
        name: String,
        keys: Vec<String>,
        rust: String,
        key: Option<String>,
        exclusive: bool,
    },
    /// `&u32`: the value is copied.
    Copied(Box<Form>),
    Option(Box<Form>),
    Result(Box<Form>, Box<Form>),
    Tuple(Vec<Form>),
    /// A struct or enum with nothing hidden and nothing to free, copied field by field.
    Mirror {
        name: String,
        rust: String,
        variants: Vec<Variant>,
        is_enum: bool,
    },
}

/// What a slice may hold: its name in both languages, and in C.
pub type Element = (&'static str, &'static str);

/// The type that Proverb code writes for a slice or text that is passed.
pub fn slice(of: Option<Element>) -> String {
    of.map_or("str".into(), |(t, _)| format!("[{t}]"))
}

/// The type of one that Rust lends, as a value.
pub fn lent(of: Option<Element>) -> String {
    match of {
        None => "Str".into(),
        Some(("u8", _)) => "Bytes".into(),
        Some((t, _)) => format!("Slice_{t}"),
    }
}

/// What the helpers for it are called.
pub fn helper(of: Option<Element>) -> &'static str {
    match of {
        None => "str",
        Some(("u8", _)) => "bytes",
        Some((t, _)) => t,
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub name: String,
    /// `None` for `V`, `Some(true)` for `V { a }`, `Some(false)` for `V(a)`
    pub named: Option<bool>,
    pub fields: Vec<(String, Form)>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Lang {
    Rust,
    Proverb,
}
use Lang::*;

/// One plain value of the wire.
#[derive(Clone, Copy, PartialEq)]
pub enum Wire {
    Scalar(&'static str, &'static str),
    /// an address of elements
    Slice(Element),
    /// an address of a Rust value
    Value,
}

impl Wire {
    pub fn rust(self) -> String {
        match self {
            Wire::Scalar(t, _) => t.into(),
            Wire::Slice((t, _)) => format!("*mut {t}"),
            Wire::Value => "*mut c_void".into(),
        }
    }
    pub fn proverb(self) -> String {
        match self {
            Wire::Scalar(t, _) => t.into(),
            Wire::Slice((t, _)) => format!("Ptr<{t}>"),
            Wire::Value => "Ptr<c_void>".into(),
        }
    }
    pub fn c(self) -> String {
        match self {
            Wire::Scalar(_, c) => c.into(),
            Wire::Slice((_, c)) => format!("{c} *"),
            Wire::Value => "void *".into(),
        }
    }
    /// What stands where there is no value. Proverb never looks at it.
    fn nothing(self, lang: Lang) -> String {
        match (self, lang) {
            (Wire::Scalar("bool", _), _) => "false".into(),
            (Wire::Scalar(..), _) => "0".into(),
            (Wire::Slice((t, _)), Rust) => format!("std::ptr::dangling_mut::<{t}>()"),
            (Wire::Value, Rust) => "std::ptr::dangling_mut::<u8>().cast()".into(),
            (Wire::Slice(of), Proverb) => format!("raw::no_{}()", helper(Some(of))),
            (Wire::Value, Proverb) => "raw::no_value()".into(),
        }
    }
}

const BOOL: Wire = Wire::Scalar("bool", "bool");
const TAG: Wire = Wire::Scalar("u32", "uint32_t");
const BYTE: Element = ("u8", "uint8_t");
const USIZE: Wire = Wire::Scalar("usize", "size_t");

impl Form {
    pub fn wires(&self) -> Vec<Wire> {
        match self {
            Form::Unit => vec![],
            Form::Scalar(t, c) => vec![Wire::Scalar(t, c)],
            Form::Char | Form::Float(32) => vec![TAG],
            Form::Float(_) => vec![Wire::Scalar("u64", "uint64_t")],
            Form::Text { of, .. } => vec![Wire::Slice(of.unwrap_or(BYTE)), USIZE],
            Form::Own { .. } | Form::Lent { .. } => vec![Wire::Value],
            Form::Copied(x) => x.wires(),
            Form::Option(x) => [vec![BOOL], x.wires()].concat(),
            Form::Result(x, y) => [vec![BOOL], x.wires(), y.wires()].concat(),
            Form::Tuple(xs) => xs.iter().flat_map(Form::wires).collect(),
            Form::Mirror {
                variants, is_enum, ..
            } => {
                let fields = variants
                    .iter()
                    .flat_map(|v| v.fields.iter().flat_map(|(_, f)| f.wires()));
                if *is_enum {
                    std::iter::once(TAG).chain(fields).collect()
                } else {
                    fields.collect()
                }
            }
        }
    }

    /// The type as Proverb code writes it, where it is a value.
    pub fn proverb(&self) -> String {
        match self {
            Form::Unit => "()".into(),
            Form::Scalar(t, _) => t.to_string(),
            Form::Char => "char".into(),
            Form::Float(n) => format!("f{n}"),
            Form::Text { of, key, .. } => {
                format!("{}<{}>", lent(*of), key.as_deref().unwrap_or("?"))
            }
            Form::Own { name, keys, .. } => applied(name, keys),
            Form::Lent {
                name,
                keys,
                key,
                exclusive,
                ..
            } => {
                let name = format!("{name}{}", if *exclusive { "Mut" } else { "Ref" });
                applied(
                    &name,
                    &[vec![key.clone().unwrap_or("?".into())], keys.clone()].concat(),
                )
            }
            Form::Copied(x) => x.proverb(),
            Form::Option(x) => format!("Option<{}>", x.proverb()),
            Form::Result(x, y) => format!("Result<{}, {}>", x.proverb(), y.proverb()),
            Form::Tuple(xs) => {
                format!(
                    "({})",
                    xs.iter().map(Form::proverb).collect::<Vec<_>>().join(", ")
                )
            }
            Form::Mirror { name, .. } => name.clone(),
        }
    }

    /// The keys that it names.
    pub fn keys(&self) -> Vec<String> {
        match self {
            Form::Text { key, .. } => key.iter().cloned().collect(),
            Form::Own { keys, .. } => keys.clone(),
            Form::Lent { keys, key, .. } => key.iter().chain(keys).cloned().collect(),
            Form::Option(x) => x.keys(),
            Form::Result(x, y) => [x.keys(), y.keys()].concat(),
            Form::Tuple(xs) => xs.iter().flat_map(Form::keys).collect(),
            _ => vec![],
        }
    }

    /// `value` as a list of plain values: an expression, a tuple unless it is one.
    pub fn lower(&self, lang: Lang, value: &str, n: &mut usize) -> String {
        match self {
            Form::Unit => format!("{{ let _: () = {value}; }}"),
            Form::Scalar(..) => value.into(),
            Form::Char if lang == Rust => format!("({value} as u32)"),
            Form::Char => format!("({value} as u32)"),
            Form::Float(_) => format!("{value}.to_bits()"),
            Form::Text { of, .. } => match lang {
                Rust => {
                    let x = fresh(n);
                    format!("{{ let {x} = {value}; ({x}.as_ptr().cast_mut(), {x}.len()) }}")
                }
                Proverb => {
                    let of = helper(*of);
                    format!("(raw::{of}_ptr(&{value}), {value}.len())")
                }
            },
            Form::Own { .. } => match lang {
                Rust => format!("Box::into_raw(Box::new({value})).cast::<c_void>()"),
                Proverb => format!("{value}.give_up()"),
            },
            Form::Lent {
                rust, exclusive, ..
            } => match lang {
                Rust if *exclusive => format!("({value} as *mut {rust}).cast::<c_void>()"),
                Rust => format!("({value} as *const {rust}).cast_mut().cast::<c_void>()"),
                Proverb => format!("{value}.raw"),
            },
            Form::Copied(x) if lang == Rust => x.lower(lang, &format!("(*{value})"), n),
            Form::Copied(x) => x.lower(lang, value, n),
            Form::Option(x) => {
                let v = fresh(n);
                let some = list(lang, "true", &[(x, v.clone(), true)], n);
                let none = list(lang, "false", &[(x, String::new(), false)], n);
                format!("match {value} {{ Some({v}) => {some}, None => {none} }}")
            }
            Form::Result(x, y) => {
                let v = fresh(n);
                let ok = list(
                    lang,
                    "true",
                    &[(x, v.clone(), true), (y, String::new(), false)],
                    n,
                );
                let err = list(
                    lang,
                    "false",
                    &[(x, String::new(), false), (y, v.clone(), true)],
                    n,
                );
                format!("match {value} {{ Ok({v}) => {ok}, Err({v}) => {err} }}")
            }
            Form::Tuple(xs) => {
                let names: Vec<_> = xs.iter().map(|_| fresh(n)).collect();
                let parts: Vec<_> = xs
                    .iter()
                    .zip(&names)
                    .map(|(x, v)| (x, v.clone(), true))
                    .collect();
                format!(
                    "{{ let ({}) = {value}; {} }}",
                    names.join(", "),
                    list(lang, "", &parts, n)
                )
            }
            Form::Mirror {
                name,
                rust,
                variants,
                is_enum,
            } => {
                let mut arms = Vec::new();
                for (i, v) in variants.iter().enumerate() {
                    let names: Vec<_> = v.fields.iter().map(|_| fresh(n)).collect();
                    let mut parts = Vec::new();
                    for (j, other) in variants.iter().enumerate() {
                        for (k, (_, f)) in other.fields.iter().enumerate() {
                            parts.push(if i == j {
                                (f, names[k].clone(), true)
                            } else {
                                (f, String::new(), false)
                            });
                        }
                    }
                    let tag = if *is_enum {
                        i.to_string()
                    } else {
                        String::new()
                    };
                    let of = if lang == Rust { rust } else { name };
                    arms.push(format!(
                        "{} => {}",
                        v.build(lang, of, *is_enum, &names),
                        list(lang, &tag, &parts, n)
                    ));
                }
                format!("match {value} {{ {} }}", arms.join(", "))
            }
        }
    }

    /// The value, from the names of its plain values.
    pub fn lift(&self, lang: Lang, w: &[String]) -> String {
        match self {
            Form::Unit => "()".into(),
            Form::Scalar(..) => w[0].clone(),
            Form::Char if lang == Rust => format!("char::from_u32({}).unwrap()", w[0]),
            Form::Char => format!("raw::to_char({})", w[0]),
            Form::Float(n) => format!("f{n}::from_bits({})", w[0]),
            Form::Text { of, key, exclusive } => match lang {
                Rust if *exclusive => format!("std::slice::from_raw_parts_mut({}, {})", w[0], w[1]),
                Rust => format!(
                    "super_{}({}, {})",
                    if of.is_some() { "slice" } else { "text" },
                    w[0],
                    w[1]
                ),
                Proverb if key.is_some() => {
                    format!("{} {{ ptr: {}, len: {} }}", lent(*of), w[0], w[1])
                }
                Proverb => format!("raw::{}_view({}, {})", helper(*of), w[0], w[1]),
            },
            Form::Own { name, rust, .. } => match lang {
                Rust => format!("*Box::from_raw({}.cast::<{rust}>())", w[0]),
                Proverb => format!("make_{name}({}, true)", w[0]),
            },
            Form::Lent {
                name,
                rust,
                exclusive,
                ..
            } => match lang {
                Rust if *exclusive => format!("&mut *{}.cast::<{rust}>()", w[0]),
                Rust => format!("&*{}.cast::<{rust}>()", w[0]),
                Proverb => {
                    let of = if *exclusive { "Mut" } else { "Ref" };
                    format!("{name}{of} {{ it: make_{name}({}, false) }}", w[0])
                }
            },
            Form::Copied(x) if lang == Rust => format!("&{{ {} }}", x.lift(lang, w)),
            Form::Copied(x) => x.lift(lang, w),
            Form::Option(x) => {
                format!(
                    "if {} {{ Some({}) }} else {{ None }}",
                    w[0],
                    x.lift(lang, &w[1..])
                )
            }
            Form::Result(x, y) => {
                let at = 1 + x.wires().len();
                format!(
                    "if {} {{ Ok({}) }} else {{ Err({}) }}",
                    w[0],
                    x.lift(lang, &w[1..at]),
                    y.lift(lang, &w[at..])
                )
            }
            Form::Tuple(xs) => {
                let mut rest = w;
                let mut out = Vec::new();
                for x in xs {
                    let (mine, next) = rest.split_at(x.wires().len());
                    out.push(x.lift(lang, mine));
                    rest = next;
                }
                format!("({})", out.join(", "))
            }
            Form::Mirror {
                name,
                rust,
                variants,
                is_enum,
            } => {
                let of = if lang == Rust { rust } else { name };
                let mut rest = if *is_enum { &w[1..] } else { w };
                let mut out = Vec::new();
                for (i, v) in variants.iter().enumerate() {
                    let mut fields = Vec::new();
                    for (_, f) in &v.fields {
                        let (mine, next) = rest.split_at(f.wires().len());
                        fields.push(f.lift(lang, mine));
                        rest = next;
                    }
                    let built = v.build(lang, of, *is_enum, &fields);
                    out.push(if i + 1 == variants.len() {
                        format!("{{ {built} }}")
                    } else {
                        format!("if {} == {i} {{ {built} }}", w[0])
                    });
                }
                if out.len() == 1 {
                    out.remove(0)
                } else {
                    out.join(" else ")
                }
            }
        }
    }
}

impl Variant {
    fn build(&self, lang: Lang, of: &str, is_enum: bool, values: &[String]) -> String {
        // `Range<usize> { .. }` is no pattern in Rust, and `Range { .. }` is
        let of = of.split('<').next().unwrap();
        let name = if is_enum {
            format!("{of}::{}", self.name)
        } else {
            of.to_string()
        };
        match self.named {
            None => name,
            // a variant's fields have no names in Proverb
            Some(true) if lang == Rust || !is_enum => {
                let fields: Vec<_> = self
                    .fields
                    .iter()
                    .zip(values)
                    .map(|((f, _), v)| format!("{f}: {v}"))
                    .collect();
                format!("{name} {{ {} }}", fields.join(", "))
            }
            Some(_) => format!("{name}({})", values.join(", ")),
        }
    }
}

/// Several values as one flat list, each present or not.
fn list(lang: Lang, first: &str, parts: &[(&Form, String, bool)], n: &mut usize) -> String {
    let mut before = String::new();
    let mut out: Vec<String> = (!first.is_empty())
        .then(|| first.to_string())
        .into_iter()
        .collect();
    for (form, value, present) in parts {
        let wires = form.wires();
        if !present {
            out.extend(wires.iter().map(|w| w.nothing(lang)));
            continue;
        }
        let lowered = form.lower(lang, value, n);
        let names: Vec<_> = wires.iter().map(|_| fresh(n)).collect();
        match names.len() {
            0 => before += &format!("{lowered}; "),
            1 => before += &format!("let {} = {lowered}; ", names[0]),
            _ => before += &format!("let ({}) = {lowered}; ", names.join(", ")),
        }
        out.extend(names);
    }
    let all = if out.len() == 1 {
        out.remove(0)
    } else {
        format!("({})", out.join(", "))
    };
    if before.is_empty() {
        all
    } else {
        format!("{{ {before}{all} }}")
    }
}

pub fn fresh(n: &mut usize) -> String {
    *n += 1;
    format!("v{n}")
}

pub fn applied(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        name.into()
    } else {
        format!("{name}<{}>", args.join(", "))
    }
}
