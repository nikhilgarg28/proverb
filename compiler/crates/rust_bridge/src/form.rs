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
    /// `i128` or `u128`, as its two halves, the low one first.
    Wide(&'static str),
    /// `!`: no value of it ever crosses.
    Never,
    /// An array: for each plain value of an element, one array of these.
    Array(Box<Form>, u64),
    /// `&str`, or `&[T]` for the element. With a key it is a value, `Str<k>`;
    /// without one it is how a parameter or a result is passed.
    Text {
        of: Option<Element>,
        key: Option<String>,
        exclusive: bool,
    },
    /// A value of a Rust type, which lies in place in Proverb too. `rust` is its
    /// Rust type.
    Own {
        name: String,
        keys: Vec<String>,
        rust: String,
        room: Room,
    },
    /// A reference to such a value.
    Lent {
        name: String,
        keys: Vec<String>,
        rust: String,
        room: Room,
        key: Option<String>,
        exclusive: bool,
    },
    /// A value of a type that has type parameters, or is one, and which both
    /// languages write with the same bytes (`rust.generic.bytes`). It crosses by
    /// the address of its place, and so does the function.
    Whole {
        proverb: String,
        rust: String,
        keys: Vec<String>,
    },
    /// A reference to one, or to a slice of them.
    WholeRef {
        proverb: String,
        rust: String,
        keys: Vec<String>,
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
        copy: bool,
    },
}

/// A type without its arguments, as a value of it is written.
fn path(name: &str) -> &str {
    name.split('<').next().unwrap()
}

/// The size and alignment of a Rust type, as rustc lays it out.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Room {
    pub size: u64,
    pub align: u64,
}

impl Room {
    /// The integers that fill it, by their alignment: their type in both
    /// languages and in C, and how many.
    pub fn words(self) -> (Element, u64) {
        let of = match self.align {
            1 => BYTE,
            2 => ("u16", "uint16_t"),
            4 => ("u32", "uint32_t"),
            _ => ("u64", "uint64_t"),
        };
        (of, self.size / self.align.min(8))
    }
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
#[derive(Clone, PartialEq)]
pub enum Wire {
    Scalar(&'static str, &'static str),
    /// a struct that holds an array, since C passes no array by value
    Many(Box<Wire>, u64),
    /// the bytes of a value of a Rust type, by the type's name
    Bytes(String, Room),
    /// an address of elements
    Slice(Element),
    /// an address of a Rust value
    Value,
    /// a value that lies the same in both, by its type in Proverb and in Rust
    Whole(String, String),
}

/// For a type parameter, or a type that belongs to one as `<S as Serializer>::Ok`,
/// the type parameter that says how its values cross: as they are, or as the
/// record of a type that Rust chose (`rust.generic.picked`).
pub fn mode(rust: &str) -> Option<String> {
    let inner = rust.trim_start_matches('<');
    let end = inner.find(|c: char| !(c == '_' || c.is_alphanumeric()));
    let (name, rest) = inner.split_at(end.unwrap_or(inner.len()));
    let own = match inner.len() == rust.len() {
        true => rest.is_empty(),
        false => rest.starts_with(" as "),
    };
    (own && !name.is_empty()).then(|| format!("M_{name}"))
}

impl Wire {
    /// What the struct of an array is called.
    fn many(&self) -> String {
        match self {
            Wire::Many(w, n) => format!("Many_{}_{n}", w.many()),
            w => w.rust(),
        }
    }
    pub fn rust(&self) -> String {
        match self {
            Wire::Scalar(t, _) => (*t).into(),
            Wire::Many(..) => self.many(),
            Wire::Bytes(name, _) => format!("Bytes_{name}"),
            Wire::Slice((t, _)) => format!("*mut {t}"),
            Wire::Value => "*mut c_void".into(),
            Wire::Whole(_, t) => match mode(t) {
                Some(m) => format!("MaybeUninit<<{m} as Mode>::Of<{t}>>"),
                None => format!("MaybeUninit<{t}>"),
            },
        }
    }
    pub fn proverb(&self) -> String {
        match self {
            Wire::Scalar(t, _) => (*t).into(),
            Wire::Many(..) | Wire::Bytes(..) => self.many(),
            Wire::Slice((t, _)) => format!("Ptr<{t}>"),
            Wire::Value => "Ptr<c_void>".into(),
            Wire::Whole(t, _) => t.clone(),
        }
    }
    pub fn c(&self) -> String {
        match self {
            Wire::Scalar(_, c) => (*c).into(),
            Wire::Many(..) | Wire::Bytes(..) => format!("struct {}", self.many()),
            Wire::Slice((_, c)) => format!("{c} *"),
            Wire::Value => "void *".into(),
            Wire::Whole(..) => unreachable!("its function has no C prototype"),
        }
    }
    /// What stands where there is no value. Proverb never looks at it.
    fn nothing(&self, lang: Lang) -> String {
        match (self, lang) {
            (Wire::Scalar("bool", _), _) => "false".into(),
            (Wire::Scalar(..), _) => "0".into(),
            (Wire::Many(w, n), _) => self.hold(lang, &format!("[{}; {n}]", w.nothing(lang))),
            (Wire::Bytes(..), Rust) => "absent()".into(),
            (Wire::Bytes(_, room), Proverb) => self.hold(lang, &format!("[0; {}]", room.words().1)),
            (Wire::Slice((t, _)), Rust) => format!("std::ptr::dangling_mut::<{t}>()"),
            (Wire::Value, Rust) => "std::ptr::dangling_mut::<u8>().cast()".into(),
            (Wire::Slice(of), Proverb) => format!("raw::no_{}()", helper(Some(*of))),
            (Wire::Value, Proverb) => "raw::no_value()".into(),
            (Wire::Whole(..), Rust) => "MaybeUninit::uninit()".into(),
            (Wire::Whole(t, _), Proverb) => format!("generic::nothing<{t}>()"),
        }
    }
    /// The struct around an array.
    fn hold(&self, lang: Lang, array: &str) -> String {
        let of = if lang == Rust { "" } else { "raw::" };
        format!("{of}{} {{ v: {array} }}", self.many())
    }
}

const BOOL: Wire = Wire::Scalar("bool", "bool");
const TAG: Wire = Wire::Scalar("u32", "uint32_t");
const HALF: Wire = Wire::Scalar("u64", "uint64_t");
const BYTE: Element = ("u8", "uint8_t");
const USIZE: Wire = Wire::Scalar("usize", "size_t");

impl Form {
    pub fn wires(&self) -> Vec<Wire> {
        match self {
            Form::Unit => vec![],
            Form::Scalar(t, c) => vec![Wire::Scalar(t, c)],
            Form::Char | Form::Float(32) => vec![TAG],
            Form::Float(_) => vec![HALF],
            Form::Wide(_) => vec![HALF, HALF],
            Form::Never | Form::Array(_, 0) => vec![],
            Form::Array(x, n) => {
                let of = x.wires().into_iter();
                of.map(|w| Wire::Many(Box::new(w), *n)).collect()
            }
            Form::Text { of, .. } => vec![Wire::Slice(of.unwrap_or(BYTE)), USIZE],
            Form::Own { room, .. } if room.size == 0 => vec![],
            Form::Own { name, room, .. } => vec![Wire::Bytes(name.clone(), *room)],
            Form::Lent { .. } => vec![Wire::Value],
            Form::Whole { rust, .. } | Form::WholeRef { rust, .. } => {
                let rust = viewed(rust).unwrap_or_else(|| rust.clone());
                vec![Wire::Whole(self.proverb(), rust)]
            }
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
            Form::Wide(t) => t.to_string(),
            Form::Never => "!".into(),
            Form::Array(x, n) => format!("[{}; {n}]", x.proverb()),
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
                let by = if *exclusive { "RefMut" } else { "Ref" };
                let key = key.as_deref().unwrap_or("?");
                format!("{by}<{key}, {}>", applied(name, keys))
            }
            Form::Whole { proverb, .. } => proverb.clone(),
            Form::WholeRef {
                proverb,
                key,
                exclusive,
                ..
            } => {
                let by = if *exclusive { "RefMut" } else { "Ref" };
                format!("{by}<{}, {proverb}>", key.as_deref().unwrap_or("?"))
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
            Form::Own { keys, .. } | Form::Whole { keys, .. } => keys.clone(),
            Form::Lent { keys, key, .. } | Form::WholeRef { keys, key, .. } => {
                key.iter().chain(keys).cloned().collect()
            }
            Form::Option(x) => x.keys(),
            Form::Result(x, y) => [x.keys(), y.keys()].concat(),
            Form::Tuple(xs) => xs.iter().flat_map(Form::keys).collect(),
            _ => vec![],
        }
    }

    /// Whether the type is `Copy` in Proverb.
    fn copies(&self) -> bool {
        match self {
            Form::Mirror { copy, .. } => *copy,
            Form::Array(x, _) => x.copies(),
            _ => true,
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
            Form::Wide(_) => {
                let x = fresh(n);
                match lang {
                    Rust => {
                        format!("{{ let {x} = {value} as u128; ({x} as u64, ({x} >> 64) as u64) }}")
                    }
                    Proverb => format!(
                        "{{ let {x} = u128::truncate({value}); (u64::truncate({x}), u64::truncate({x} >> 64)) }}"
                    ),
                }
            }
            Form::Never => value.into(),
            Form::Array(x, len) => lower_array(lang, x, *len, &self.wires(), value, n),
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
            Form::Own { name, room, .. } => match lang {
                Rust if room.size == 0 => format!("std::mem::forget({value})"),
                Rust => format!("to_bytes::<_, Bytes_{name}>({value})"),
                // one without bytes has no destructor
                Proverb if room.size == 0 => format!("{{ let _gone = {value}; }}"),
                Proverb => format!("raw::rs_{name}_bytes({value})"),
            },
            Form::Lent {
                name,
                rust,
                key,
                exclusive,
                ..
            } => match lang {
                Rust if *exclusive => format!("({value} as *mut {rust}).cast::<c_void>()"),
                Rust => format!("({value} as *const {rust}).cast_mut().cast::<c_void>()"),
                // the `Ref` itself, if it has a lifetime of its own
                Proverb if key.is_some() => format!("raw::rs_{name}_at(&{value}.*)"),
                Proverb => format!("raw::rs_{name}_at(&{value})"),
            },
            Form::WholeRef {
                rust, exclusive, ..
            } if lang == Rust && viewed(rust).is_some() => {
                let by = if *exclusive { "of_mut" } else { "of" };
                format!("MaybeUninit::new(View::{by}({value}))")
            }
            Form::Whole { rust, .. } if lang == Rust && mode(rust).is_some() => {
                format!("MaybeUninit::new({}::put({value}))", mode(rust).unwrap())
            }
            Form::Whole { .. } | Form::WholeRef { .. } => match lang {
                Rust => format!("MaybeUninit::new({value})"),
                Proverb => value.into(),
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
                ..
            } => {
                // Rust reads it in place, since it may be lent and not `Copy`
                let mut variants = variants.clone();
                if lang == Rust {
                    for (_, f) in variants.iter_mut().flat_map(|v| &mut v.fields) {
                        *f = Form::Copied(Box::new(f.clone()));
                    }
                }
                let by = if lang == Rust { "&" } else { "" };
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
                    let of = if lang == Rust { rust } else { path(name) };
                    arms.push(format!(
                        "{} => {}",
                        v.build(lang, of, *is_enum, &names),
                        list(lang, &tag, &parts, n)
                    ));
                }
                format!("match {by}{value} {{ {} }}", arms.join(", "))
            }
        }
    }

    /// Statements that let go of what stands where there is no value. Only for
    /// Proverb, which drops a value of an unknown type otherwise.
    fn forget(&self, lang: Lang, w: &[String]) -> String {
        if lang == Rust {
            return String::new();
        }
        let wires = self.wires();
        let whole = wires.iter().zip(w);
        whole
            .filter(|(wire, _)| matches!(wire, Wire::Whole(..)))
            .map(|(wire, x)| format!("generic::forget<{}>({x}); ", wire.proverb()))
            .collect()
    }

    /// Whether the function that has it crosses by addresses.
    pub fn whole(&self) -> bool {
        self.wires().iter().any(|w| matches!(w, Wire::Whole(..)))
    }

    /// The value, from the names of its plain values.
    pub fn lift(&self, lang: Lang, w: &[String]) -> String {
        match self {
            Form::Unit => "()".into(),
            Form::Scalar(..) => w[0].clone(),
            Form::Char if lang == Rust => format!("char::from_u32({}).unwrap()", w[0]),
            Form::Char => format!("raw::to_char({})", w[0]),
            Form::Float(n) => format!("f{n}::from_bits({})", w[0]),
            Form::Wide(t) => {
                let whole = format!("((({} as u128) << 64) | ({} as u128))", w[1], w[0]);
                match lang {
                    Rust => format!("({whole} as {t})"),
                    Proverb if *t == "u128" => whole,
                    Proverb => format!("{t}::truncate({whole})"),
                }
            }
            Form::Never => match lang {
                Rust => "no_value_of_never()".into(),
                Proverb => "raw::no_value_of_never()".into(),
            },
            Form::Array(x, len) => lift_array(lang, x, *len, w),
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
            Form::Own {
                name, rust, room, ..
            } => match lang {
                Rust if room.size == 0 => format!("from_bytes::<{rust}, [u8; 0]>([])"),
                Rust => format!("from_bytes::<{rust}, _>({})", w[0]),
                Proverb if room.size == 0 => format!("make_{name}([])"),
                Proverb => format!("make_{name}({})", w[0]),
            },
            Form::Lent {
                name,
                rust,
                exclusive,
                keys,
                key,
                ..
            } => match lang {
                Rust if *exclusive => format!("&mut *{}.cast::<{rust}>()", w[0]),
                Rust => format!("&*{}.cast::<{rust}>()", w[0]),
                Proverb => {
                    let by = if *exclusive { "mut" } else { "ref" };
                    let keys = [key.iter().cloned().collect(), keys.clone()].concat();
                    format!(
                        "raw::{}({})",
                        applied(&format!("rs_{name}_{by}"), &keys),
                        w[0]
                    )
                }
            },
            Form::WholeRef {
                rust, exclusive, ..
            } if lang == Rust && viewed(rust).is_some() => {
                let by = if *exclusive { "get_mut" } else { "get" };
                format!("{}.assume_init().{by}()", w[0])
            }
            Form::Whole { rust, .. } if lang == Rust && mode(rust).is_some() => {
                format!(
                    "{}::take::<{rust}>({}.assume_init())",
                    mode(rust).unwrap(),
                    w[0]
                )
            }
            Form::Whole { .. } | Form::WholeRef { .. } => match lang {
                Rust => format!("{}.assume_init()", w[0]),
                Proverb => w[0].clone(),
            },
            Form::Copied(x) if lang == Rust => format!("&{{ {} }}", x.lift(lang, w)),
            Form::Copied(x) => x.lift(lang, w),
            Form::Option(x) => {
                format!(
                    "if {} {{ Some({}) }} else {{ {}None }}",
                    w[0],
                    x.lift(lang, &w[1..]),
                    x.forget(lang, &w[1..])
                )
            }
            Form::Result(x, y) => {
                let at = 1 + x.wires().len();
                format!(
                    "if {} {{ {}Ok({}) }} else {{ {}Err({}) }}",
                    w[0],
                    y.forget(lang, &w[at..]),
                    x.lift(lang, &w[1..at]),
                    x.forget(lang, &w[1..at]),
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
                ..
            } => {
                let of = if lang == Rust { rust } else { path(name) };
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

fn lower_array(
    lang: Lang,
    of: &Form,
    len: u64,
    wires: &[Wire],
    value: &str,
    n: &mut usize,
) -> String {
    if wires.is_empty() {
        return format!("{{ let _ = {value}; }}");
    }
    if let Form::Scalar(..) = of {
        return wires[0].hold(lang, value);
    }
    let (i, x) = (fresh(n), fresh(n));
    let arrays: Vec<_> = wires.iter().map(|_| fresh(n)).collect();
    let mut made = String::new();
    for (w, a) in wires.iter().zip(&arrays) {
        let Wire::Many(w, _) = w else { unreachable!() };
        made += &format!("let mut {a} = [{}; {len}]; ", w.nothing(lang));
    }
    let parts: Vec<_> = wires.iter().map(|_| fresh(n)).collect();
    let (open, item) = match lang {
        Rust => (
            format!("for ({i}, {x}) in {value}.into_iter().enumerate()"),
            x,
        ),
        // read in place, since an element may not be `Copy`
        Proverb => {
            let by = if matches!(of, Form::Mirror { .. }) {
                "&"
            } else {
                ""
            };
            (
                format!("for {i} in 0..{len}usize"),
                format!("{by}{value}[{i}]"),
            )
        }
    };
    let lowered = of.lower(lang, &item, n);
    let bound = match &parts[..] {
        [one] => one.clone(),
        _ => format!("({})", parts.join(", ")),
    };
    let set: String = arrays
        .iter()
        .zip(&parts)
        .map(|(a, p)| format!("{a}[{i}] = {p}; "))
        .collect();
    let held: Vec<_> = wires
        .iter()
        .zip(&arrays)
        .map(|(w, a)| w.hold(lang, a))
        .collect();
    let held = match &held[..] {
        [one] => one.clone(),
        _ => format!("({})", held.join(", ")),
    };
    format!("{{ {made}{open} {{ let {bound} = {lowered}; {set}}} {held} }}")
}

fn lift_array(lang: Lang, of: &Form, len: u64, w: &[String]) -> String {
    if let (Form::Scalar(..), [w]) = (of, w) {
        return format!("{w}.v");
    }
    if len == 0 {
        return "[]".into();
    }
    // an array inside has an index of its own
    let mut depth = 0;
    let mut inner = of;
    while let Form::Array(x, _) = inner {
        depth += 1;
        inner = x;
    }
    let at = |i: &str| -> Vec<String> { w.iter().map(|w| format!("{w}.v[{i}]")).collect() };
    let i = format!("i{depth}");
    match lang {
        Rust => format!(
            "std::array::from_fn::<_, {len}, _>(|{i}| {})",
            of.lift(lang, &at(&i))
        ),
        // what isn't `Copy` can't be repeated first
        Proverb if !of.copies() => {
            let all: Vec<_> = (0..len)
                .map(|i| of.lift(lang, &at(&i.to_string())))
                .collect();
            format!("[{}]", all.join(", "))
        }
        Proverb => format!(
            "{{ let first{depth}: {} = {}; let mut all{depth} = [first{depth}; {len}]; for {i} in 1..{len}usize {{ all{depth}[{i}] = {}; }} all{depth} }}",
            of.proverb(),
            of.lift(lang, &at("0")),
            of.lift(lang, &at(&i))
        ),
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
        let mut value = value.clone();
        if let (Form::Text { key: Some(_), .. }, Lang::Proverb) = (form, lang) {
            value += ".get()";
        }
        let lowered = form.lower(lang, &value, n);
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

/// How a reference to a slice crosses: where the slice is, and its length.
/// Rust doesn't say in which order its own reference has them.
pub fn viewed(rust: &str) -> Option<String> {
    let of = rust.strip_prefix("&'static ")?;
    let of = of.strip_prefix("mut ").unwrap_or(of);
    let of = of.strip_prefix('[')?.strip_suffix(']')?;
    // an array has a length behind its type
    let mut depth = 0;
    for c in of.chars() {
        match c {
            '[' | '(' | '<' => depth += 1,
            ']' | ')' | '>' => depth -= 1,
            ';' if depth == 0 => return None,
            _ => {}
        }
    }
    Some(format!("View<{of}>"))
}

pub fn applied(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        name.into()
    } else {
        format!("{name}<{}>", args.join(", "))
    }
}
