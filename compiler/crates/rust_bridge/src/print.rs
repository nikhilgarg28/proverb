//! The two sides of the bridge: `shim.rs` in Rust, and a Proverb package.
use crate::facts::{Arg, Callback, Facts, Function, Handle, Method};
use crate::form::{Element, Form, Lang, Wire, applied, fresh, helper, lent, slice};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Default)]
struct Out {
    rust: String,
    /// The C structs that the functions of the header pass.
    structs: String,
    header: String,
    imports: String,
    api: String,
    traits: BTreeMap<String, String>,
    arrays: BTreeSet<String>,
    count: usize,
}

/// `shim.rs`, and the files of the Proverb package by path.
pub fn print(facts: &Facts) -> (String, BTreeMap<String, String>) {
    let mut out = Out {
        rust: RUST.into(),
        structs: HEADER.into(),
        ..Out::default()
    };
    // before the functions, whose structs hold them
    out.slices(facts);
    for f in &facts.functions {
        let text = out.function(f, None);
        out.api += &text;
    }
    for h in &facts.handles {
        out.value(h);
    }
    for (form, functions, copy) in &facts.mirrors {
        let Form::Mirror {
            name,
            variants,
            is_enum,
            ..
        } = form
        else {
            continue;
        };
        let bodies: Vec<_> = variants
            .iter()
            .map(|v| {
                let open = if *is_enum { "" } else { "pub " };
                let fields: Vec<_> = v
                    .fields
                    .iter()
                    .map(|(n, f)| match v.named {
                        Some(true) if !is_enum => format!("{open}{n}: {}", f.proverb()),
                        _ => format!("{open}{}", f.proverb()),
                    })
                    .collect();
                match (v.named, is_enum) {
                    (None, _) => v.name.clone(),
                    (Some(_), true) => format!("{}({})", v.name, fields.join(", ")),
                    (Some(true), false) => format!("{{ {} }}", fields.join(", ")),
                    (Some(false), false) => format!("({});", fields.join(", ")),
                }
            })
            .collect();
        let copy = if *copy { "#[derive(Copy)]\n" } else { "" };
        let _ = if *is_enum {
            writeln!(
                out.api,
                "\n{copy}pub enum {name} {{ {} }}",
                bodies.join(", ")
            )
        } else {
            writeln!(out.api, "\n{copy}pub struct {name} {}", bodies[0])
        };
        let methods: String = functions
            .iter()
            .map(|f| out.function(f, Some((name, &[]))))
            .collect();
        if !methods.is_empty() {
            let _ = writeln!(out.api, "impl {name} {{\n{methods}}}");
        }
    }
    // a trait that the program names only for its methods
    for name in &facts.traits {
        out.traits
            .entry(name.clone())
            .or_insert_with(|| format!("pub trait {name} {{}}\n\n"));
    }
    let traits: String = out.traits.values().cloned().collect();
    let mut files = BTreeMap::new();
    let mut modules = String::new();
    for (path, names) in &facts.names {
        if path.is_empty() {
            continue;
        }
        let uses: String = names
            .iter()
            .map(|(name, known)| {
                if name == known {
                    format!("pub use crate::{name};\n")
                } else {
                    format!("pub use crate::{known} as {name};\n")
                }
            })
            .collect();
        let parts: Vec<_> = path.split("::").collect();
        for i in 0..parts.len() {
            let file = format!("src/{}/mod.prvb", parts[..=i].join("/"));
            let line = format!("pub mod {};\n", parts[i]);
            let above = if i == 0 {
                &mut modules
            } else {
                files
                    .entry(format!("src/{}/mod.prvb", parts[..i].join("/")))
                    .or_insert(MADE.to_string())
            };
            if !above.contains(&line) {
                above.push_str(&line);
            }
            let text = files.entry(file).or_insert(MADE.to_string());
            if i + 1 == parts.len() {
                text.push_str(&uses);
            }
        }
    }
    let text = format!("{API}{traits}{}", out.api);
    let uses = uses(&text);
    files.insert(
        "src/lib.prvb".into(),
        format!("{MADE}{modules}mod raw;\n\n{uses}\n{text}"),
    );
    let text = format!("import c \"shim.h\" {{\n{RAW}{}}}\n", out.imports);
    let uses = format!("use crate::Rust;\n{}", self::uses(&text));
    let uses = if text.contains("&Rust") {
        &uses
    } else {
        uses.trim_start_matches("use crate::Rust;\n")
    };
    files.insert("src/raw.prvb".into(), format!("{MADE}{uses}\n{text}"));
    files.insert("src/shim.h".into(), out.structs + &out.header);
    let waits = out.rust.contains("match wait(");
    if waits {
        out.rust += WAIT;
    }
    if waits || out.rust.contains("enter();") {
        if facts.tokio.is_empty() {
            out.rust += ALONE;
        } else {
            out.rust += &IN_TOKIO.replace("tokio::", &format!("{}::", facts.runtime));
        }
    }
    (out.rust, files)
}

/// The names of std that a file uses.
fn uses(text: &str) -> String {
    let words: BTreeSet<_> = text
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .collect();
    [
        ("cell", &["PrimitiveCell"][..]),
        ("ffi", &["c_void"]),
        ("lifetime", &["Alive", "Lifetime", "Ref", "RefMut"]),
        ("marker", &["Closed"]),
        ("mem", &["Ptr"]),
        ("perm", &["Abort", "Globals", "Heap"]),
        ("thread", &["Deadlock", "Spawn", "Suspend"]),
    ]
    .iter()
    .filter_map(|(of, names)| {
        let used: Vec<_> = (names.iter().copied())
            .filter(|n| words.contains(n))
            .collect();
        (!used.is_empty()).then(|| format!("use std::{of}::{{{}}};\n", used.join(", ")))
    })
    .collect()
}

fn declare(keys: &[String]) -> String {
    applied(
        "",
        &keys
            .iter()
            .map(|k| format!("{k}: Lifetime"))
            .collect::<Vec<_>>(),
    )
}

impl Out {
    /// A Rust type. Its value lies in a cell, and the right to the cell is
    /// gone, so a program knows nothing of what is in it.
    fn value(&mut self, h: &Handle) {
        let Handle {
            name, rust, room, ..
        } = h;
        let me = applied(name, &h.keys);
        let declared = declare(&h.keys);

        let lending = declare(&[vec!["k".to_string()], h.keys.clone()].concat());
        let ((word, c), many) = room.words();
        let bytes = if room.size == 0 {
            "[u8; 0]".into()
        } else {
            let _ = writeln!(
                self.structs,
                "struct Bytes_{name} {{ {c} v[{many}]; }};\nstruct Bytes_{name} rs_{name}_bytes(struct Bytes_{name} x);"
            );
            let _ = writeln!(
                self.imports,
                "    pub struct Bytes_{name} {{ v: [{word}; {many}] }}
    pub trusted \"Rust has the value now\"
    fn rs_{name}_bytes{declared}(x: crate::{me}) -> Bytes_{name};"
            );
            let _ = writeln!(
                self.rust,
                "#[repr(C)]
pub struct Bytes_{name} {{ v: [MaybeUninit<{word}>; {many}] }}
#[unsafe(no_mangle)]
pub extern \"C\" fn rs_{name}_bytes(x: Bytes_{name}) -> Bytes_{name} {{ x }}"
            );
            format!("raw::Bytes_{name}")
        };
        let _ = writeln!(
            self.header,
            "void *rs_{name}_at(const void *x);\nvoid *rs_{name}_ref(void *x);\nvoid *rs_{name}_mut(void *x);"
        );
        let _ = writeln!(
            self.imports,
            "    pub trusted \"the address\"
    fn rs_{name}_at{declared}(x: &crate::{me}) -> Ptr<c_void>;
    pub trusted \"Rust lends it for this lifetime\"
    fn rs_{name}_ref{lending}(x: Ptr<c_void>) -> Ref<k, crate::{me}> needs(&Alive<k>);
    pub trusted \"Rust lends it for this lifetime, and to no one else\"
    fn rs_{name}_mut{lending}(x: Ptr<c_void>) -> RefMut<k, crate::{me}> needs(&Alive<k>);"
        );
        for what in ["at", "ref", "mut"] {
            let _ = writeln!(
                self.rust,
                "#[unsafe(no_mangle)]\npub extern \"C\" fn rs_{name}_{what}(x: *mut c_void) -> *mut c_void {{ x }}"
            );
        }
        let (stays, one) = if h.send {
            ("", "")
        } else {
            (
                ", stays: std::marker::OneThread",
                ", stays: std::marker::OneThread {}",
            )
        };
        // as the only argument of `rs_.._bytes` it is passed like its words
        let align = match room.align {
            0..=8 => "",
            _ => "#[repr(align(16))]\n",
        };
        let _ = write!(
            self.api,
            "
{align}pub struct {name}{declared} {{ it: PrimitiveCell<{bytes}>{stays} }}
fn make_{name}{declared}(bytes: {bytes}) -> {me} {{ let (_, it, _right) = PrimitiveCell::new(bytes); {name} {{ it{one} }} }}
"
        );
        if h.drops {
            let free = format!("free_{name}");
            let _ = writeln!(self.header, "void {free}(void *x);");
            let _ = writeln!(
                self.imports,
                "    pub trusted \"Rust's destructor\"\n    fn {free}(x: Ptr<c_void>) needs(&Rust);"
            );
            let _ = writeln!(
                self.rust,
                "#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {free}(x: *mut c_void) {{ {}unsafe {{ std::ptr::drop_in_place(x.cast::<{rust}>()) }} }}",
                if h.enters { "let _in = enter(); " } else { "" },
            );
            let alive: String = h.keys.iter().map(|k| format!("Alive<{k}>, ")).collect();
            let needs = if alive.is_empty() {
                "Rust".into()
            } else {
                format!("({alive}Rust)")
            };
            let _ = write!(
                self.api,
                "
impl{declared} Drop for {me} {{
    type Needs = {needs};
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{ raw::{free}(raw::rs_{name}_at(&self)) }}
}}
"
            );
        }
        let methods: String = h
            .functions
            .iter()
            .map(|f| self.function(f, Some((name, &h.keys))))
            .collect();
        if !methods.is_empty() {
            let _ = writeln!(self.api, "\nimpl{declared} {me} {{\n{methods}}}");
        }
    }

    /// What the slices that cross need, for each type of element. Text has
    /// the address of bytes.
    /// The struct that an array is passed in.
    fn array(&mut self, wire: &Wire) {
        let Wire::Many(of, n) = wire else {
            return;
        };
        let name = wire.rust();
        if !self.arrays.insert(name.clone()) {
            return;
        }
        self.array(of);
        let _ = writeln!(self.header, "struct {name} {{ {} v[{n}]; }};", of.c());
        let (p, r) = (of.proverb(), of.rust());
        let _ = writeln!(
            self.imports,
            "    #[derive(Copy)]\n    pub struct {name} {{ pub v: [{p}; {n}] }}"
        );
        let _ = writeln!(
            self.rust,
            "#[repr(C)]\n#[derive(Clone, Copy)]\npub struct {name} {{ v: [{r}; {n}] }}"
        );
    }

    fn slices(&mut self, facts: &Facts) {
        let mut all: BTreeSet<Element> = BTreeSet::from([("u8", "uint8_t")]);
        let functions = facts
            .handles
            .iter()
            .flat_map(|h| &h.functions)
            .chain(&facts.functions);
        for f in functions.chain(facts.mirrors.iter().flat_map(|m| &m.1)) {
            let params = f.args.iter().filter_map(|a| {
                if let Arg::Plain(p) = a {
                    Some(&p.form)
                } else {
                    None
                }
            });
            for wire in params.chain([&f.ret]).flat_map(Form::wires) {
                if let Wire::Slice(of) = wire {
                    all.insert(of);
                } else {
                    self.array(&wire);
                }
            }
        }
        for of in all {
            let (t, c) = of;
            let name = helper(Some(of));
            let _ = write!(
                self.header,
                "typedef struct Slice_{t} {{ const {c} *ptr; size_t len; }} Slice_{t};
Slice_{t} {name}_view({c} *p, size_t n);
{c} *{name}_ptr(const {c} *s, size_t n);
{c} *no_{name}(void);
"
            );
            let _ = write!(
                self.imports,
                "    pub trusted \"the same address and length\"
    fn {name}_view(p: Ptr<{t}>, n: usize) -> &[{t}];
    pub trusted \"the address\"
    fn {name}_ptr(s: &[{t}]) -> Ptr<{t}>;
    pub trusted \"an address that nothing reads\"
    fn no_{name}() -> Ptr<{t}>;
"
            );
            let _ = write!(
                self.rust,
                "#[unsafe(no_mangle)]
pub extern \"C\" fn {name}_view(p: *mut {t}, n: usize) -> View<{t}> {{ View {{ ptr: p, len: n }} }}
#[unsafe(no_mangle)]
pub extern \"C\" fn {name}_ptr(p: *mut {t}, _: usize) -> *mut {t} {{ p }}
#[unsafe(no_mangle)]
pub extern \"C\" fn no_{name}() -> *mut {t} {{ std::ptr::dangling_mut::<{t}>() }}
"
            );
            let name = (lent(Some(of)), name);
            let _ = write!(
                self.api,
                "
// Elements that Rust lends, as a value.
#[derive(Copy)]
pub struct {0}<k: Lifetime> {{ ptr: Ptr<{t}>, len: usize }}
impl<k: Lifetime> {0}<k> {{
    pub fn get(&self) -> &[{t}] needs(&Alive<k>) {{ raw::{1}_view(self.ptr, self.len) }}
}}
",
                name.0, name.1
            );
        }
    }

    fn function(&mut self, f: &Function, on: Option<(&str, &[String])>) -> String {
        let (_, own) = on.unwrap_or(("", &[]));
        self.count += 1;
        let id = self.count;
        let shim = format!("rs{id}_{}", f.name);
        let mut n = 0;
        let mut keys: Vec<String> = Vec::new();
        let (mut params, mut calls, mut before) = (Vec::new(), Vec::new(), String::new());
        let (mut raw, mut c, mut rust, mut given) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut generics = Vec::new();
        let mut rust_before = String::new();
        for (i, a) in f.args.iter().enumerate() {
            match a {
                Arg::Plain(p) => {
                    keys.extend(p.form.keys());
                    let is_self = i == 0 && f.method;
                    let name = if is_self {
                        "me".to_string()
                    } else {
                        p.name.clone()
                    };
                    // the Proverb parameter, and its value
                    let value = if is_self {
                        match (&p.form, p.mode) {
                            (
                                Form::Lent {
                                    name,
                                    keys,
                                    key: Some(k),
                                    exclusive,
                                    ..
                                },
                                _,
                            ) => {
                                let of = if *exclusive { "RefMut" } else { "Ref" };
                                params.push(format!("this: {of}<{k}, {}>", applied(name, keys)));
                                "this.*".into()
                            }
                            (_, mode) => {
                                params.push(if mode == "&mut" {
                                    "&mut self".into()
                                } else {
                                    format!("{mode}self")
                                });
                                "self".into()
                            }
                        }
                    } else {
                        let of = match &p.form {
                            Form::Text { of, .. } => Some(slice(*of)),
                            Form::Lent { name, keys, .. } => Some(applied(name, keys)),
                            _ => None,
                        };
                        let key = match &p.form {
                            Form::Text { key, .. } | Form::Lent { key, .. } => key.clone(),
                            _ => None,
                        };
                        match (of, key) {
                            (Some(of), Some(k)) => {
                                let by = if matches!(
                                    p.form,
                                    Form::Lent {
                                        exclusive: true,
                                        ..
                                    }
                                ) {
                                    "RefMut"
                                } else {
                                    "Ref"
                                };
                                params.push(format!("{name}: {by}<{k}, {of}>"));
                                format!("{name}.*")
                            }
                            (of, _) => {
                                params.push(format!(
                                    "{name}: {}{}{}",
                                    p.mode,
                                    if p.mode == "&mut" { " " } else { "" },
                                    of.unwrap_or_else(|| p.form.proverb())
                                ));
                                name.clone()
                            }
                        }
                    };
                    if let Form::Text { of, exclusive, .. } = &p.form {
                        // a slice is a pointer and a length there already
                        let by = if *exclusive { "&mut " } else { "&" };
                        raw.push(format!("{name}: {by}{}", slice(*of)));
                        c.push(format!(
                            "{}{} *{name}, size_t {name}_len",
                            if *exclusive { "" } else { "const " },
                            of.map_or("char", |of| of.1)
                        ));
                        rust.push(format!(
                            "{name}: {}, {name}_len: usize",
                            p.form.wires()[0].rust()
                        ));
                        calls.push(format!("{by}{value}"));
                        given.push(
                            p.form
                                .lift(Lang::Rust, &[name.clone(), format!("{name}_len")]),
                        );
                        continue;
                    }
                    let wires = p.form.wires();
                    let names: Vec<_> = (0..wires.len()).map(|j| format!("{name}_{j}")).collect();
                    before += &bind(&p.form, Lang::Proverb, &value, &names, &mut n);
                    for (w, x) in wires.iter().zip(&names) {
                        raw.push(format!("{x}: {}", w.proverb()));
                        c.push(format!("{} {x}", w.c()));
                        rust.push(format!("{x}: {}", w.rust()));
                    }
                    calls.extend(names.iter().cloned());
                    let by = if matches!(p.form, Form::Mirror { .. } | Form::Array(..)) {
                        p.mode
                    } else {
                        ""
                    };
                    given.push(format!(
                        "{}{}",
                        if by == "&" { "&" } else { "" },
                        p.form.lift(Lang::Rust, &names)
                    ));
                }
                Arg::Call(call) => {
                    let g = format!("C{i}");
                    let by = if call.exclusive { "&mut " } else { "&" };
                    generics.push(format!("{g}: {} + Closed", call.of));
                    params.push(format!("{}: {by}{g}", call.param));
                    raw.push(format!("{}: {by}{g}", call.param));
                    calls.push(format!("{by}{}", call.param));
                    let c_void = if call.exclusive { "void" } else { "const void" };
                    c.push(format!("{c_void} *{}", call.param));
                    rust.push(format!("{}: *mut c_void", call.param));
                    self.callback(
                        call,
                        id,
                        &g,
                        (
                            &mut raw,
                            &mut c,
                            &mut rust,
                            &mut calls,
                            &mut given,
                            &mut rust_before,
                        ),
                    );
                }
            }
        }
        keys.extend(f.ret.keys());
        keys.extend(own.iter().cloned());
        keys.sort();
        keys.dedup();
        let mut alive: Vec<String> = keys.iter().map(|k| format!("&Alive<{k}>")).collect();
        let fn_keys: Vec<_> = keys.iter().filter(|k| !own.contains(k)).cloned().collect();
        let mut fn_generics: Vec<_> = fn_keys.iter().map(|k| format!("{k}: Lifetime")).collect();
        let raw_generics: Vec<_> = generics
            .iter()
            .map(|g| g.split(':').next().unwrap().to_string())
            .collect();
        fn_generics.extend(generics);
        let needs = match &f.needs {
            None => vec!["&Rust".to_string()],
            Some((roots, _)) => roots
                .iter()
                .map(|r| {
                    if r == "Suspend" {
                        "&mut Suspend".into()
                    } else {
                        format!("&{r}")
                    }
                })
                .collect(),
        };
        alive.extend(needs.iter().cloned());
        let trusted = match &f.needs {
            Some((_, why)) if !why.is_empty() => format!("`{}` needs no more: {why}", f.rust),
            _ => format!("`{}`, as rustc describes it", f.rust),
        };

        // the result
        let wires = f.ret.wires();
        let names: Vec<_> = (0..wires.len()).map(|j| format!("a{j}")).collect();
        let (raw_ret, c_ret, rust_ret, got) = match wires.len() {
            0 => (String::new(), "void".into(), String::new(), vec![]),
            1 => (
                format!(" -> {}", wires[0].proverb()),
                wires[0].c().to_string(),
                format!(" -> {}", wires[0].rust()),
                vec!["r".to_string()],
            ),
            _ => {
                let _ = writeln!(
                    self.header,
                    "struct R{id} {{ {} }};",
                    wires
                        .iter()
                        .zip(&names)
                        .map(|(w, x)| format!("{} {x};", w.c()))
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                let _ = writeln!(
                    self.imports,
                    "    pub struct R{id} {{ {} }}",
                    wires
                        .iter()
                        .zip(&names)
                        .map(|(w, x)| format!("pub {x}: {}", w.proverb()))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                let _ = writeln!(
                    self.rust,
                    "#[repr(C)]\npub struct R{id} {{ {} }}",
                    wires
                        .iter()
                        .zip(&names)
                        .map(|(w, x)| format!("{x}: {}", w.rust()))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                (
                    format!(" -> R{id}"),
                    format!("struct R{id}"),
                    format!(" -> R{id}"),
                    names.iter().map(|x| format!("r.{x}")).collect(),
                )
            }
        };
        let _ = writeln!(
            self.header,
            "{c_ret} {shim}({});",
            if c.is_empty() {
                "void".into()
            } else {
                c.join(", ")
            }
        );
        // what a callback may lend is listed as the callback lists it
        let raw_needs = if raw.iter().any(|r| r.contains("extern fn")) {
            needs.join(", ").replace("&Rust", EACH)
        } else {
            needs.join(", ")
        };
        let _ = writeln!(
            self.imports,
            "    pub trusted \"{}\"\n    fn {}({}){raw_ret} needs({raw_needs});",
            trusted.replace('"', "'"),
            applied(&shim, &raw_generics),
            raw.join(", ")
        );
        let give = match wires.len() {
            0 => String::new(),
            1 => "a0".into(),
            _ => format!("R{id} {{ {} }}", names.join(", ")),
        };
        let mut m = 0;
        let _ = writeln!(
            self.rust,
            "{}\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {shim}({}){rust_ret} {{ unsafe {{\n{rust_before}{}    match {}({}){} {{ r => {{ {}{give} }} }}\n}} }}",
            f.check.replacen("fn check_", &format!("fn check{id}_"), 1),
            rust.join(", "),
            if f.waits || f.enters {
                "    let _in = enter();\n"
            } else {
                ""
            },
            // what is made for the call lives until its result is copied
            if f.waits {
                format!("wait({}", f.rust)
            } else {
                f.rust.clone()
            },
            given.join(", "),
            if f.waits { ")" } else { "" },
            bind(&f.ret, Lang::Rust, "r", &names, &mut m),
        );
        let ret = match &f.ret {
            Form::Unit => String::new(),
            Form::Text { of, key: None, .. } => format!(" -> &{}", slice(*of)),
            _ => format!(" -> {}", f.ret.proverb()),
        };
        let call = format!("raw::{shim}({})", calls.join(", "));
        let end = if f.ret == Form::Unit {
            format!("{call};")
        } else if wires.is_empty() {
            format!("{call};\n        {}", f.ret.lift(Lang::Proverb, &got))
        } else {
            format!(
                "let r = {call};\n        {}",
                f.ret.lift(Lang::Proverb, &got)
            )
        };
        let _ = got;
        format!(
            "    pub fn {}{}({}){ret} needs({}) {{\n        {before}{end}\n    }}\n",
            f.name,
            applied("", &fn_generics),
            params.join(", "),
            alive.join(", ")
        )
    }

    #[allow(clippy::type_complexity)]
    fn callback(
        &mut self,
        call: &Callback,
        id: usize,
        g: &str,
        out: (
            &mut Vec<String>,
            &mut Vec<String>,
            &mut Vec<String>,
            &mut Vec<String>,
            &mut Vec<String>,
            &mut String,
        ),
    ) {
        let (raw, c, rust, calls, given, before) = out;
        let mut methods = String::new();
        let mut implemented = String::new();
        let mut fields = Vec::new();
        let mut closure = String::new();
        for m in &call.methods {
            let f = format!("{}_{}", call.param, m.name);
            let by = if m.exclusive { "&mut " } else { "&" };
            let ret = |t: String| {
                if m.ret == Form::Unit {
                    String::new()
                } else {
                    format!(" -> {t}")
                }
            };
            // C has no result for one that never returns
            let never = m.ret == Form::Never;
            let across = |t: String| if never { String::new() } else { ret(t) };
            let (open, close) = if never {
                ("{ ", "; std::process::abort() }")
            } else {
                ("", "")
            };
            let (p_types, c_types, r_types) = wire_types(m);
            let ps: Vec<_> = p_types
                .iter()
                .enumerate()
                .map(|(i, t)| format!("p{i}: {t}"))
                .collect();
            let uses: Vec<_> = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| format!("{}p{i}", if p.mode == "&" { "&" } else { "" }))
                .collect();
            let _ = writeln!(
                methods,
                "    fn {}({by}self{}){} needs(&Rust);",
                m.name,
                more(&ps),
                ret(m.ret.proverb())
            );
            let tramp = format!("call_{}_{}", call.of.to_lowercase(), m.name);
            // one that takes `&self` is called through `&`, whatever the others do
            let _ = c_types;
            raw.push(format!(
                "{f}: extern fn({by}{g}{}){} needs({EACH})",
                more(&p_types),
                across(m.ret.proverb())
            ));
            let c_ret = m.ret.wires().first().map_or("void".into(), |w| w.c());
            c.push(format!(
                "{c_ret} (*{f})({}void *{})",
                if m.exclusive { "" } else { "const " },
                more(&c_types)
            ));
            rust.push(format!(
                "{f}: extern \"C\" fn(*mut c_void{}){}",
                more(&r_types),
                across(rust_type(&m.ret))
            ));
            calls.push(tramp.clone());
            self.traits.insert(
                format!("{}~{}", call.of, m.name),
                format!(
                    "extern fn {tramp}<C: {} + Closed>(c: {by}C{}){} needs({EACH}) {{ c.{}({}) }}\n\n",
                    call.of,
                    more(&ps),
                    across(m.ret.proverb()),
                    m.name,
                    uses.join(", ")
                ),
            );
            let r_params: Vec<_> = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| format!("p{i}: {}", rust_type(&p.form)))
                .collect();
            let r_args: Vec<_> = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| match &p.form {
                    Form::Text { .. } => format!("p{i}.as_ptr(), p{i}.len()"),
                    _ => format!("p{i}"),
                })
                .collect();
            fields.push(f.clone());
            closure = format!(
                "move |{}| {open}{f}({}{}){close}",
                r_params.join(", "),
                call.param,
                more(&r_args)
            );
            let _ = writeln!(
                implemented,
                "        fn {}({by}self{}){} {{ {open}(self.{f})(self.c{}){close} }}",
                m.name,
                more(&r_params),
                ret(rust_type(&m.ret)),
                more(&r_args)
            );
        }
        self.traits.insert(
            call.of.clone(),
            format!("pub trait {} {{\n{methods}}}\n\n", call.of),
        );
        let Some((path, by)) = &call.rust_trait else {
            given.push(closure);
            return;
        };
        let name = format!("Given{id}_{}", call.param);
        let types: Vec<_> = fields
            .iter()
            .zip(&call.methods)
            .map(|(f, m)| {
                let (_, _, r) = wire_types(m);
                let ret = if matches!(m.ret, Form::Unit | Form::Never) {
                    String::new()
                } else {
                    format!(" -> {}", rust_type(&m.ret))
                };
                format!("{f}: extern \"C\" fn(*mut c_void{}){ret}", more(&r))
            })
            .collect();
        let _ = write!(
            before,
            "    struct {name} {{ c: *mut c_void, {} }}\n    impl {path} for {name} {{\n{implemented}    }}\n",
            types.join(", ")
        );
        given.push(format!(
            "{by}{name} {{ c: {}, {} }}",
            call.param,
            fields.join(", ")
        ));
    }
}

/// The types of a callback's parameters in Proverb, C and Rust.
fn wire_types(m: &Method) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (mut p, mut c, mut r) = (vec![], vec![], vec![]);
    for x in &m.params {
        match &x.form {
            Form::Text { of, .. } => {
                p.push(format!("&{}", slice(*of)));
                c.push(format!("const {} *, size_t", of.map_or("char", |of| of.1)));
                r.push(format!("*const {}, usize", of.map_or("u8", |of| of.0)));
            }
            f => {
                let w: Wire = f.wires().remove(0);
                p.push(f.proverb());
                c.push(w.c());
                r.push(w.rust());
            }
        }
    }
    (p, c, r)
}

fn rust_type(f: &Form) -> String {
    match f {
        Form::Unit => "()".into(),
        Form::Never => "!".into(),
        Form::Text { of, .. } => format!("&{}", slice(*of)),
        f => f.wires()[0].rust(),
    }
}

fn more(xs: &[String]) -> String {
    xs.iter().map(|x| format!(", {x}")).collect()
}

/// `let (a0, a1) = <value taken apart>;`
fn bind(form: &Form, lang: Lang, value: &str, names: &[String], n: &mut usize) -> String {
    let _ = fresh;
    let lowered = form.lower(lang, value, n);
    match names {
        [] if *form == Form::Unit => String::new(),
        [] => format!("{lowered}; "),
        [one] => format!("let {one} = {lowered}; "),
        _ => format!("let ({}) = {lowered}; ", names.join(", ")),
    }
}

/// `&Rust` one by one: C code can lend only roots.
const EACH: &str = "&Abort, &Heap, &Globals, &Spawn, &Deadlock";

const MADE: &str = "// Printed by the Proverb compiler from what rustc says. Do not edit.\n";

const RUST: &str = "//! Printed by the Proverb compiler. Do not edit.
#![allow(dead_code, unused_unsafe, unused_variables, unreachable_code, unreachable_patterns, unused_parens, unused_braces, non_camel_case_types, clippy::all)]
use std::ffi::c_void;
use std::mem::{ManuallyDrop, MaybeUninit};

/// A value and its bytes are the same. What is padding in it stays unknown.
fn to_bytes<T, B>(x: T) -> B {
    const { assert!(size_of::<T>() == size_of::<B>()) }
    unsafe { std::mem::transmute_copy(&ManuallyDrop::new(x)) }
}
unsafe fn from_bytes<T, B>(x: B) -> T {
    const { assert!(size_of::<T>() == size_of::<B>()) }
    unsafe { std::mem::transmute_copy(&ManuallyDrop::new(x)) }
}
/// Stands where there is no value. Nobody looks at it.
fn absent<B>() -> B { unsafe { MaybeUninit::zeroed().assume_init() } }

unsafe fn super_text(p: *mut u8, n: usize) -> &'static str {
    unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n)) }
}
unsafe fn super_slice<T>(p: *mut T, n: usize) -> &'static [T] {
    unsafe { std::slice::from_raw_parts(p, n) }
}
#[repr(C)]
pub struct View<T> { ptr: *mut T, len: usize }
#[unsafe(no_mangle)]
pub extern \"C\" fn str_view(p: *mut u8, n: usize) -> View<u8> { View { ptr: p, len: n } }
#[unsafe(no_mangle)]
pub extern \"C\" fn str_ptr(p: *mut u8, _: usize) -> *mut u8 { p }
#[unsafe(no_mangle)]
pub extern \"C\" fn no_value() -> *mut c_void { std::ptr::dangling_mut::<u8>().cast() }
#[unsafe(no_mangle)]
pub extern \"C\" fn to_char(c: u32) -> u32 { c }
#[unsafe(no_mangle)]
pub extern \"C\" fn no_value_of_never() -> ! { std::process::abort() }
";

/// How a thread waits for a future: it sleeps until the future says that it
/// can go on. The future stays on this thread and may borrow from the caller.
const WAIT: &str = "
struct Unpark(std::thread::Thread);
impl std::task::Wake for Unpark {
    fn wake(self: std::sync::Arc<Self>) { self.0.unpark() }
}
fn wait<F: std::future::IntoFuture>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f.into_future());
    let waker = std::sync::Arc::new(Unpark(std::thread::current())).into();
    let mut with = std::task::Context::from_waker(&waker);
    loop {
        match f.as_mut().poll(&mut with) {
            std::task::Poll::Ready(x) => return x,
            std::task::Poll::Pending => std::thread::park(),
        }
    }
}
";
const ALONE: &str = "fn enter() {}\n";
/// Tokio's sockets, timers and tasks need its runtime. The first call starts
/// one, unless the call comes from inside another.
const IN_TOKIO: &str = "
fn enter() -> Option<tokio::runtime::EnterGuard<'static>> {
    static ONE: std::sync::OnceLock<tokio::runtime::Runtime> = std::sync::OnceLock::new();
    if tokio::runtime::Handle::try_current().is_ok() { return None }
    Some(ONE.get_or_init(|| tokio::runtime::Builder::new_multi_thread().enable_all().build().expect(\"Tokio's runtime starts\")).enter())
}
";

const HEADER: &str = "// Printed by the Proverb compiler. Do not edit.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
typedef struct Str { const char *ptr; size_t len; } Str;
Str str_view(uint8_t *p, size_t n);
uint8_t *str_ptr(const char *s, size_t n);
void *no_value(void);
void no_value_of_never(void);
uint32_t to_char(uint32_t c);
";

const RAW: &str = "\
    pub trusted \"the same address and length\"
    fn str_view(p: Ptr<u8>, n: usize) -> &str;
    pub trusted \"the address\"
    fn str_ptr(s: &str) -> Ptr<u8>;
    pub trusted \"an address that nothing reads\"
    fn no_value() -> Ptr<c_void>;
    pub trusted \"Rust never returns to ask for it, since its type has no value\"
    fn no_value_of_never() -> !;
    pub trusted \"the number is from a `char` of Rust\"
    fn to_char(c: u32) -> char;
";

const API: &str = "// What any Rust function may do. A signature in Rust says none of it.
pub type Rust = (Abort, Heap, Globals, Spawn, Deadlock);

// Text that Rust lends, as a value.
#[derive(Copy)]
pub struct Str<k: Lifetime> { ptr: Ptr<u8>, len: usize }
impl<k: Lifetime> Str<k> {
    pub fn get(&self) -> &str needs(&Alive<k>) { raw::str_view(self.ptr, self.len) }
}

";
