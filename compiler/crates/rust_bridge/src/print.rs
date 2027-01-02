//! The two sides of the bridge: `shim.rs` in Rust, and a Proverb package.
use crate::facts::{
    Arg, Call, Callback, Facts, Function, Handle, Method, Param, Trait, TypeParam, output,
};
use crate::form::{Element, Form, Lang, Room, Wire, applied, fresh, helper, lent, slice, viewed};
use std::collections::{BTreeMap, BTreeSet, HashSet};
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
    /// The imports and types of `generic.prvb`, for code with type parameters.
    generic: String,
    /// What erasure and the driver need to know of these.
    table: String,
    generic_imports: String,
    /// The structs for results of several parts, by their number.
    many: BTreeSet<usize>,
    /// The members of each trait that a program can implement, as an
    /// implementation for the type `Self0` that Rust has already.
    bodies: BTreeMap<String, String>,
    /// The traits with a type parameter that Rust chooses a type for.
    picked: BTreeSet<String>,
}

/// `shim.rs`, and the files of the Proverb package by path.
pub fn print(facts: &Facts) -> (String, BTreeMap<String, String>) {
    let mut out = Out {
        rust: RUST.into(),
        structs: HEADER.into(),
        ..Out::default()
    };
    for (name, of) in &facts.members {
        out.implementable(name, of);
    }
    for (name, of) in &facts.calls {
        out.callable(name, of);
    }
    // before the functions, whose structs hold them
    out.slices(facts);
    for f in &facts.functions {
        let text = out.function(f, None);
        out.api += &text;
    }
    for h in &facts.handles {
        match h.room {
            Some(room) => out.value(h, room),
            None => out.generic_type(h),
        }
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
    for (name, many, belongs) in &facts.bounds {
        if facts.members.contains_key(name) {
            continue;
        }
        let _ = writeln!(
            out.api,
            "\n/// A trait of Rust, which rustc says who has.\npub trait {}: ?Send {{{}}}",
            applied(
                name,
                &(0..*many)
                    .map(|i| format!("T{i}_: ?Discard + ?Send"))
                    .collect::<Vec<_>>()
            ),
            belongs
                .iter()
                .map(|x| format!(" type {x}: ?Discard + ?Send; "))
                .collect::<String>(),
        );
    }
    for (name, keys, types, of, belongs) in &facts.implement {
        let keys = keys.iter().map(|k| format!("{k}: Lifetime"));
        let all: Vec<_> = keys.chain(types.iter().map(TypeParam::proverb)).collect();
        let types = applied("", &all);
        let bodies = (out.bodies.get(name)).map(|b| in_place(b, "Self0", of));
        let _ = match bodies.filter(|b| !b.is_empty()) {
            Some(bodies) => writeln!(out.api, "impl{types} {name} for {of} {{\n{bodies}}}"),
            None => {
                let belongs = belongs.iter().map(|(x, t)| format!(" type {x} = {t}; "));
                let belongs: String = belongs.collect();
                writeln!(out.api, "impl{types} {name} for {of} {{{belongs}}}")
            }
        };
    }
    for name in out.picked.clone() {
        let path = &facts.members[&name].rust;
        out.stand_in(facts, &name, path, &name, "P", &[(name.clone(), vec![])]);
    }
    for (name, of) in &facts.aliases {
        let _ = writeln!(out.api, "\npub type {name} = {of};");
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
        // The view re-exports these under their public names. In this
        // package std must still refer to Proverb's own standard library.
        let internal = format!("rust_{path}");
        let parts: Vec<_> = internal.split("::").collect();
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
    if let Some(prelude) = files.get_mut("src/rust_prelude/mod.prvb") {
        prelude.push_str("pub use crate::Rust;\n");
    }
    let any = !(out.generic.is_empty() && out.generic_imports.is_empty());
    if any {
        modules += "mod generic;\n";
        let (text, rust) = out.generic_file(facts);
        files.insert("src/generic.prvb".into(), text);
        out.rust += &rust;
    }
    files.insert(
        "generic.txt".into(),
        if any { out.table } else { String::new() },
    );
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

const FUNCTION: &str = "extern \"C\" fn ";

/// Puts `end` behind the name of each C function. Two Proverb libraries in one
/// C program each have functions of their own, which the linker would take for
/// the same ones.
pub fn only_here(shim: &str, files: &mut BTreeMap<String, String>, end: &str) -> String {
    let names: HashSet<&str> = (shim.split(FUNCTION).skip(1))
        .filter_map(|rest| Some(rest.split_once('(')?.0))
        .collect();
    for (path, text) in files {
        // Elsewhere a function of a Rust crate may have such a name.
        let declared = ["src/raw.prvb", "src/shim.h"].contains(&path.as_str());
        *text = ended(text, &names, end, |before| {
            before.ends_with("raw::") || declared && before.ends_with([' ', '*'])
        });
    }
    ended(shim, &names, end, |before| before.ends_with(FUNCTION))
}

fn ended(text: &str, names: &HashSet<&str>, end: &str, is: impl Fn(&str) -> bool) -> String {
    let word = |c: char| c == '_' || c.is_ascii_alphanumeric();
    let (mut out, mut at) = (String::with_capacity(text.len()), 0);
    while let Some(start) = text[at..].find(word).map(|i| at + i) {
        let stop = text[start..].find(|c| !word(c));
        let stop = stop.map_or(text.len(), |i| start + i);
        out += &text[at..stop];
        if names.contains(&text[start..stop]) && is(&text[..start]) {
            out.push('_');
            out += end;
        }
        at = stop;
    }
    out + &text[at..]
}

/// Whether a type is this type parameter, or belongs to it.
fn belongs(shown: &str, param: &str) -> bool {
    shown.split("::").next() == Some(param)
}

/// The values in a result that is converted.
fn leaves(form: &Form, each: &mut dyn FnMut(&Form)) {
    match form {
        Form::Option(x) => leaves(x, each),
        Form::Result(x, y) => {
            leaves(x, each);
            leaves(y, each);
        }
        Form::Tuple(xs) => xs.iter().for_each(|x| leaves(x, each)),
        form => each(form),
    }
}

/// What stands for an associated type of what `me` stands for.
fn standing(known: &[(String, String)], me: &str, own: &str) -> String {
    let is = known.iter().find(|(x, _)| x == own);
    is.map_or_else(|| format!("{me}_{own}"), |(_, is)| is.clone())
}

/// How the values of each type parameter cross, where that is known: as what
/// `of` gives, or as they are.
fn modes(text: &str, of: impl Fn(&str) -> Option<String>) -> String {
    let mut all: Vec<_> = words(text)
        .into_iter()
        .filter_map(|w| w.strip_prefix("M_"))
        .collect();
    all.sort_by_key(|name| std::cmp::Reverse(name.len()));
    all.iter().fold(text.to_string(), |text, name| {
        let by = of(name).unwrap_or("Plain".into());
        in_place(&text, &format!("M_{name}"), &by)
    })
}

/// The code with one word replaced.
fn in_place(text: &str, word: &str, by: &str) -> String {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut left = text;
    while let Some(at) = left.find(word) {
        let (before, rest) = left.split_at(at);
        let after = &rest[word.len()..];
        out += before;
        let whole = !before.ends_with(part) && !after.starts_with(part);
        out += if whole { by } else { word };
        left = after;
    }
    out + left
}

/// The words of Proverb code, without those in strings and comments.
fn words(text: &str) -> BTreeSet<&str> {
    text.lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .flat_map(|line| line.split('"').step_by(2))
        .flat_map(|code| code.split(|c: char| !c.is_alphanumeric() && c != '_'))
        .collect()
}

/// The names of std that a file uses.
fn uses(text: &str) -> String {
    let words = words(text);
    [
        ("cell", &["PrimitiveCell"][..]),
        ("ffi", &["c_void"]),
        ("lifetime", &["Alive", "Lifetime", "Ref", "RefMut"]),
        ("marker", &["Closed"]),
        ("logical", &["ModelOf"]),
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
    fn value(&mut self, h: &Handle, room: Room) {
        let Handle { name, rust, .. } = h;
        let _ = writeln!(self.table, "type\t{PACKAGE}::{name}\t{rust}\t");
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
                "    #[derive(Copy)]
    pub struct Bytes_{name} {{ pub v: [{word}; {many}] }}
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
        self.iterates(h, &declared, &me);
    }

    /// An iterator of Rust is one in Proverb, so a `for` loop takes it. What it
    /// gives is known only to Rust, so `step` says nothing.
    fn iterates(&mut self, h: &Handle, declared: &str, me: &str) {
        let Some(next) = h.functions.iter().find(|f| f.next) else {
            return;
        };
        let Form::Option(item) = &next.ret else {
            unreachable!("`next` gives an `Option`")
        };
        let item = item.proverb();
        let alive: String = h.keys.iter().map(|k| format!("Alive<{k}>, ")).collect();
        let needs = match alive.is_empty() {
            true => "Rust".into(),
            false => format!("({alive}Rust)"),
        };
        let _ = write!(
            self.api,
            "
impl{declared} std::iter::Iterator for {me} {{
    type Item = {item};
    type Needs = {needs};
    type NeedsMut = ();
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<{item}>>, a: ModelOf<Self>) -> Prop {{ true }}
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop {{ true }}
    logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) {{ _ }}
    logic fn within_step(
        o: ModelOf<Self>,
        b: ModelOf<Self>,
        item: ModelOf<Option<{item}>>,
        a: ModelOf<Self>,
        w: @(unfold!(Self::within(o, b))),
        s: @(unfold!(Self::step(b, item, a))),
    ) -> @(unfold!(Self::within(o, a))) {{ _ }}
    fn next(&mut self) -> (item: Option<{item}>)
        needs(&{needs}, &mut ())
        gives(@(unfold!(Self::step(self, item, final!(self)))))
    {{
        self.next()
    }}
}}
"
        );
    }

    /// A Rust type with type parameters. Only rustc knows how large its
    /// instances are, so they have a struct that the compiler gives its size.
    fn generic_type(&mut self, h: &Handle) {
        let Handle { name, rust, .. } = h;
        let names: Vec<_> = h.types.iter().map(|t| t.name.clone()).collect();
        let all = |types: &[TypeParam]| {
            let keys = h.keys.iter().map(|k| format!("{k}: Lifetime"));
            keys.chain(types.iter().map(TypeParam::proverb))
                .collect::<Vec<_>>()
        };
        let arguments = [h.keys.clone(), names.clone()].concat();
        let declared = applied("", &all(&h.types));
        let me = applied(name, &arguments);
        // without its arguments, except that its lifetimes are all `'static`
        let path = rust.split('<').next().unwrap();
        let lives = "'static, ".repeat(h.keys.len());
        let _ = writeln!(self.table, "type\t{PACKAGE}::{name}\t{path}\t{lives}");
        let _ = writeln!(
            self.table,
            "room\t{PACKAGE}::generic::Bytes_{name}\t{path}\t{lives}"
        );
        let bounds = applied(
            "",
            &h.types.iter().map(TypeParam::proverb).collect::<Vec<_>>(),
        );
        let fields: String = names
            .iter()
            .map(|t| format!("of_{t}: Ptr<{t}>, "))
            .collect();
        let _ = writeln!(
            self.generic,
            "// As large as Rust makes it. What it declares says only what it is made of.
pub struct Bytes_{name}{bounds} {{ {fields}}}"
        );
        let stays = match h.send {
            true => "",
            false => ", stays: std::marker::OneThread",
        };
        let of = applied("", &names);
        let _ = writeln!(
            self.api,
            "
pub struct {name}{declared} {{ it: PrimitiveCell<generic::Bytes_{name}{of}>{stays} }}"
        );
        if h.drops {
            let _ = writeln!(self.table, "function\t{PACKAGE}::generic::free_{name}\t1");
            let alive: String = h.keys.iter().map(|k| format!("Alive<{k}>, ")).collect();
            let needs = match alive.is_empty() {
                true => "Rust".into(),
                false => format!("({alive}Rust)"),
            };
            let _ = writeln!(
                self.generic_imports,
                "    pub trusted \"Rust's destructor\"
    fn free_{name}{declared}(x: &mut crate::{me}) needs(&Rust);"
            );
            let rust_bounds: Vec<_> = h.types.iter().map(TypeParam::rust).collect();
            let _ = writeln!(
                self.rust,
                "pub unsafe fn generic_free_{name}<{}>(_: *mut u8, x: *mut u8) {{ {}unsafe {{ std::ptr::drop_in_place(x.cast::<{rust}>()) }} }}",
                rust_bounds.join(", "),
                if h.enters { "let _in = enter(); " } else { "" },
            );
            let _ = write!(
                self.api,
                "
impl{declared} Drop for {me} {{
    type Needs = {needs};
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{ generic::free_{me}(&mut self) }}
}}
"
            );
        }
        // the methods that ask the same of the type parameters, together
        let mut groups: Vec<(&[TypeParam], String)> = vec![];
        for f in &h.functions {
            let on = if f.on.is_empty() { &h.types } else { &f.on };
            let text = self.generic_function(f, &h.keys, on);
            match groups.iter_mut().find(|(of, _)| of == on) {
                Some((_, all)) => *all += &text,
                None => groups.push((on, text)),
            }
        }
        for (on, methods) in groups {
            let declared = applied("", &all(on));
            let _ = writeln!(self.api, "\nimpl{declared} {me} {{\n{methods}}}");
        }
        let on = h.functions.iter().find(|f| f.next).map(|f| &f.on);
        let on = on.filter(|on| !on.is_empty()).unwrap_or(&h.types);
        self.iterates(h, &applied("", &all(on)), &me);
    }

    /// The module for generic code, and what it needs on Rust's side.
    fn generic_file(&mut self, facts: &Facts) -> (String, String) {
        let mut text = String::new();
        let mut rust = "#[path = \"instances.rs\"]
pub mod instances;
// for what stands where there is no value
pub unsafe fn generic_nothing<T, M: Mode>(out: *mut u8) { unsafe { out.cast::<MaybeUninit<M::Of<T>>>().write(MaybeUninit::zeroed()) } }
pub unsafe fn generic_forget<T, M: Mode>(_: *mut u8, _: *mut u8) {}
pub unsafe fn generic_lose<T, M: Mode>(_: *mut u8, x: *mut u8) { unsafe { drop(M::take::<T>(x.cast::<M::Of<T>>().read())) } }
"
        .to_string();
        rust += MODES;
        for n in &self.many {
            let each = |f: &dyn Fn(usize) -> String| (0..*n).map(f).collect::<Vec<_>>().join(", ");
            let _ = writeln!(
                text,
                "pub struct Many{n}<{}> {{ {} }}",
                each(&|i| format!("A{i}: ?Discard + ?Send")),
                each(&|i| format!("pub a{i}: A{i}"))
            );
            let _ = writeln!(
                rust,
                "#[repr(C)]\npub struct Many{n}<{}> {{ {} }}",
                each(&|i| format!("A{i}")),
                each(&|i| format!("a{i}: A{i}"))
            );
        }
        for (name, count, at) in [("nothing", 0, "r"), ("forget", 1, "r"), ("lose", 1, "0v")] {
            let _ = writeln!(
                self.table,
                "function\t{PACKAGE}::generic::{name}\t{count}\t{at}"
            );
        }
        let text = format!(
            "{text}{}import c \"shim.h\" {{
    pub trusted \"nothing looks at it\"
    fn nothing<T: ?Discard + ?Send>() -> T;
    pub trusted \"there is no value\"
    fn forget<T: ?Discard + ?Send>(x: T);
    pub trusted \"Rust's destructor\"
    fn lose<T: ?Discard + ?Send>(x: &mut T) needs(&Rust);
{}}}
",
            self.generic, self.generic_imports
        );
        // a path from the root needs no import
        let short = text.replace("crate::", "crate_");
        let words = words(&short);
        let handles = facts.handles.iter().map(|h| &*h.name);
        let mirrors = facts.mirrors.iter().filter_map(|m| match &m.0 {
            Form::Mirror { name, .. } => Some(&**name),
            _ => None,
        });
        let lent = (words.iter().copied()).filter(|w| w.starts_with("Slice_"));
        let bounds = facts.bounds.iter().map(|(name, ..)| name.as_str());
        let calls = facts.calls.keys().map(String::as_str);
        let all = (handles
            .chain(mirrors)
            .chain(lent)
            .chain(bounds)
            .chain(calls))
        .chain(["Rust", "Str", "Bytes"]);
        let made = (words.iter().copied())
            .filter(|w| w.starts_with("make_") || w.starts_with("Pick_") || *w == "raw");
        let all = all.chain(made);
        let root: BTreeSet<_> = all.filter(|w| words.contains(w)).collect();
        let declared: BTreeSet<_> = text
            .split("pub struct ")
            .skip(1)
            .filter_map(|s| s.split(['<', ' ']).next())
            .collect();
        let raw = words.iter().copied().filter(|w| {
            (w.starts_with("Bytes_") || w.starts_with("Many_")) && !declared.contains(w)
        });
        let list = |of: &str, names: Vec<&str>| match names.is_empty() {
            true => String::new(),
            false => format!("use crate::{of}{{{}}};\n", names.join(", ")),
        };
        let root = list("", root.into_iter().collect());
        let raw = list("raw::", raw.collect());
        (format!("{MADE}{root}{raw}{}\n{text}", uses(&text)), rust)
    }

    /// One whose arguments or result have a type that only its caller knows.
    /// Everything crosses by address (`rust.generic.instances`).
    fn generic_function(&mut self, f: &Function, own: &[String], on: &[TypeParam]) -> String {
        self.count += 1;
        let shim = format!("rs{}_{}", self.count, f.name);
        let mut n = 0;
        let mut keys: Vec<String> = vec![];
        let (mut params, mut raw, mut calls) = (vec![], vec![], vec![]);
        let (mut before, mut read) = (String::new(), String::new());
        let mut given = vec![];
        let mut count = 0;
        for (i, a) in f.args.iter().enumerate() {
            let Arg::Plain(p) = a else {
                unreachable!("a generic function has no closure yet")
            };
            keys.extend(p.form.keys());
            let (param, value) = parameter(p, i == 0 && f.method);
            params.push(param);
            let name = match i == 0 && f.method {
                true => "me",
                false => &p.name,
            };
            // lent for the call, so Rust gets the address of the value itself
            if let Form::WholeRef {
                proverb,
                rust,
                key: None,
                exclusive,
                ..
            } = &p.form
            {
                let (by, of) = match exclusive {
                    true => ("&mut ", rust.trim_start_matches("&'static mut ")),
                    false => ("&", rust.trim_start_matches("&'static ")),
                };
                let at = crate::form::mode(of);
                raw.push(format!("{name}: {by}{}", proverb));
                calls.push(format!("{by}{value}"));
                given.push(match viewed(rust) {
                    Some(view) => {
                        let get = if *exclusive { "get_mut" } else { "get" };
                        format!("p{count}.cast::<{view}>().read().{get}()")
                    }
                    None if at.is_some() => {
                        format!("{by}*{}::at::<{of}>(p{count})", at.unwrap())
                    }
                    None => format!("{by}*p{count}.cast::<{of}>()"),
                });
                count += 1;
                continue;
            }
            let wires = p.form.wires();
            let names: Vec<_> = (0..wires.len()).map(|j| format!("{name}_{j}")).collect();
            before += &bind(&p.form, Lang::Proverb, &value, &names, &mut n);
            for (w, x) in wires.iter().zip(&names) {
                raw.push(format!("{x}: {}", w.proverb()));
                let _ = write!(read, "let {x} = p{count}.cast::<{}>().read(); ", w.rust());
                count += 1;
            }
            calls.extend(names.iter().cloned());
            let by = match p.form {
                Form::Mirror { .. } | Form::Array(..) if p.mode == "&" => "&",
                _ => "",
            };
            given.push(format!("{by}{}", p.form.lift(Lang::Rust, &names)));
        }
        keys.extend(f.ret.keys());
        keys.extend(own.iter().cloned());
        keys.sort();
        keys.dedup();
        let needs: Vec<String> = match &f.needs {
            None => vec!["&Rust".into()],
            Some((roots, _)) => roots.iter().map(|r| root(r)).collect(),
        };
        let trusted = match &f.needs {
            Some((_, why)) if !why.is_empty() => format!("`{}` needs no more: {why}", f.rust),
            _ => format!("`{}`, as rustc describes it", f.rust),
        };
        let alive = keys.iter().map(|k| format!("&Alive<{k}>"));
        let alive = alive.chain(needs).collect::<Vec<_>>().join(", ");
        let declared = |keys: &[String], types: &[&TypeParam]| {
            let keys = keys.iter().map(|k| format!("{k}: Lifetime"));
            let types = types.iter().map(|t| t.proverb());
            applied("", &keys.chain(types).collect::<Vec<_>>())
        };
        let types: Vec<_> = on.iter().chain(&f.types).collect();
        let wires = f.ret.wires();
        let names: Vec<_> = (0..wires.len()).map(|j| format!("a{j}")).collect();
        let (ret, rust_ret, got) = match &wires[..] {
            [] => (String::new(), "()".into(), vec![]),
            [one] => (
                format!(" -> {}", one.proverb()),
                one.rust(),
                vec!["r".to_string()],
            ),
            _ => {
                self.many.insert(wires.len());
                let of: Vec<_> = wires.iter().map(|w| w.proverb()).collect();
                let rust: Vec<_> = wires.iter().map(Wire::rust).collect();
                let name = format!("Many{}", wires.len());
                (
                    format!(" -> {}", applied(&name, &of)),
                    applied(&name, &rust),
                    names.iter().map(|x| format!("r.{x}")).collect(),
                )
            }
        };
        let _ = writeln!(
            self.generic_imports,
            "    pub trusted \"{}\"\n    fn {shim}{}({}){ret} needs({alive});",
            trusted.replace('"', "'"),
            declared(&keys, &types),
            raw.join(", ")
        );
        let give = match &names[..] {
            [] => "()".into(),
            [one] => one.clone(),
            _ => format!("Many{} {{ {} }}", names.len(), names.join(", ")),
        };
        // where values are of a type parameter, or of a type that belongs to it:
        // the records of such a type can be passed there. `v` is for one by
        // value, and `r` for the result. Nothing if the type also occurs inside
        // another, where a record can't be
        let places = |t: &TypeParam| {
            let mut found = vec![];
            let mut at = 0;
            for a in &f.args {
                let Arg::Plain(p) = a else { continue };
                match &p.form {
                    Form::WholeRef {
                        proverb, key: None, ..
                    } if *proverb == t.name => found.push(at.to_string()),
                    Form::Whole { proverb, .. } if belongs(proverb, &t.name) => {
                        found.push(format!("{at}v"));
                    }
                    form if words(&form.proverb()).contains(t.name.as_str()) => return None,
                    _ => {}
                }
                at += p.form.wires().len();
            }
            let mut apart = true;
            leaves(&f.ret, &mut |form| match form {
                Form::Whole { proverb, .. } if belongs(proverb, &t.name) => found.push("r".into()),
                form => apart &= !words(&form.proverb()).contains(t.name.as_str()),
            });
            if found.is_empty() {
                found.push("-".into());
            }
            apart.then(|| found.join("+"))
        };
        let lent: Vec<_> = (types.iter())
            .map(|t| places(t).unwrap_or("x".into()))
            .collect();
        let _ = writeln!(
            self.table,
            "function\t{PACKAGE}::generic::{shim}\t{count}\t{}",
            lent.join(",")
        );
        let addresses: String = (0..count).map(|i| format!(", p{i}: *mut u8")).collect();
        let call = format!("{}({})", f.rust, given.join(", "));
        let mut m = 0;
        // a type that Rust chose for a call may hold a borrow
        let lives = [&call, &read, &rust_ret]
            .iter()
            .any(|x| x.contains("'static"));
        let bounds: Vec<_> = (types.iter())
            .map(|t| match lives || t.closed {
                true => t.rust(),
                false => {
                    let all = t.rust();
                    let all = all.replacen(": 'static + ", ": ", 1);
                    all.trim_end_matches(": 'static").to_string()
                }
            })
            .collect();
        let bounds = bounds
            .into_iter()
            .chain(types.iter().map(|t| format!("M_{}: Mode", t.name)));
        let bounds: Vec<_> = bounds.collect();
        let _ = writeln!(
            self.rust,
            "{}\npub unsafe fn generic_{shim}<{}>(out: *mut u8{addresses}) {{ unsafe {{
    {}{read}match {} {{ r => {{ {}out.cast::<{rust_ret}>().write({give}) }} }}
}} }}",
            f.check
                .replacen("fn check_", &format!("fn check{}_", self.count), 1),
            bounds.join(", "),
            if f.waits || f.enters {
                "let _in = enter(); "
            } else {
                ""
            },
            if f.waits {
                format!("wait({call})")
            } else {
                call
            },
            bind(&f.ret, Lang::Rust, "r", &names, &mut m),
        );
        let arguments: Vec<_> = (keys.iter().cloned())
            .chain(types.iter().map(|t| t.name.clone()))
            .collect();
        let call = format!(
            "{}({})",
            applied(&format!("generic::{shim}"), &arguments),
            calls.join(", ")
        );
        let ret = match &f.ret {
            Form::Unit => String::new(),
            Form::Text { of, key: None, .. } => format!(" -> &{}", slice(*of)),
            _ => format!(" -> {}", f.ret.proverb()),
        };
        let end = match wires.is_empty() {
            true if f.ret == Form::Unit => format!("{call};"),
            true => format!("{call};\n        {}", f.ret.lift(Lang::Proverb, &got)),
            false => format!(
                "let r = {call};\n        {}",
                f.ret.lift(Lang::Proverb, &got)
            ),
        };
        let of_call: Vec<_> = keys.iter().filter(|k| !own.contains(k)).cloned().collect();
        format!(
            "    pub fn {}{}({}){ret} needs({alive}) {{\n        {before}{end}\n    }}\n",
            f.name,
            declared(&of_call, &f.types.iter().collect::<Vec<_>>()),
            params.join(", ")
        )
    }

    /// What stands for the type `of` that Rust chose, whichever it is
    /// (`rust.generic.picked`), or for one that belongs to it. `root` has the
    /// trait for which the type was chosen, and `traits` are those that this one
    /// has, with what is known of their associated types.
    fn stand_in(
        &mut self,
        facts: &Facts,
        root: &str,
        path: &str,
        name: &str,
        of: &str,
        traits: &[(String, Vec<(String, String)>)],
    ) {
        let me = format!("Pick_{name}");
        let _ = writeln!(self.table, "picked\t{PACKAGE}::{me}\t{root}\t{path}\t{of}");
        let _ = writeln!(
            self.api,
            "
// Stands for a type that Rust chose, whichever it is (`rust.generic.picked`). It is
// where the value is, and the functions for its type.
pub struct {me} {{ at: Ptr<c_void>, all: Ptr<c_void> }}
impl Drop for {me} {{
    type Needs = Rust;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{ generic::lose(&mut self) }}
}}"
        );
        for (one, known) in traits {
            let all = &facts.members[one];
            let mut bodies = self.bodies[one].clone();
            let mut parts = String::new();
            for part in &all.parts {
                let own = &part.of.name;
                let is = match known.iter().find(|(x, _)| x == own) {
                    Some((_, is)) => is.clone(),
                    None => format!("Pick_{name}_{own}"),
                };
                let _ = writeln!(parts, "    type {own} = {is};");
                bodies = in_place(&bodies, &format!("Self0::{own}"), &is);
            }
            let bodies = in_place(&bodies, "Self0", &me);
            let _ = writeln!(self.api, "impl {one} for {me} {{\n{parts}{bodies}}}");
        }
        for (one, known) in traits {
            let all = &facts.members[one];
            for part in &all.parts {
                let own = &part.of.name;
                if known.iter().any(|(x, _)| x == own) {
                    continue;
                }
                let name = format!("{name}_{own}");
                let traits = part.of.traits.iter().map(|(of, _)| {
                    let fixed = part.fixed.iter().filter(|(x, ..)| x == of);
                    let fixed = fixed.map(|(_, x, to)| {
                        let to = match to.strip_prefix("Self0::") {
                            Some(own) => standing(known, me.as_str(), own),
                            None => in_place(to, "Self0", &me),
                        };
                        (x.clone(), to)
                    });
                    (of.clone(), fixed.collect())
                });
                let traits: Vec<_> = traits.collect();
                let of = format!("<{of} as {}>::{own}", all.rust);
                self.stand_in(facts, root, path, &name, &of, &traits);
            }
        }
    }

    /// A trait that a program can implement (`rust.generic.implement`): its
    /// declaration, how Proverb uses what Rust implements, and how Rust uses
    /// what the program implements.
    fn implementable(&mut self, name: &str, of: &Trait) {
        let (mut declared, mut bodies) = (String::new(), String::new());
        let (mut uses, mut template, mut all) = (vec![], String::new(), BTreeSet::new());
        for part in &of.parts {
            let _ = writeln!(
                declared,
                "    type {};",
                in_place(&part.proverb(), "Self0", "Self")
            );
        }
        for m in &of.members {
            let f = &m.function;
            let text = self
                .generic_function(f, &[], &f.on)
                .replacen("pub fn ", "fn ", 1);
            let head = text.split(" {\n").next().unwrap();
            let _ = writeln!(declared, "{};", in_place(head, "Self0", "Self"));
            bodies += &text;
            if !of.parts.is_empty() {
                continue;
            }
            let by = format!("use{}_{}", self.count, f.name);
            uses.push(format!(
                "{PACKAGE}::generic::{by}:{}",
                self.used(name, f, &by, &m.picked)
            ));
            let _ = write!(
                template,
                "{}\u{2}{}\u{3} ",
                m.header,
                in_place(&self.used_by_rust(f, &by, &m.picked), "Self0", "Self")
            );
            all.extend(m.picked.iter().map(|(_, of)| of.clone()));
        }
        let _ = writeln!(
            self.api,
            "\n/// The trait `{}` of Rust.\npub trait {name}: ?Send {{\n{declared}}}",
            of.rust
        );
        self.bodies.insert(name.into(), bodies);
        if !of.parts.is_empty() {
            return;
        }
        let picked: Vec<_> = all.iter().cloned().collect();
        let _ = writeln!(
            self.table,
            "trait\t{PACKAGE}::{name}\t{}\t{}\t{}\t{template}",
            of.rust,
            uses.join(","),
            picked.join(",")
        );
        self.picked.extend(all);
    }

    /// The trait for closures of one type (`rust.generic.kept`): its
    /// declaration, and how Rust calls a value that has it.
    fn callable(&mut self, name: &str, of: &Call) {
        let f = &of.function;
        let params = (f.args.iter().skip(1)).filter_map(|a| match a {
            Arg::Plain(p) => Some(format!(", {}", parameter(p, false).0)),
            Arg::Call(_) => None,
        });
        let Some(Arg::Plain(me)) = f.args.first() else {
            unreachable!("it has `self`")
        };
        let ret = match &f.ret {
            Form::Unit => String::new(),
            ret => format!(" -> {}", ret.proverb()),
        };
        let (given, decided) = f.on[1..].split_at(of.given);
        let types: Vec<_> = given.iter().map(TypeParam::proverb).collect();
        let (mut ret, mut outputs) = (ret, String::new());
        for (i, t) in decided.iter().enumerate() {
            let name = output(i);
            ret = in_place(&ret, &t.name, &format!("Self::{name}"));
            let bounds = t.proverb().replacen(&t.name, &name, 1);
            let _ = writeln!(outputs, "    type {bounds};");
        }
        let _ = writeln!(
            self.api,
            "\n/// A closure that Rust has as `{}({}) -> {}`.\npub trait {}: ?Send {{\n{outputs}    fn call({}{}){ret} needs(&Rust);\n}}",
            of.kind,
            of.inputs.join(", "),
            of.output,
            applied(name, &types),
            parameter(me, true).0,
            params.collect::<String>()
        );
        let by = format!("use{}_call", self.count);
        let count = self.used(name, f, &by, &[]);
        let names: String = (1..=of.inputs.len()).map(|i| format!("a{i}, ")).collect();
        let inputs: String = of.inputs.iter().map(|x| format!("{x}, ")).collect();
        let lives: Vec<_> = (1..=of.lives).map(|i| format!("'f{i}")).collect();
        let body = self.used_by_rust(f, &by, &[]);
        let _ = writeln!(
            self.table,
            "call\t{PACKAGE}::{name}\t{}\t{PACKAGE}::generic::{by}:{count}\t{}\t{}\t({inputs})\t{}\t{}",
            of.kind,
            of.params.join(","),
            applied("", &lives),
            of.output,
            format_args!("let ({names}) = all; {body}")
        );
        self.count += 1;
    }

    /// The function of Proverb that Rust calls for a member of an
    /// implementation, and how many values it takes. Only plain values and
    /// types that both sides know cross.
    fn used(&mut self, of: &str, f: &Function, by: &str, picked: &[(String, String)]) -> usize {
        let mut made = String::new();
        let (mut params, mut given) = (vec![], vec![]);
        for (i, a) in f.args.iter().enumerate() {
            let Arg::Plain(p) = a else {
                unreachable!("its members take no closure")
            };
            match &p.form {
                Form::WholeRef {
                    proverb, exclusive, ..
                } => {
                    let by = if *exclusive { "&mut " } else { "&" };
                    params.push(format!("p{i}: {by}{proverb}"));
                    given.push(format!("{by}p{i}"));
                }
                Form::Whole { proverb, .. } => {
                    params.push(format!("p{i}: {proverb}"));
                    given.push(format!("p{i}"));
                }
                form => {
                    let wires = form.wires();
                    let names: Vec<_> = (0..wires.len()).map(|j| format!("p{i}_{j}")).collect();
                    for (w, x) in wires.iter().zip(&names) {
                        params.push(format!("{x}: {}", w.proverb()));
                    }
                    let value = form.lift(Lang::Proverb, &names);
                    given.push(match form {
                        Form::Text { .. } => format!("&{value}"),
                        Form::Copied(x) if matches!(**x, Form::Text { .. }) => format!("&{value}"),
                        // only a place can be lent
                        Form::Copied(_) => {
                            let _ = write!(made, "let p{i} = {value}; ");
                            format!("&p{i}")
                        }
                        _ => value,
                    });
                }
            }
        }
        let call = match f.method {
            true => format!("p0.{}({})", f.name, given[1..].join(", ")),
            false => format!("Self0::{}({})", f.name, given.join(", ")),
        };
        let (names, ret, give) = self.parts(&f.ret, Lang::Proverb);
        let mut n = 0;
        let ret = match names.is_empty() {
            true => String::new(),
            false => format!(" -> {ret}"),
        };
        let body = match names.is_empty() {
            true => format!("{call};"),
            false => format!(
                "{}{give}",
                bind(&f.ret, Lang::Proverb, &call, &names, &mut n)
            ),
        };
        let mut text = format!(
            "// Rust calls it for an implementation of `{of}`.
fn {by}<{}>({}){ret} needs(&Rust) {{ {made}{body} }}
",
            (f.on.iter().map(TypeParam::proverb).collect::<Vec<_>>()).join(", "),
            params.join(", ")
        );
        for (p, one) in picked {
            text = text.replace(&format!("{p}::"), &format!("Pick_{one}_"));
            text = in_place(&text, p, &format!("Pick_{one}"));
        }
        self.generic += &text.replace("generic::", "");
        params.len()
    }

    /// The names for the parts of a result, their type together, and the value.
    fn parts(&mut self, ret: &Form, lang: Lang) -> (Vec<String>, String, String) {
        let wires = ret.wires();
        let names: Vec<_> = (0..wires.len()).map(|j| format!("a{j}")).collect();
        let types: Vec<_> = (wires.iter())
            .map(|w| match lang {
                Lang::Rust => w.rust(),
                Lang::Proverb => w.proverb(),
            })
            .collect();
        match &names[..] {
            [] => (names, "()".into(), "()".into()),
            [one] => (names.clone(), types[0].clone(), one.clone()),
            _ => {
                self.many.insert(wires.len());
                let many = format!("Many{}", wires.len());
                let give = format!("{many} {{ {} }}", names.join(", "));
                (names, applied(&many, &types), give)
            }
        }
    }

    /// What the member does in Rust: it calls that function. `@` stands for the
    /// number of the type.
    fn used_by_rust(&mut self, f: &Function, by: &str, picked: &[(String, String)]) -> String {
        let (mut before, mut after, mut given) = (String::new(), String::new(), vec![]);
        let mut n = 0;
        let many = |one: &str| {
            let same = f.args.iter().filter(|a| match a {
                Arg::Plain(p) => match &p.form {
                    Form::WholeRef { proverb, .. } | Form::Whole { proverb, .. } => proverb == one,
                    _ => false,
                },
                Arg::Call(_) => false,
            });
            same.count() > 1
        };
        for (i, a) in f.args.iter().enumerate() {
            let Arg::Plain(p) = a else {
                unreachable!("its members take no closure")
            };
            let value = match i == 0 && f.method {
                true => "self".to_string(),
                false => format!("a{i}"),
            };
            if let Form::WholeRef {
                exclusive,
                proverb,
                rust,
                ..
            } = &p.form
            {
                let by = if *exclusive { "*mut" } else { "*const" };
                if viewed(rust).is_some() {
                    let of = if *exclusive { "of_mut" } else { "of" };
                    let _ = write!(before, "let mut in_{i} = View::{of}({value}); ");
                    given.push(format!("(&raw mut in_{i}).cast::<u8>()"));
                    continue;
                }
                let at = format!("({value} as {by} _) as *mut u8");
                given.push(match picked.iter().find(|(p, _)| p == proverb) {
                    // the record lives until the member returns
                    Some((_, of)) => {
                        let _ = write!(
                            before,
                            "let mut in_{i} = Chosen {{ at: {at}, all: Table_{of}::<{proverb}>::ALL.as_ptr() }}; "
                        );
                        // the program could swap the record with that of a value
                        // that it owns, so the value moves into one for the call
                        if *exclusive {
                            let moves = match many(proverb) {
                                true => "true".to_string(),
                                false => format!("Table_{of}::<{proverb}>::OWNED"),
                            };
                            let _ = write!(
                                before,
                                "if {moves} {{ in_{i}.at = unsafe {{ boxed(({at}).cast::<{proverb}>().read()) }}; }} "
                            );
                            let _ = write!(
                                after,
                                "if {moves} {{ ({at}).cast::<{proverb}>().write(unboxed(in_{i}.at)); }} "
                            );
                        }
                        format!("(&raw mut in_{i}).cast::<u8>()")
                    }
                    None => at,
                });
                continue;
            }
            let wires = p.form.wires();
            let names: Vec<_> = (0..wires.len()).map(|j| format!("w{i}_{j}")).collect();
            before += &bind(&p.form, Lang::Rust, &value, &names, &mut n);
            given.extend(
                (names.iter()).map(|x| format!("(&raw const {x}).cast_mut().cast::<u8>()")),
            );
        }
        let (names, ret, _) = self.parts(&f.ret, Lang::Rust);
        let got: Vec<_> = match names.len() {
            1 => vec!["r".to_string()],
            _ => names.iter().map(|x| format!("r.{x}")).collect(),
        };
        let of = vec!["*mut u8"; given.len() + 1].join(", ");
        let given: String = given.iter().map(|x| format!(", {x}")).collect();
        let text = format!(
            "{before}let f = USES@_{by}.load(Relaxed); assert!(!f.is_null()); let mut out = MaybeUninit::<{ret}>::uninit(); unsafe {{ let f: unsafe extern \"C\" fn({of}) = std::mem::transmute(f); f(out.as_mut_ptr().cast(){given}); {after}let r = out.assume_init(); {} }}",
            f.ret.lift(Lang::Rust, &got)
        );
        modes(&text, |name| {
            let one = picked.iter().find(|(p, _)| p == name);
            one.map(|(p, of)| format!("Table_{of}::<{p}>"))
        })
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
        let params = f.args.iter().filter_map(|a| match a {
            Arg::Plain(p) => Some(&p.form),
            Arg::Call(_) => None,
        });
        if !f.types.is_empty() || params.chain([&f.ret]).any(Form::whole) {
            return self.generic_function(f, own, &[]);
        }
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
                    let (param, value) = parameter(p, i == 0 && f.method);
                    params.push(param);
                    let name = match i == 0 && f.method {
                        true => "me".to_string(),
                        false => p.name.clone(),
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
            Some((roots, _)) => roots.iter().map(|r| root(r)).collect(),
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
        if !self.bodies.contains_key(&call.of) {
            self.traits.insert(
                call.of.clone(),
                format!("pub trait {} {{\n{methods}}}\n\n", call.of),
            );
        }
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

/// A permission as a function asks for it.
fn root(name: &str) -> String {
    match name {
        "Suspend" => "&mut Suspend".into(),
        name => format!("&{name}"),
    }
}

/// The Proverb parameter, and its value.
fn parameter(p: &Param, is_self: bool) -> (String, String) {
    let lent = |k: &str, exclusive: bool, of: String| {
        let by = if exclusive { "RefMut" } else { "Ref" };
        format!("{by}<{k}, {of}>")
    };
    let by = if p.mode == "&mut" { "&mut " } else { p.mode };
    if is_self {
        return match &p.form {
            Form::Lent {
                name,
                keys,
                key: Some(k),
                exclusive,
                ..
            } => (
                format!("this: {}", lent(k, *exclusive, applied(name, keys))),
                "this".into(),
            ),
            Form::WholeRef { key: Some(_), .. } => {
                (format!("this: {}", p.form.proverb()), "this".into())
            }
            _ => (format!("{by}self"), "self".into()),
        };
    }
    let name = &p.name;
    let (of, key, exclusive) = match &p.form {
        Form::Text { of, key, .. } => (slice(*of), key, false),
        Form::Copied(x) if matches!(**x, Form::Text { .. }) => ("str".into(), &None, false),
        Form::Lent {
            name,
            keys,
            key,
            exclusive,
            ..
        } => (applied(name, keys), key, *exclusive),
        Form::WholeRef {
            proverb, key: None, ..
        } => (proverb.clone(), &None, false),
        _ => (p.form.proverb(), &None, false),
    };
    match key {
        Some(k) => {
            let value = match &p.form {
                Form::Lent { .. } => name.clone(),
                _ => format!("{name}.*"),
            };
            (format!("{name}: {}", lent(k, exclusive, of)), value)
        }
        // `&'static str`, until a reference can say so (RFC 0227)
        None if p.mode == "'static" => (format!("{name}: Static<{of}>"), format!("{name}.*")),
        None => (format!("{name}: {by}{of}"), name.clone()),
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

/// What the package is called in the program.
const PACKAGE: &str = "rust";

const MADE: &str = "// Printed by the Proverb compiler from what rustc says. Do not edit.\n";

const RUST: &str = "//! Printed by the Proverb compiler. Do not edit.
#![feature(fn_traits, unboxed_closures)]
#![allow(dead_code, unused_unsafe, unused_variables, unreachable_code, unreachable_patterns, unused_parens, unused_braces, non_camel_case_types, clippy::all)]
use std::ffi::c_void;
use std::mem::{ManuallyDrop, MaybeUninit};

#[cfg(not(panic = \"abort\"))]
compile_error!(\"a panic of Rust has to end a Proverb program, so RUSTFLAGS can't set `panic`\");

/// A value and its bytes are the same. What is padding in it stays unknown.
fn to_bytes<T, B>(x: T) -> B {
    const { assert!(size_of::<T>() == size_of::<B>()) }
    unsafe { std::mem::transmute_copy(&ManuallyDrop::new(x)) }
}
unsafe fn from_bytes<T, B>(x: B) -> T {
    const { assert!(size_of::<T>() == size_of::<B>()) }
    unsafe { std::mem::transmute_copy(&ManuallyDrop::new(x)) }
}
/// Makes a value of Rust from another, as `BigUint::from(12u32)` does.
fn from_value<P, T: Into<P>>(value: T) -> P { value.into() }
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
impl<T> View<T> {
    fn of(all: &[T]) -> Self { View { ptr: all.as_ptr().cast_mut(), len: all.len() } }
    fn of_mut(all: &mut [T]) -> Self { View { ptr: all.as_mut_ptr(), len: all.len() } }
    // one without elements may have no address in Proverb
    fn at(&self) -> *mut T { if self.len == 0 { std::ptr::dangling_mut() } else { self.ptr } }
    unsafe fn get<'a>(self) -> &'a [T] { unsafe { std::slice::from_raw_parts(self.at(), self.len) } }
    unsafe fn get_mut<'a>(self) -> &'a mut [T] { unsafe { std::slice::from_raw_parts_mut(self.at(), self.len) } }
}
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

/// How a value crosses in generic code: as it is, or for a type that Rust chose
/// as a record, which says where it is and has the functions for its type.
const MODES: &str = "pub trait Mode {
    type Of<T>;
    fn put<T>(x: T) -> Self::Of<T>;
    unsafe fn take<T>(x: Self::Of<T>) -> T;
    unsafe fn at<T>(p: *mut u8) -> *mut T;
}
pub struct Plain;
impl Mode for Plain {
    type Of<T> = T;
    fn put<T>(x: T) -> T { x }
    unsafe fn take<T>(x: T) -> T { x }
    unsafe fn at<T>(p: *mut u8) -> *mut T { p.cast() }
}
#[derive(Clone, Copy)]
pub struct Entry(pub *const ());
unsafe impl Sync for Entry {}
#[repr(C)]
pub struct Chosen { pub at: *mut u8, pub all: *const Entry }
pub fn boxed<T>(x: T) -> *mut u8 { Box::into_raw(Box::new(x)).cast() }
pub unsafe fn unboxed<T>(at: *mut u8) -> T { unsafe { *Box::from_raw(at.cast::<T>()) } }
";
