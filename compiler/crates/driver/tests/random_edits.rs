//! RFC 0056's randomized edit test (R3): a package is edited at random,
//! step by step. After each edit an incremental check under
//! `--verify-incremental` must report no reused result that differs from a
//! fresh one, and must print what a check from an empty cache prints.
//!
//! `PROVERB_EDIT_SEEDS` and `PROVERB_EDIT_STEPS` run more of it locally,
//! and `PROVERB_EDIT_FIRST` is the first seed.
//!
//! The second test drives one live session through such edits. The session
//! keeps every stage's result in memory and patches it, down to the program
//! that runs the tests. After each edit it must report what a session that
//! has seen no other revision reports.
//!
//! The third test gives one daemon other commands between such edits, and
//! compares each with a daemon that knows nothing.
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    thread,
    time::Duration,
};

use serde_json::Value;

/// A small deterministic generator (xorshift64*), so a failing seed and
/// step can be replayed.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

#[derive(Clone)]
struct Function {
    name: String,
    params: Vec<String>,
    constant: u32,
    /// the functions it calls, by name
    calls: Vec<String>,
    /// a struct it builds and calls `get` on, by name
    method: Option<String>,
    /// what else its body does, in a package that runs
    extras: Vec<Extra>,
}

/// Parts of a body that lean on more than signatures.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(not(unix), expect(dead_code, reason = "for live sessions"))]
enum Extra {
    /// the length of a text
    Text(usize),
    /// the static of its module
    Static,
    /// a sum that needs a proof
    Proof,
    /// a closure passed to the function of its module that calls one
    Closure,
    /// the generic function of its module
    Generic,
    /// an error in the parser, a name, a type, a proof or the lowering
    Error(usize),
}

/// `#` stands for the number of the module.
const ERRORS: [&str; 5] = [
    "let e = ; ",
    "let e = nowhere(1u32); ",
    "let e: u32 = true; ",
    "let e = 4294967295u32 + 1u32; ",
    "let limit = LIMIT#; let e = peek#(&limit); ",
];

#[derive(Clone)]
struct Struct {
    name: String,
    fields: usize,
}

/// `impl <trait> for <struct>`, both by name, and the constant `get` adds.
#[derive(Clone)]
struct Impl {
    trait_name: String,
    struct_name: String,
    constant: u32,
    /// what its own `twice` gives, in place of the trait's default
    twice: Option<u32>,
}

/// One module of the package. Every name is unique in the package.
#[derive(Clone, Default)]
struct Module {
    functions: Vec<Function>,
    structs: Vec<Struct>,
    traits: Vec<String>,
    impls: Vec<Impl>,
    /// the value of its static
    limit: u32,
    /// comment lines before its declarations
    comments: usize,
    /// a comment inside its generic function
    note: usize,
}

struct Package {
    modules: Vec<Module>,
    fresh: usize,
    /// Whether its tests run. Then no function may call itself, by any
    /// route, and sums wrap.
    runs: bool,
    /// Whether its modules hold a specification with its implementation.
    stated: bool,
}

impl Package {
    fn new(random: &mut Random, runs: bool) -> Self {
        let mut package = Package {
            modules: vec![Module::default(); 3],
            fresh: 0,
            runs,
            stated: false,
        };
        for m in 0..package.modules.len() {
            let name = package.name("T");
            package.modules[m].traits.push(name);
            let name = package.name("S");
            package.modules[m].structs.push(Struct { name, fields: 1 });
            for _ in 0..3 {
                package.add_function(random, m);
            }
        }
        package.add_impl(random);
        package
    }

    fn name(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    fn functions(&self) -> Vec<(usize, usize)> {
        (0..self.modules.len())
            .flat_map(|m| (0..self.modules[m].functions.len()).map(move |f| (m, f)))
            .collect()
    }

    fn function_names(&self) -> Vec<String> {
        self.modules
            .iter()
            .flat_map(|m| m.functions.iter().map(|f| f.name.clone()))
            .collect()
    }

    fn add_function(&mut self, random: &mut Random, m: usize) {
        let name = self.name("f");
        let names = self.function_names();
        let calls = if names.is_empty() || random.chance(30) {
            vec![]
        } else {
            vec![names[random.below(names.len())].clone()]
        };
        let params = (0..random.below(3)).map(|_| self.name("p")).collect();
        let constant = random.below(100) as u32;
        self.modules[m].functions.push(Function {
            name,
            params,
            constant,
            calls,
            method: None,
            extras: vec![],
        });
    }

    fn add_impl(&mut self, random: &mut Random) {
        let traits: Vec<String> = self.modules.iter().flat_map(|m| m.traits.clone()).collect();
        let structs: Vec<String> = self
            .modules
            .iter()
            .flat_map(|m| m.structs.iter().map(|s| s.name.clone()))
            .collect();
        let trait_name = traits[random.below(traits.len())].clone();
        let struct_name = structs[random.below(structs.len())].clone();
        // `get` stays unambiguous in a package that runs.
        let mut impls = self.modules.iter().flat_map(|m| &m.impls);
        if self.runs && impls.any(|i| i.struct_name == struct_name) {
            return;
        }
        let m = random.below(self.modules.len());
        let constant = random.below(10) as u32;
        self.modules[m].impls.push(Impl {
            trait_name,
            struct_name,
            constant,
            twice: None,
        });
    }

    /// Whether `from` calls `to`, by any route.
    fn reaches(&self, from: &str, to: &str) -> bool {
        let mut seen = vec![from];
        let mut next = 0;
        while let Some(&name) = seen.get(next) {
            if name == to {
                return true;
            }
            next += 1;
            for f in self.modules.iter().flat_map(|m| &m.functions) {
                if f.name == name {
                    for call in &f.calls {
                        if !seen.contains(&call.as_str()) {
                            seen.push(call);
                        }
                    }
                }
            }
        }
        false
    }

    /// One edit of a package that runs. An error is mended soon, so most
    /// revisions run their tests.
    #[cfg(unix)]
    fn live_edit(&mut self, random: &mut Random) -> String {
        let wrong = |e: &Extra| matches!(e, Extra::Error(_));
        let broken = (self.modules.iter_mut())
            .flat_map(|m| &mut m.functions)
            .find(|f| f.extras.iter().any(wrong));
        if let Some(function) = broken
            && random.chance(70)
        {
            function.extras.retain(|e| !wrong(e));
            return "mend an error".into();
        }
        let functions = self.functions();
        let (m, f) = functions[random.below(functions.len())];
        let module = &mut self.modules[m];
        let extras = &mut module.functions[f].extras;
        match random.below(24) {
            0 => {
                module.limit += 1;
                "change a static".into()
            }
            1 => {
                module.comments = random.below(4);
                "move a module's lines".into()
            }
            2 => {
                module.note += 1;
                "change a generic body".into()
            }
            3 => {
                let kind = random.below(ERRORS.len());
                extras.push(Extra::Error(kind));
                format!("make error {kind}")
            }
            n @ 4..12 => {
                let extra = match n {
                    4 | 5 => Extra::Text(random.below(4)),
                    6 | 7 => Extra::Static,
                    8 | 9 => Extra::Proof,
                    10 => Extra::Closure,
                    _ => Extra::Generic,
                };
                if let Some(i) = extras.iter().position(|e| *e == extra) {
                    extras.remove(i);
                    "make a body do less".into()
                } else {
                    extras.push(extra);
                    "make a body do more".into()
                }
            }
            _ => self.edit(random),
        }
    }

    /// One random edit. Edits may leave the package with errors; those
    /// must be reported the same way as well.
    fn edit(&mut self, random: &mut Random) -> String {
        let functions = self.functions();
        let (m, f) = functions[random.below(functions.len())];
        match random.below(14) {
            0 => {
                self.modules[m].functions[f].constant += 1;
                "change a body".into()
            }
            1 => {
                let function = &mut self.modules[m].functions[f];
                if function.params.is_empty() {
                    return "nothing".into();
                }
                let p = random.below(function.params.len());
                function.params[p] = format!("{}x", function.params[p]);
                "rename a parameter".into()
            }
            2 => {
                let name = self.name("p");
                self.modules[m].functions[f].params.push(name);
                "add a parameter (callers follow)".into()
            }
            3 => {
                let m = random.below(self.modules.len());
                self.add_function(random, m);
                "add a function".into()
            }
            4 => {
                if functions.len() <= 2 {
                    return "nothing".into();
                }
                let gone = self.modules[m].functions.remove(f).name;
                for module in &mut self.modules {
                    for function in &mut module.functions {
                        function.calls.retain(|name| *name != gone);
                    }
                }
                "remove a function (callers follow)".into()
            }
            5 => {
                let names = self.function_names();
                let callee = names[random.below(names.len())].clone();
                if self.runs && self.reaches(&callee, &self.modules[m].functions[f].name) {
                    return "nothing".into();
                }
                self.modules[m].functions[f].calls.push(callee);
                "add a call".into()
            }
            6 => {
                self.modules[m].functions[f].calls.pop();
                "remove a call".into()
            }
            7 => {
                let module = random.below(self.modules.len());
                let structs = &mut self.modules[module].structs;
                let s = random.below(structs.len());
                if structs[s].fields > 0 && random.chance(50) {
                    structs[s].fields -= 1;
                    "remove a field".into()
                } else {
                    structs[s].fields += 1;
                    "add a field".into()
                }
            }
            8 => {
                let module = random.below(self.modules.len());
                if self.modules[module].impls.is_empty() || random.chance(60) {
                    self.add_impl(random);
                    "add an implementation".into()
                } else {
                    let i = random.below(self.modules[module].impls.len());
                    self.modules[module].impls.remove(i);
                    "remove an implementation".into()
                }
            }
            9 => {
                let function = &mut self.modules[m].functions[f];
                if function.method.take().is_some() {
                    return "remove a method call".into();
                }
                let impls: Vec<String> = self
                    .modules
                    .iter()
                    .flat_map(|m| m.impls.iter().map(|i| i.struct_name.clone()))
                    .collect();
                if impls.is_empty() {
                    return "nothing".into();
                }
                self.modules[m].functions[f].method =
                    Some(impls[random.below(impls.len())].clone());
                "add a method call".into()
            }
            10 => {
                let new = self.name("g");
                let old = std::mem::replace(&mut self.modules[m].functions[f].name, new.clone());
                for module in &mut self.modules {
                    for function in &mut module.functions {
                        for call in &mut function.calls {
                            if *call == old {
                                call.clone_from(&new);
                            }
                        }
                    }
                }
                "rename a function (callers follow)".into()
            }
            11 => {
                let module = &mut self.modules[m];
                let other = random.below(module.functions.len());
                module.functions.swap(f, other);
                "reorder functions".into()
            }
            12 => {
                let mut impls: Vec<&mut Impl> =
                    self.modules.iter_mut().flat_map(|m| &mut m.impls).collect();
                if impls.is_empty() {
                    return "nothing".into();
                }
                let i = random.below(impls.len());
                if impls[i].twice.take().is_some() {
                    return "leave a method to its default".into();
                }
                impls[i].twice = Some(random.below(100) as u32);
                "override a default method".into()
            }
            _ => {
                let function = self.modules[m].functions.remove(f);
                let to = random.below(self.modules.len());
                self.modules[to].functions.push(function);
                "move a function to another module".into()
            }
        }
    }

    fn module_of(&self, name: &str) -> Option<usize> {
        self.modules.iter().position(|m| {
            m.functions.iter().any(|f| f.name == name)
                || m.structs.iter().any(|s| s.name == name)
                || m.traits
                    .iter()
                    .any(|t| t == name || name.strip_prefix("via") == Some(t))
        })
    }

    fn params_of(&self, name: &str) -> usize {
        self.modules
            .iter()
            .flat_map(|m| &m.functions)
            .find(|f| f.name == name)
            .map_or(0, |f| f.params.len())
    }

    fn fields_of(&self, name: &str) -> usize {
        self.modules
            .iter()
            .flat_map(|m| &m.structs)
            .find(|s| s.name == name)
            .map_or(0, |s| s.fields)
    }

    /// A specification and its implementation, which has a closure and
    /// functions of its own.
    fn stated(&self, m: usize) -> String {
        let Module { limit, note, .. } = self.modules[m];
        let (more, call) = match note % 2 {
            0 => (String::new(), "x"),
            _ => ("fn more(x: u32) -> u32 { x }\n".into(), "more(x)"),
        };
        format!(
            "spec mod s{m} {{ pub fn stated(x: u32) -> u32; }}\n\
             impl mod s{m} {{\n\
             fn stated(x: u32) -> u32 {{\n\
             super::apply{m}([x] |y| y.wrapping_add(x).wrapping_add({limit}u32), held({call})) }}\n\
             fn held(x: u32) -> u32 {{ x.wrapping_add({note}u32) }}\n{more}}}\n"
        )
    }

    fn render(&self, m: usize) -> String {
        let module = &self.modules[m];
        let add = |sum: String, term: &str| {
            if self.runs {
                format!("{sum}.wrapping_add({term})")
            } else {
                format!("{sum} + {term}")
            }
        };
        let mut imports: Vec<(usize, String)> = Vec::new();
        let mut import = |name: &str| {
            if let Some(owner) = self.module_of(name)
                && owner != m
                && !imports.iter().any(|(_, n)| n == name)
            {
                imports.push((owner, name.to_string()));
            }
        };
        let mut body = "// one more line\n".repeat(module.comments);
        // Before the declarations of one module, and after those of others.
        let stated = if self.stated {
            self.stated(m)
        } else {
            String::new()
        };
        if m == 0 {
            body += &stated;
        }
        if self.runs {
            body += &format!(
                "static LIMIT{m}: u32 = {};\n\
                 fn same{m}<T: ?Discard>(x: T) -> T {{\n// {}\nx }}\n\
                 fn apply{m}(f: |u32| -> u32, n: u32) -> u32 {{ f(n) }}\n\
                 trait At{m} {{ fn at(&self) -> &u32; }}\n\
                 impl At{m} for u32 {{ fn at(&self) -> &u32 {{ self }} }}\n\
                 fn peek{m}<T: At{m}>(p: &T) -> u32 {{ *p.at() }}\n",
                module.limit, module.note
            );
        }
        for s in &module.structs {
            let fields: Vec<String> = (0..s.fields).map(|i| format!("pub f{i}: u32")).collect();
            body += &format!("pub struct {} {{ {} }}\n", s.name, fields.join(", "));
        }
        for t in &module.traits {
            body += &format!(
                "pub trait {t} {{ fn get(&self) -> u32; \
                 fn twice(&self) -> u32 {{ self.get().wrapping_mul(2u32) }} }}\n\
                 pub fn via{t}<A: {t}>(x: &A) -> u32 {{ x.twice() }}\n"
            );
        }
        for i in &module.impls {
            import(&i.trait_name);
            import(&i.struct_name);
            let constant = format!("{}u32", i.constant);
            let value = if self.fields_of(&i.struct_name) > 0 {
                add("self.f0".into(), &constant)
            } else {
                constant
            };
            let own = |n| format!("fn twice(&self) -> u32 {{ {n}u32 }} ");
            let own = i.twice.map(own).unwrap_or_default();
            body += &format!(
                "impl {} for {} {{ fn get(&self) -> u32 {{ {value} }} {own}}}\n",
                i.trait_name, i.struct_name
            );
        }
        for f in &module.functions {
            let params: Vec<String> = f.params.iter().map(|p| format!("{p}: u32")).collect();
            let mut value = format!("{}u32", f.constant);
            let mut lets = String::new();
            for p in &f.params {
                value = add(value, p);
            }
            for callee in &f.calls {
                import(callee);
                let args = vec!["1u32"; self.params_of(callee)].join(", ");
                value = add(value, &format!("{callee}({args})"));
            }
            if let Some(s) = &f.method {
                import(s);
                let impls = self.modules.iter().flat_map(|m| &m.impls);
                for i in impls.filter(|i| i.struct_name == *s) {
                    import(&i.trait_name);
                    let via = format!("via{}", i.trait_name);
                    import(&via);
                    value = add(value, &format!("{via}(&v)"));
                }
                let fields: Vec<String> = (0..self.fields_of(s))
                    .map(|i| format!("f{i}: 2u32"))
                    .collect();
                lets += &format!("let v = {s} {{ {} }}; ", fields.join(", "));
                value = add(value, "v.get()");
            }
            for extra in &f.extras {
                let term = match extra {
                    Extra::Text(n) => format!("u32::truncate(\"{}\".len())", "text".repeat(*n)),
                    Extra::Static => format!("LIMIT{m}"),
                    Extra::Proof => format!("({}u32 + 1u32)", f.constant),
                    Extra::Closure => {
                        format!("apply{m}([] |x| x.wrapping_add({}u32), 1u32)", f.constant)
                    }
                    Extra::Generic => format!("same{m}<u32>({}u32)", f.constant),
                    Extra::Error(kind) => {
                        lets += &ERRORS[*kind].replace('#', &m.to_string());
                        continue;
                    }
                };
                value = add(value, &term);
            }
            body += &format!(
                "pub fn {}({}) -> u32 {{ {lets}{value} }}\n",
                f.name,
                params.join(", ")
            );
        }
        if self.runs {
            let start = match self.stated {
                true => format!("s{m}::stated(1u32)"),
                false => "1u32".into(),
            };
            let sum = module.functions.iter().fold(start, |sum, f| {
                let args = vec!["1u32"; f.params.len()].join(", ");
                add(sum, &format!("{}({args})", f.name))
            });
            body += &format!(
                "pub fn total{m}() -> u32 {{ {sum} }}\n\
                 #[test] fn report{m}() -> Result<(), u32> {{ Err(total{m}()) }}\n"
            );
        }
        if m > 0 {
            body += &stated;
        }
        imports.sort();
        let mut text = String::new();
        for owner in 0..self.modules.len() {
            let names: Vec<&str> = imports
                .iter()
                .filter(|(o, _)| *o == owner)
                .map(|(_, n)| n.as_str())
                .collect();
            if !names.is_empty() {
                text += &format!("use crate::m{owner}::{{{}}};\n", names.join(", "));
            }
        }
        text + &body
    }

    /// Every file, for the report of a failure.
    fn text(&self) -> String {
        (0..self.modules.len())
            .map(|m| format!("--- m{m}.prvb\n{}", self.render(m)))
            .collect()
    }

    fn write(&self, root: &Path) {
        let src = root.join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(root.join("Proverb.toml"), "[package]\nname = \"edits\"\n").unwrap();
        let lib: String = (0..self.modules.len())
            .map(|m| format!("pub mod m{m};\n"))
            .collect();
        fs::write(src.join("lib.prvb"), lib).unwrap();
        if self.runs {
            let total = (0..self.modules.len()).fold("0u32".into(), |sum: String, m| {
                format!("{sum}.wrapping_add(edits::m{m}::total{m}())")
            });
            let main = format!("fn main() -> u32 {{ {total} }}\n");
            fs::write(src.join("main.prvb"), main).unwrap();
        }
        for m in 0..self.modules.len() {
            let path = src.join(format!("m{m}.prvb"));
            let text = self.render(m);
            // an unchanged file keeps its time, as an editor leaves it
            if fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
                fs::write(path, text).unwrap();
            }
        }
    }
}

fn directory(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "proverb-random-edits-{}-{name}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).unwrap();
    path
}

fn check(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .current_dir(root)
        .env("PROVERB_CACHE_DIR", root.join("cache"))
        .arg("check")
        .args(args)
        .output()
        .unwrap()
}

/// What a check reports, with the package's directory and the timings
/// left out.
fn report(output: &Output, root: &Path) -> (bool, String) {
    let text = String::from_utf8_lossy(&output.stderr).replace(root.to_str().unwrap(), "<root>");
    let report = text.split("compiler timings (").next().unwrap_or_default();
    // the closing summary line moves after the timings
    let report: String = report
        .lines()
        .filter(|line| !line.starts_with("Checked "))
        // On a busy machine the daemon may still get an edit ready.
        .filter(|line| !line.starts_with("Waiting for another command"))
        .map(|line| format!("{line}\n"))
        .collect();
    (output.status.success(), report)
}

/// The typed bodies a check reused and computed, from its timings.
fn typed_bodies(output: &Output) -> (usize, usize) {
    String::from_utf8_lossy(&output.stderr)
        .lines()
        .find_map(
            |line| match line.split_whitespace().collect::<Vec<_>>()[..] {
                ["typed-body", reused, "reused,", computed, "recomputed"] => {
                    Some((reused.parse().ok()?, computed.parse().ok()?))
                }
                _ => None,
            },
        )
        .unwrap_or_default()
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(default)
}

#[test]
fn random_edits_check_the_same_as_a_cold_check() {
    let first = setting("PROVERB_EDIT_FIRST", 1);
    let seeds = setting("PROVERB_EDIT_SEEDS", 2);
    let steps = setting("PROVERB_EDIT_STEPS", 14);
    let (mut reused, mut computed) = (0, 0);
    for seed in first..first + seeds {
        let warm = directory(&format!("{seed}-warm"));
        let cold = directory(&format!("{seed}-cold"));
        let mut random = Random(0x9E37_79B9_7F4A_7C15 ^ seed);
        let mut package = Package::new(&mut random, false);
        let mut edits = Vec::new();
        for step in 0..=steps {
            if step > 0 {
                edits.push(package.edit(&mut random));
            }
            package.write(&warm);
            let _ = fs::remove_dir_all(&cold);
            package.write(&cold);
            let incremental = check(&warm, &["--verify-incremental", "--timings"]);
            if step > 0 {
                let (r, c) = typed_bodies(&incremental);
                reused += r;
                computed += c;
            }
            let fresh = check(&cold, &[]);
            let context = || {
                format!(
                    "seed {seed}, step {step}, edits {edits:?}\n{}",
                    package.text()
                )
            };
            assert_eq!(
                report(&incremental, &warm),
                report(&fresh, &cold),
                "{}",
                context()
            );
        }
        let _ = fs::remove_dir_all(&warm);
        let _ = fs::remove_dir_all(&cold);
    }
    // the edits exercised reuse, and also invalidated entries
    assert!(
        reused > 0 && computed > 0,
        "{reused} reused, {computed} computed"
    );
    eprintln!("typed bodies after edits: {reused} reused, {computed} computed");
}

/// Drop the byte offsets of a diagnostic, and keep its lines and columns.
/// The offsets count the text that closures were lowered into. A package
/// whose first revision has an error stops before that.
fn without_offsets(value: &mut Value) {
    match value {
        Value::Object(fields) => {
            fields.remove("start");
            fields.remove("end");
            fields.values_mut().for_each(without_offsets);
        }
        Value::Array(items) => items.iter_mut().for_each(without_offsets),
        _ => {}
    }
}

/// A `proverb test --session` process over one package.
struct Live {
    child: std::process::Child,
    input: Option<std::process::ChildStdin>,
    lines: std::io::Lines<std::io::BufReader<std::process::ChildStdout>>,
    root: PathBuf,
    /// how much of its log earlier revisions wrote
    read: usize,
}

impl Live {
    fn start(root: &Path) -> Self {
        use std::{io::BufRead, process::Stdio};
        let mut child = Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(root)
            .env("PROVERB_CACHE_DIR", root.join("cache"))
            .args(["test", "--session", "--lib"])
            .args(cfg!(jit).then_some("--jit"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(fs::File::create(root.join("log")).unwrap())
            .spawn()
            .unwrap();
        Live {
            input: child.stdin.take(),
            lines: std::io::BufReader::new(child.stdout.take().unwrap()).lines(),
            child,
            root: root.into(),
            read: 0,
        }
    }

    /// Whether the revision passed, the outcome of each test, and every
    /// diagnostic.
    fn run(&mut self) -> (bool, Vec<String>, String) {
        use std::io::Write;
        writeln!(self.input.as_mut().unwrap(), "run").unwrap();
        let log = || fs::read_to_string(self.root.join("log")).unwrap();
        let (mut outcomes, mut printed) = (Vec::new(), String::new());
        let success = loop {
            let line = self.lines.next().unwrap_or_else(|| panic!("{}", log()));
            let mut row: Value = serde_json::from_str(&line.unwrap()).unwrap();
            match row["event"].as_str() {
                Some("revision-complete") => break row["success"] == true,
                Some("finished") => {
                    outcomes.push(format!("{} {}", row["name"], row["diagnostic"]));
                }
                Some(_) => {}
                None => {
                    without_offsets(&mut row);
                    printed += &format!("{row}\n");
                }
            }
        };
        outcomes.sort();
        let logged = log().split_off(self.read);
        self.read += logged.len();
        printed += &logged;
        let printed = printed.replace(self.root.to_str().unwrap(), "<root>");
        (success, outcomes, printed)
    }

    fn stop(mut self) {
        drop(self.input.take());
        self.child.wait().unwrap();
    }
}

#[test]
fn random_edits_run_the_same_in_a_live_session() {
    let first = setting("PROVERB_EDIT_FIRST", 1);
    let seeds = setting("PROVERB_EDIT_SEEDS", 2);
    let steps = setting("PROVERB_EDIT_STEPS", 14);
    let (mut ran, mut failed) = (0, 0);
    for seed in first..first + seeds {
        let warm = directory(&format!("{seed}-live"));
        let cold = directory(&format!("{seed}-alone"));
        let mut random = Random(0x9E37_79B9_7F4A_7C15 ^ seed);
        let mut package = Package::new(&mut random, true);
        package.stated = seed % 2 == 0;
        let mut edits = Vec::new();
        package.write(&warm);
        let mut live = Live::start(&warm);
        for step in 0..=steps {
            if step > 0 {
                edits.push(package.live_edit(&mut random));
            }
            package.write(&warm);
            let _ = fs::remove_dir_all(&cold);
            package.write(&cold);
            eprintln!(
                "seed {seed}, step {step}: {}",
                edits.last().map_or("start", |e| e)
            );
            let actual = live.run();
            let mut alone = Live::start(&cold);
            let expected = alone.run();
            alone.stop();
            if expected.1.is_empty() {
                failed += 1;
            } else {
                ran += 1;
            }
            assert_eq!(
                actual,
                expected,
                "seed {seed}, step {step}, edits {edits:?}\n{}",
                package.text()
            );
        }
        live.stop();
        let _ = fs::remove_dir_all(&warm);
        let _ = fs::remove_dir_all(&cold);
    }
    eprintln!("{ran} revisions ran their tests, {failed} had an error");
    assert!(ran > failed, "{ran} ran, {failed} had an error");
}

/// A package and the daemon that all commands on it share.
#[cfg(unix)]
struct Served(PathBuf);

#[cfg(unix)]
impl Served {
    /// The exit code of a command, and what it says.
    fn run(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(&self.0)
            .env("PROVERB_CACHE_DIR", self.0.join("cache"))
            .env("PROVERB_DAEMON_IDLE", "600")
            .args(args)
            .output()
            .unwrap();
        let said = |text: &[u8]| {
            let text = String::from_utf8_lossy(text).replace(self.0.to_str().unwrap(), "<root>");
            // On a busy machine the daemon may still get an edit ready.
            let waiting = |line: &&str| line.starts_with("Waiting for another command");
            let mut lines: Vec<_> = text.lines().filter(|line| !waiting(line)).collect();
            // Tests end in any order.
            if args[0] == "test" {
                lines.sort_unstable();
            }
            lines.join("\n")
        };
        (out.status.code(), said(&out.stdout), said(&out.stderr))
    }
}

#[cfg(unix)]
impl Drop for Served {
    fn drop(&mut self) {
        self.run(&["daemon", "stop"]);
        let _ = fs::remove_dir_all(self.0.parent().unwrap());
    }
}

#[cfg(unix)]
#[test]
fn random_edits_give_the_same_through_one_daemon() {
    const COMMANDS: &[&[&str]] = &[
        &["check", "--lib"],
        &["check", "--bin", "edits"],
        &["run"],
        &["run"],
        &["build", "--lib"],
        &["test"],
        &["test", "--lib", "report1"],
        #[cfg(jit)]
        &["test", "--jit"],
        #[cfg(jit)]
        &["test", "--jit", "--skip", "report0"],
    ];
    let first = setting("PROVERB_EDIT_FIRST", 1);
    let seeds = setting("PROVERB_EDIT_SEEDS", 2);
    let steps = setting("PROVERB_EDIT_STEPS", 14);
    let (mut worked, mut failed) = (0, 0);
    for seed in first..first + seeds {
        let mut random = Random(0x9E37_79B9_7F4A_7C15 ^ seed);
        let mut package = Package::new(&mut random, true);
        package.stated = seed % 2 == 0;
        let mut log = Vec::new();
        // Both directories have the same name, as an executable does too.
        let warm = Served(directory(&format!("{seed}-served")).join("p"));
        for step in 0..=steps {
            if step > 0 {
                log.push(package.live_edit(&mut random));
            }
            package.write(&warm.0);
            let command = COMMANDS[random.below(COMMANDS.len())];
            log.push(command.join(" "));
            // The daemon may be ahead, or on its way, or find both together.
            thread::sleep(Duration::from_millis(random.below(4) as u64 * 15));
            let actual = warm.run(command);
            let cold = Served(directory(&format!("{seed}-served-once")).join("p"));
            package.write(&cold.0);
            let expected = cold.run(command);
            if expected.2.contains("error") {
                failed += 1;
            } else {
                worked += 1;
            }
            assert_eq!(
                actual,
                expected,
                "seed {seed}, step {step}, {log:?}\n{}",
                package.text()
            );
        }
    }
    eprintln!("{worked} commands found no error, {failed} did");
    assert!(worked > failed, "{worked} found no error, {failed} did");
}

/// A trait, one below it whose contracts call its logic fn, and a type that
/// implements both. `OWN`, `LENT` and `BACK` are what its contracts say.
#[cfg(jit)]
const LEAD: &str = r#"
use foundation::perm::Fungible;
pub trait Lead {
    type Target: ?Discard;
    type Needs: ?Discard + Fungible;
    logic fn shows(p: Snap<Self>, v: Snap<Self::Target>) -> Prop;
    fn lead(&self) -> (r: &Self::Target)
        needs(&Self::Needs)
        gives(@(Self::shows(snap!(self), snap!(r))));
}
pub trait LeadMut: Lead {
    fn lead_mut(&mut self) -> (r: &mut <Self as Lead>::Target)
        needs(&<Self as Lead>::Needs)
        gives(@(<Self as Lead>::shows(snap!(self), snap!(r))),
              @(<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r)))));
}
pub struct Hold<T> { pub id: u32, pub value: T }
impl<T> Lead for Hold<T> {
    type Target = T;
    type Needs = ();
    logic fn shows(p: Snap<Self>, v: Snap<T>) -> Prop { v === p.value }
    fn lead(&self) -> (r: &T)
        needs(&Self::Needs)
        gives(@(OWN)) { &self.value }
}
impl<U> LeadMut for Hold<U> {
    fn lead_mut(&mut self) -> (r: &mut U)
        needs(&<Self as Lead>::Needs)
        gives(@(LENT), @(BACK)) { &mut self.value }
}
"#;

/// Constants, statics that change, and contracts that open the logic fns of
/// another implementation: what one declaration says of another here is not
/// in the signature of a function.
#[cfg(jit)]
#[test]
fn edits_of_constants_and_contracts_run_the_same_in_a_live_session() {
    const OWN: &str = "unfold!(Self::shows(snap!(self), snap!(r)))";
    const LENT: &str = "unfold!(<Self as Lead>::shows(snap!(self), snap!(r)))";
    const BACK: &str = "unfold!(<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r))))";
    const CLOSED: &str = "<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r))))) {";
    const WRITTEN: &str = "snap!(final!(r)) === snap!(final!(self)).value";
    let back = format!("{BACK})) {{");
    const VALUES: &str = "
pub struct Page { pub n: u32 }
impl Page { pub const SIZE: u32 = 4; pub const BOTH: (u32, u32) = (5, 6); }
pub const PAIR: (u32, bool) = (7, true);
pub static LIMITS: (u32, u32) = (8, 9);
";
    const COUNTS: &str = "
use std::ops::abort;
use std::perm::{Abort, Globals};
static mut HITS: u32 = 10;
static mut MISSES: u32 = 20;
pub fn hit() -> u32 needs(&Globals, &Abort) {
    let Some(mut cell) = HITS.acquire() else { abort() };
    let n = cell.get().wrapping_add(1);
    *cell.get_mut() = n;
    HITS.release(cell);
    n
}
pub fn miss() -> u32 needs(&Globals, &Abort) {
    let Some(mut cell) = MISSES.acquire() else { abort() };
    let n = cell.get().wrapping_add(1);
    *cell.get_mut() = n;
    MISSES.release(cell);
    n
}
#[test] fn counts() -> Result<(), u32> needs(Globals, Abort) {
    Err(hit().wrapping_mul(1000).wrapping_add(miss()))
}
";
    // One function has constants of its own, and a closure that uses them.
    const BLOCKS: &str = "
pub fn plain(x: u32) -> u32 { x.wrapping_mul(2) }
pub fn stepped(x: u32) -> u32 {
    const STEP: u32 = 2;
    static ROW: [u32; 2] = [3, STEP];
    let add = |n: u32| -> u32 { n.wrapping_add(ROW[1]).wrapping_add(STEP) };
    add(plain(x))
}
";
    const USES: &str = "
use crate::blocks::stepped;
use crate::lead::{Hold, Lead, LeadMut};
use crate::values::{LIMITS, PAIR, Page};
pub fn stored() -> u32 {
    let mut h = Hold { id: 3, value: 1u32 };
    *h.lead_mut() = 9;
    h.value
}
pub fn sum() -> u32 {
    let sum = Page::SIZE.wrapping_add(Page::BOTH.1).wrapping_mul(100);
    let sum = sum.wrapping_add(PAIR.0).wrapping_add(LIMITS.1).wrapping_add(stored());
    sum.wrapping_add(stepped(1).wrapping_mul(10000))
}
#[test] fn values() -> Result<(), u32> { Err(sum()) }
";
    // How much `outer` uses of its type parameter is said in `inner`.
    const SIZES: &str = "
use foundation::mem::layout_size;
pub logic fn inner<T>(n: Nat) -> Prop { n === n }
pub logic fn outer<T>(n: Nat) -> Prop { inner<T>(n) }
pub fn told<T>(n: u32) -> u32 needs(@(outer<T>(0))) { n }
pub fn passed<T>(n: u32) -> u32 needs(@(outer<T>(0))) { told<T>(n) }
";
    const SIZED: &str = "n === layout_size<T>() }";
    const WHOLE: &str = "forall |x: Snap<T>| x === x }";
    // `Item` holds itself in a way that proofs cannot follow, or does not,
    // and so does what holds one.
    const ITEMS: &str = "
use std::boxed::Box;
#[derive(!Discard)]
pub struct Item { pub n: u32, pub next: [Option<Box<u32, Malloc>>; 2] }
#[derive(!Discard)]
pub struct Held { pub item: Item }
pub fn keep(h: Held) -> Held { h }
";
    const TOLD: &str = "keep(h: Held) -> (r: Held) gives(@(r === h)) {";
    const MORE: &str = "#[derive(!Discard)]
pub struct More { pub held: Held }
pub fn more(m: More) -> (r: More) gives(@(r === m)) { m }
pub fn keep";
    // Whether the model of `High<u32>` is one of `High<Nat>` is said in `Low`.
    const MODELS: &str = "
use std::logical::Snap;
pub struct Low<T> { pub v: T }
pub struct Mid<T> { pub low: Option<Low<T>> }
pub struct High<T> { pub mid: Mid<T> }
pub logic fn about(h: High<Nat>) -> Prop { h === h }
pub fn told(h: High<u32>) -> u32 needs(@(about(h))) { 1 }
pub fn passed(h: High<u32>) -> u32 needs(@(about(h))) { told(h) }
";
    const KEPT: &str = "{ pub v: T, pub s: Snap<T> }";
    // Logic fns that call each other, defined by one recursion.
    const CYCLES: &str = "
#[decreases(n)]
pub logic fn even(n: Nat) -> bool { if decide!(n === 0) { true } else { odd(n - 1) } }
#[decreases(n)]
pub logic fn odd(n: Nat) -> bool { if decide!(n === 0) { false } else { even(n - 1) } }
pub logic fn four() -> @(even(4) === true) { prove!(even(4) === true) by compute }
pub fn told(n: u32) -> u32 needs(@(odd(3) === true)) { n }
pub fn passed() -> u32 { let h = prove!(odd(3) === true) by compute; told(1) }
";
    const THIRD: &str = "#[decreases(n)]
pub logic fn third(n: Nat) -> bool { if decide!(n === 0) { true } else { odd(n - 1) } }
pub logic fn four";
    const MEASURED: &str = "#[decreases(n)]\npub logic fn odd";
    const LARGER: &str = "#[decreases(2 * n)]\npub logic fn odd";
    // Types that contain each other, whose snapshot types are declared
    // together.
    const GROUPS: &str = "
use std::boxed::Box;
use std::logical::Snap;
#[derive(!Discard)]
pub struct Expr { pub value: u32, pub body: Option<Box<Block, Malloc>> }
#[derive(!Discard)]
pub struct Block { pub line: u32, pub of: Option<Box<Expr, Malloc>> }
pub fn plain(value: u32) -> (e: Expr) gives(@(e.value === value), @(e.body === None)) {
    Expr { value, body: None }
}
pub logic fn counted(e: Snap<Expr>, b: Snap<Block>) -> Nat { Expr::measure(e) + Block::measure(b) }
";
    const HELD: &str = "of: Option<Box<Expr, Malloc>>";
    const ALONE: &str = "of: Option<Box<u32, Malloc>>";
    const TWICE: &str = "of: [Option<Box<Expr, Malloc>>; 2]";
    // A type whose measure a logic fn reads, or none does.
    const MEASURES: &str = "
use std::logical::Snap;
pub struct Pair { pub a: u32, pub b: Option<bool> }
pub logic fn of(p: Snap<Pair>) -> Nat { Pair::measure(p) }
";
    // `Outer<Name>` is `Copy` if what `Inner` holds of its parameter is.
    const COPIES: &str = "
use std::mem::Ptr;
#[derive(Copy)]
pub struct Name { pub id: u32 }
#[derive(Copy)]
pub struct Inner<T> { pub a: Option<T> }
#[derive(Copy)]
pub struct Outer<T> { pub inner: Inner<T> }
pub fn twice(o: Outer<Name>) -> (Outer<Name>, Outer<Name>) { (o, o) }
pub fn both<T: Copy>(o: Outer<T>) -> (Outer<T>, Outer<T>) { (o, o) }
";
    const NAME: &str = "pub struct Name {";
    const COPIED: &str = "#[derive(Copy)]\npub struct Name {";
    const FACT: (&str, &str) = ("= 9;", "= 9; prove!(h.value === 9);");
    let lead = [("OWN", OWN), ("LENT", LENT), ("BACK", BACK)]
        .iter()
        .fold(LEAD.to_owned(), |text, (at, form)| text.replace(at, form));
    // file, what is there, what is there then, and whether it stands
    let steps = [
        ("values", "SIZE: u32 = 4", "SIZE: u32 = 40", true),
        ("values", "(5, 6)", "(5, 60)", true),
        ("values", "(7, true)", "(70, true)", true),
        ("values", "(8, 9)", "(8, 90)", true),
        ("values", "(70, true)", "(true, 70)", false),
        ("values", "(true, 70)", "(71, true)", true),
        ("values", "SIZE: u32 = 40", "SIZE: u32 = Page::BOTH.0", true),
        (
            "values",
            "SIZE: u32 = Page::BOTH.0",
            "SIZE: u32 = MORE",
            false,
        ),
        (
            "values",
            "pub const PAIR",
            "const MORE: u32 = 41;\npub const PAIR",
            true,
        ),
        ("blocks", "STEP: u32 = 2", "STEP: u32 = 5", true),
        ("blocks", "[3, STEP]", "[STEP, 4]", true),
        (
            "blocks",
            "static ROW: [u32; 2]",
            "static ROW: [u32; MORE]",
            false,
        ),
        (
            "blocks",
            "const STEP",
            "const MORE: usize = 2; const STEP",
            true,
        ),
        ("blocks", "x.wrapping_mul(2)", "x.wrapping_mul(3)", true),
        ("blocks", "STEP: u32 = 5", "STEP: u32 = x", false),
        ("blocks", "STEP: u32 = x", "STEP: u32 = 6", true),
        ("counts", "HITS: u32 = 10", "HITS: u32 = 11", true),
        (
            "counts",
            "static mut HITS",
            "static mut FIRST: (u32, bool) = (1, true);\nstatic mut HITS",
            true,
        ),
        (
            "counts",
            "static mut FIRST: (u32, bool) = (1, true);\n",
            "",
            true,
        ),
        ("uses", FACT.0, FACT.1, true),
        ("lead", BACK, WRITTEN, false),
        ("lead", "v === p.value", "p.value === v", false),
        ("lead", WRITTEN, BACK, true),
        ("lead", &back, CLOSED, false),
        ("uses", FACT.1, FACT.0, false),
        ("lead", CLOSED, &back, true),
        ("lead", "p.value === v", "v === p.value", true),
        ("sizes", "n === n }", SIZED, true),
        ("sizes", SIZED, WHOLE, true),
        ("sizes", WHOLE, "n === n }", true),
        ("models", "{ pub v: T }", KEPT, false),
        ("models", KEPT, "{ pub v: T }", true),
        ("copies", COPIED, NAME, false),
        ("copies", "a: Option<T>", "a: Ptr<T>", true),
        ("copies", "both<T: Copy>", "both<T>", true),
        ("copies", "a: Ptr<T>", "a: (Ptr<T>, T)", false),
        ("copies", "both<T>", "both<T: Copy>", false),
        ("copies", NAME, COPIED, true),
        ("items", "Box<u32", "Box<Item", true),
        ("items", "keep(h: Held) -> Held {", TOLD, false),
        ("items", TOLD, "keep(h: Held) -> Held {", true),
        ("items", "pub fn keep", MORE, false),
        ("items", "Box<Item", "Box<u32", true),
        ("items", "Box<u32", "Box<Item", false),
        ("items", "Box<Item", "Box<u32", true),
        ("measures", "a: u32", "a: u64", true),
        ("measures", "{ Pair::measure(p) }", "{ 0 }", true),
        ("measures", "a: u64", "a: u32", true),
        ("measures", "{ 0 }", "{ Pair::measure(p) }", true),
        (
            "values",
            "BOTH: (u32, u32) = (5, 60)",
            "BOTH: (u32, u32) = (5 + 1, 60)",
            true,
        ),
        ("values", "(8, 90)", "(8, 45 * 2)", true),
        // `odd` leaves the cycle, and comes back
        ("cycles", "{ even(n - 1) }", "{ odd(n - 1) }", false),
        (
            "cycles",
            "{ false } else { odd(n - 1) }",
            "{ false } else { even(n - 1) }",
            true,
        ),
        ("cycles", MEASURED, LARGER, false),
        ("cycles", LARGER, MEASURED, true),
        ("cycles", MEASURED, "pub logic fn odd", false),
        ("cycles", "pub logic fn odd", MEASURED, true),
        // another takes the place of `even`
        ("cycles", "pub logic fn four", THIRD, true),
        ("cycles", "{ even(n - 1) }", "{ third(n - 1) }", true),
        (
            "cycles",
            "third(n: Nat) -> bool { if decide!(n === 0) { true }",
            "third(n: Nat) -> bool { if decide!(n === 0) { false }",
            false,
        ),
        (
            "cycles",
            "third(n: Nat) -> bool { if decide!(n === 0) { false }",
            "third(n: Nat) -> bool { if decide!(n === 0) { true }",
            true,
        ),
        ("cycles", "{ third(n - 1) }", "{ even(n - 1) }", true),
        ("groups", HELD, ALONE, true),
        ("groups", "line: u32", "line: u64", true),
        ("groups", ALONE, HELD, true),
        ("groups", HELD, TWICE, false),
        ("groups", TWICE, HELD, true),
        (
            "groups",
            "value: u32, pub body",
            "value: u32, pub more: bool, pub body",
            false,
        ),
        (
            "groups",
            "Expr { value, body",
            "Expr { value, more: true, body",
            true,
        ),
    ];
    let warm = directory("constants-live");
    let cold = directory("constants-alone");
    let mut files = [
        (
            "lib",
            "pub mod values;\npub mod blocks;\npub mod counts;\npub mod lead;\npub mod uses;\npub mod sizes;\npub mod items;\npub mod measures;\npub mod models;\npub mod copies;\npub mod cycles;\npub mod groups;\n"
                .to_owned(),
        ),
        ("values", VALUES.to_owned()),
        ("blocks", BLOCKS.to_owned()),
        ("counts", COUNTS.to_owned()),
        ("lead", lead),
        ("uses", USES.to_owned()),
        ("sizes", SIZES.to_owned()),
        ("items", ITEMS.to_owned()),
        ("models", MODELS.to_owned()),
        ("cycles", CYCLES.to_owned()),
        ("groups", GROUPS.to_owned()),
        ("measures", MEASURES.to_owned()),
        ("copies", COPIES.to_owned()),
    ];
    let write = |root: &Path, files: &[(&str, String)]| {
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("Proverb.toml"), "[package]\nname = \"edits\"\n").unwrap();
        for (name, text) in files {
            fs::write(root.join(format!("src/{name}.prvb")), text).unwrap();
        }
    };
    write(&warm, &files);
    let mut live = Live::start(&warm);
    let steps = std::iter::once(("lib", "", "", true)).chain(steps);
    for (step, (file, old, new, stands)) in steps.enumerate() {
        let (_, text) = files.iter_mut().find(|(name, _)| *name == file).unwrap();
        assert!(text.contains(old), "step {step}: {old}");
        *text = text.replacen(old, new, 1);
        write(&warm, &files);
        let _ = fs::remove_dir_all(&cold);
        write(&cold, &files);
        let actual = live.run();
        let mut alone = Live::start(&cold);
        let expected = alone.run();
        alone.stop();
        assert_eq!(actual, expected, "step {step}: {old} to {new}");
        // Each test fails to say what it computed.
        assert_eq!(
            !expected.1.is_empty(),
            stands,
            "step {step}: {}",
            expected.2
        );
    }
    live.stop();
    let _ = fs::remove_dir_all(&warm);
    let _ = fs::remove_dir_all(&cold);
}
