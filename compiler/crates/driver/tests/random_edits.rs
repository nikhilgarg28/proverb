//! RFC 0056's randomized edit test (R3): a package is edited at random,
//! step by step. After each edit an incremental check under
//! `--verify-incremental` must report no reused result that differs from a
//! fresh one, and must print what a check from an empty cache prints.
//!
//! `PROVERB_EDIT_SEEDS` and `PROVERB_EDIT_STEPS` run more of it locally.
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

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
}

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
}

/// One module of the package. Every name is unique in the package.
#[derive(Clone, Default)]
struct Module {
    functions: Vec<Function>,
    structs: Vec<Struct>,
    traits: Vec<String>,
    impls: Vec<Impl>,
}

struct Package {
    modules: Vec<Module>,
    fresh: usize,
}

impl Package {
    fn new(random: &mut Random) -> Self {
        let mut package = Package {
            modules: vec![Module::default(); 3],
            fresh: 0,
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
        let m = random.below(self.modules.len());
        let constant = random.below(10) as u32;
        self.modules[m].impls.push(Impl {
            trait_name,
            struct_name,
            constant,
        });
    }

    /// One random edit. Edits may leave the package with errors; those
    /// must be reported the same way as well.
    fn edit(&mut self, random: &mut Random) -> String {
        let functions = self.functions();
        let (m, f) = functions[random.below(functions.len())];
        match random.below(13) {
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
                || m.traits.iter().any(|t| t == name)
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

    fn render(&self, m: usize) -> String {
        let module = &self.modules[m];
        let mut imports: Vec<(usize, String)> = Vec::new();
        let mut import = |name: &str| {
            if let Some(owner) = self.module_of(name)
                && owner != m
                && !imports.iter().any(|(_, n)| n == name)
            {
                imports.push((owner, name.to_string()));
            }
        };
        let mut body = String::new();
        for s in &module.structs {
            let fields: Vec<String> = (0..s.fields).map(|i| format!("pub f{i}: u32")).collect();
            body += &format!("pub struct {} {{ {} }}\n", s.name, fields.join(", "));
        }
        for t in &module.traits {
            body += &format!("pub trait {t} {{ fn get(&self) -> u32; }}\n");
        }
        for i in &module.impls {
            import(&i.trait_name);
            import(&i.struct_name);
            let read = if self.fields_of(&i.struct_name) > 0 {
                "self.f0 + "
            } else {
                ""
            };
            body += &format!(
                "impl {} for {} {{ fn get(&self) -> u32 {{ {read}{}u32 }} }}\n",
                i.trait_name, i.struct_name, i.constant
            );
        }
        for f in &module.functions {
            let params: Vec<String> = f.params.iter().map(|p| format!("{p}: u32")).collect();
            let mut value = format!("{}u32", f.constant);
            let mut lets = String::new();
            for p in &f.params {
                value += &format!(" + {p}");
            }
            for callee in &f.calls {
                import(callee);
                let args = vec!["1u32"; self.params_of(callee)].join(", ");
                value += &format!(" + {callee}({args})");
            }
            if let Some(s) = &f.method {
                import(s);
                for i in self.modules.iter().flat_map(|m| &m.impls) {
                    if i.struct_name == *s {
                        import(&i.trait_name);
                    }
                }
                let fields: Vec<String> = (0..self.fields_of(s))
                    .map(|i| format!("f{i}: 2u32"))
                    .collect();
                lets += &format!("let v = {s} {{ {} }}; ", fields.join(", "));
                value += " + v.get()";
            }
            body += &format!(
                "pub fn {}({}) -> u32 {{ {lets}{value} }}\n",
                f.name,
                params.join(", ")
            );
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

    fn write(&self, root: &Path) {
        let src = root.join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(root.join("Proverb.toml"), "[package]\nname = \"edits\"\n").unwrap();
        let lib: String = (0..self.modules.len())
            .map(|m| format!("pub mod m{m};\n"))
            .collect();
        fs::write(src.join("lib.prvb"), lib).unwrap();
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
    let seeds = setting("PROVERB_EDIT_SEEDS", 2);
    let steps = setting("PROVERB_EDIT_STEPS", 14);
    let (mut reused, mut computed) = (0, 0);
    for seed in 1..=seeds {
        let warm = directory(&format!("{seed}-warm"));
        let cold = directory(&format!("{seed}-cold"));
        let mut random = Random(0x9E37_79B9_7F4A_7C15 ^ seed);
        let mut package = Package::new(&mut random);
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
                    (0..package.modules.len())
                        .map(|m| format!("--- m{m}.prvb\n{}", package.render(m)))
                        .collect::<String>()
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
