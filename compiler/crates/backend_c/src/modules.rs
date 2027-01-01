use super::*;
use proverb_source_print::{Documentation, ModuleFiles, containing_module, declaration_path};
use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};

/// Source metadata keyed by the declaration's qualified name before erasure.
#[derive(Default)]
pub struct Sources {
    pub modules: Vec<Vec<String>>,
    pub declarations: HashMap<String, Source>,
}

pub struct Source {
    pub module: Vec<String>,
    pub docs: Documentation,
}

impl Sources {
    fn find(&self, instance: &str) -> Option<&Source> {
        self.declarations.get(declaration_path(instance))
    }

    pub(super) fn comment(&self, f: &Function, out: &mut String) {
        let Some(source) = self.find(&f.name) else {
            return;
        };
        let docs = &source.docs;
        if docs.comments.is_empty() && docs.needs.is_empty() && docs.gives.is_empty() {
            return;
        }
        out.push_str("/*\n");
        let mut line = |s: &str| {
            for l in s.lines() {
                writeln!(out, " * {}", l.replace("*/", "* /").replace("/*", "/ *")).unwrap();
            }
        };
        for comment in &docs.comments {
            line(comment);
        }
        for (label, proofs) in [("Needs", &docs.needs), ("Gives", &docs.gives)] {
            for proof in proofs {
                line(&format!("{label}: {proof}"));
            }
        }
        out.push_str(" */\n");
    }
}

struct Fingerprint(u64);
impl Hasher for Fingerprint {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = (self.0 ^ u64::from(*b)).wrapping_mul(0x100000001b3);
        }
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

pub(super) struct Split {
    pub homes: Vec<String>,
    pub external: Vec<bool>,
    pub files: BTreeMap<String, Module>,
    pub namespace: String,
    type_namespace: u64,
}
#[derive(Default)]
pub(super) struct Module {
    pub interface: String,
    pub private: String,
    pub bodies: String,
}

impl Split {
    pub fn new(prepared: &Prepared<'_>, sources: &Sources) -> Self {
        let p = prepared.program();
        let mut paths = ModuleFiles::default();
        let mut files = BTreeMap::new();
        let modules: BTreeMap<_, _> = sources
            .modules
            .iter()
            .map(|path| (path.join("::"), path))
            .collect();
        for path in &sources.modules {
            if !standard(path.first().map(String::as_str).unwrap_or("")) {
                files.insert(paths.file(path).into(), Module::default());
            }
        }
        let home = |path: &[String], paths: &mut ModuleFiles| -> String { paths.file(path).into() };
        let homes: Vec<String> = p
            .functions
            .iter()
            .map(|f| {
                let package = f.name.split("::").next().unwrap();
                if f.body.is_none() {
                    "bindings".into()
                } else if standard(package) {
                    "std".into()
                } else if let Some(source) = sources.find(&f.name) {
                    home(&source.module, &mut paths)
                } else {
                    // Core input has no source map. Use the qualified declaration
                    // path up to the best matching source module, if one exists.
                    let inferred =
                        containing_module(&f.name, |parent| modules.get(parent).copied());
                    inferred.map_or_else(|| "program".into(), |path| home(path, &mut paths))
                }
            })
            .collect();
        let mut external = vec![false; p.functions.len()];
        for id in prepared.emitted_functions() {
            files.entry(homes[id].clone()).or_default();
            references(&p.functions[id], |r| {
                if let Reference::Function(to) = r {
                    external[to] |= homes[id] != homes[to];
                }
            });
        }
        for s in p.statics.iter() {
            for o in &s.init {
                if let Operand::Function(to) = *o {
                    external[to] = true;
                }
            }
        }
        let mut hash = Fingerprint(0xcbf29ce484222325);
        p.hash(&mut hash);
        let namespace = format!("pv_link_{:016x}", hash.finish());
        Self {
            homes,
            external,
            files,
            namespace,
            type_namespace: foreign::tag(p).unwrap_or_else(|| hash.finish()),
        }
    }

    pub fn alias(&self, name: &str, out: &mut String) {
        writeln!(out, "#define {name} {}_{name}", self.namespace).unwrap();
    }

    pub fn prefix(&self, id: usize) -> &'static str {
        if self.external[id] {
            "PV_PRIVATE "
        } else {
            "static inline "
        }
    }

    pub fn finish(self, runtime: String, types: String, data: String) -> BTreeMap<String, String> {
        let namespace = |text: &str| foreign::namespace_with(Some(self.type_namespace), text);
        let header = |name: &str, content: String| {
            let guard = format!(
                "PV_{}_{}_H",
                self.namespace.to_ascii_uppercase(),
                name.to_ascii_uppercase()
            );
            format!("#ifndef {guard}\n#define {guard}\n{content}\n#endif\n")
        };
        let mut out = BTreeMap::from([
            ("proverb.h".into(), header("proverb", runtime)),
            (
                "types.h".into(),
                header(
                    "types",
                    format!("#include \"proverb.h\"\n{}", namespace(&types)),
                ),
            ),
        ]);
        let mut includes = String::from("#include \"types.h\"\n");
        for (name, m) in self.files {
            writeln!(includes, "#include \"{name}.h\"").unwrap();
            out.insert(
                format!("{name}.h"),
                header(
                    &name,
                    format!("#include \"types.h\"\n{}", namespace(&m.interface)),
                ),
            );
            out.insert(
                format!("{name}.c"),
                format!(
                    "#include \"modules.h\"\n\n{}\n{}",
                    namespace(&m.private),
                    namespace(&m.bodies)
                ),
            );
        }
        out.insert("modules.h".into(), header("modules", includes));
        if !data.is_empty() {
            out.insert(
                "data.c".into(),
                format!("#include \"modules.h\"\n\n{}", namespace(&data)),
            );
        }
        out
    }
}

fn standard(package: &str) -> bool {
    matches!(package, "std" | "foundation")
}
