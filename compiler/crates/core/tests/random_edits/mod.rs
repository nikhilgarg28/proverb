//! Programs of the litmus corpus, a few side by side, whose declarations
//! come, go and change at random.
use proverb_core::chapter13 as c;
use proverb_core::layered::LayeredVec;
use proverb_store::terms::Store;
use serde_json::{Value, json};

pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (self.0 >> 33) as usize % n
    }
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// Finds the proofs that the corpus leaves out.
pub struct Intro;
impl c::check::Search for Intro {
    fn solve(
        &self,
        _: c::check::SearchContext<'_, '_>,
        st: &mut Store,
        _: &[(String, c::LogicalTy)],
        _: &c::LogicalTy,
    ) -> Option<c::Tm> {
        Some(c::terms::mk::c(st, "True.intro", &[]))
    }
}

fn corpus() -> Vec<Value> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../litmus-chapter13");
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|file| file.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    let programs = files.iter().filter_map(|path| {
        let mut file: Value = c::terms::from_json(&std::fs::read_to_string(path).unwrap()).unwrap();
        file.get_mut("program").map(Value::take)
    });
    // What a session never follows is no part of an edit.
    let followed = |p: &Value| {
        let empty = |key: &str| p[key].as_array().is_none_or(Vec::is_empty);
        empty("bound")
            && empty("reserved")
            && empty("erasedFns")
            && p["scopeTrait"].is_null()
            && p["scopeTraitMut"].is_null()
    };
    // Programs side by side would declare more than one `Merged`, so only
    // those that name it do.
    let without_merged = |mut p: Value| {
        let structs = p["structs"].as_array_mut().map(std::mem::take);
        let (merged, others): (Vec<_>, Vec<_>) =
            (structs.into_iter().flatten()).partition(|d| d["merged"].as_bool() == Some(true));
        p["structs"] = Value::Array(others);
        let named = |d: &Value| p.to_string().contains(&d["name"].to_string());
        let kept: Vec<_> = merged.into_iter().filter(|d| named(d)).collect();
        p["structs"].as_array_mut().unwrap().extend(kept);
        p
    };
    let mut all: Vec<_> = programs.filter(followed).map(without_merged).collect();
    all.extend((0..4).map(colors));
    all
}

/// An inductive type, a definition of it, and a function whose proof holds
/// only while the definition is its first constructor.
fn colors(variant: usize) -> Value {
    let mut p: Value = serde_json::from_str(include_str!(
        "../../../../../litmus-chapter13/erased-calls-cycle.reject.json"
    ))
    .unwrap();
    let mut p = p["program"].take();
    let constant = |name: String| json!({"constant":{"name":name, "levels":[]}});
    let term = |name: &str| json!({"const":{"name":name, "levels":[]}});
    let apply = |f: &str, args: &[&str]| {
        let first = json!({"const":{"name":f, "levels":[1]}});
        let app = |f, a: &&str| json!({"app":{"f":f, "a":term(a)}});
        args.iter().fold(first, app)
    };
    let ctors = (0..=variant % 3)
        .map(|i| json!({"name":format!("Color.c{i}"), "type":constant("Color".into())}));
    p["inductives"] = json!([{"name":"Color", "params":0, "type":{"sort":{"level":1}},
        "ctors":ctors.collect::<Vec<_>>()}]);
    let value = constant(format!("Color.c{}", variant / 2));
    p["definitions"] = json!([{"name":"pick", "opaqueBody":false,
        "type":constant("Color".into()), "value":value}]);
    let mut sig = p["fns"][0][1].take();
    sig["ret"] = json!({"owned":{"ty":"bool"}});
    sig["needs"] = json!([]);
    sig["params"] = json!([]);
    sig["erased"] = json!(false);
    sig["gives"] = json!([["h", {"ty":{"type":apply("Eq", &["Color", "pick", "Color.c0"])}}]]);
    let proof = json!({"term":{"t":apply("Eq.refl", &["Color", "Color.c0"])}});
    p["fns"] = json!([["first", sig]]);
    p["bodies"] = json!([["first",
        {"ret":{"o":{"const":{"c":{"bool":{"value":true}}}}, "gives":[proof]}}]]);
    p["erasedFns"] = json!([]);
    p
}

/// The program with its own names after `prefix`, also those of
/// constructors.
fn renamed(p: &Value, prefix: &str) -> Value {
    let mut own = std::collections::HashSet::new();
    for table in [
        "inductives",
        "definitions",
        "structs",
        "enums",
        "traits",
        "impls",
        "statics",
    ] {
        let rows = p.get(table).and_then(Value::as_array).into_iter().flatten();
        own.extend(rows.map(|row| row["name"].as_str().unwrap()));
    }
    own.extend(
        p["fns"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f[0].as_str().unwrap()),
    );
    fn rename(v: &mut Value, own: &dyn Fn(&str) -> bool, prefix: &str) {
        match v {
            Value::String(s) if own(s.split('.').next().unwrap()) => s.insert_str(0, prefix),
            Value::Array(items) => items.iter_mut().for_each(|v| rename(v, own, prefix)),
            // These hold words of the format, which can also be names.
            Value::Object(items) => (items.iter_mut())
                .filter(|(key, _)| !["op", "intrinsic", "order"].contains(&key.as_str()))
                .for_each(|(_, v)| rename(v, own, prefix)),
            _ => {}
        }
    }
    let mut p = p.clone();
    let own: std::collections::HashSet<String> = own.into_iter().map(str::to_owned).collect();
    rename(&mut p, &|name| own.contains(name), prefix);
    p
}

/// Exchange the rows of `old` for those of `new` as a live session does:
/// every other row stays, but the last one can move to a free place.
macro_rules! exchange {
    ($table:expr, $old:expr, $new:expr, $name:expr) => {{
        let (table, old, new) = (&mut $table, &$old, &$new);
        for row in old.iter() {
            if !new.iter().any(|now| $name(now) == $name(row)) {
                let at = (0..table.len()).rfind(|&i| c::exactly(|| table[i] == *row));
                at.map(|i| table.swap_remove(i));
            }
        }
        for row in new.iter() {
            let before = old.iter().find(|old| $name(old) == $name(row));
            let at =
                before.and_then(|old| (0..table.len()).rfind(|&i| c::exactly(|| table[i] == *old)));
            match at {
                Some(i) if c::exactly(|| table[i] == *row) => {}
                Some(i) => table[i] = row.clone(),
                None => table.push(row.clone()),
            }
        }
    }};
}

/// What `exchange` does, for the bodies.
fn replace_bodies(all: &mut c::Bodies, old: &c::Bodies, new: &c::Bodies) {
    let place = |all: &c::Bodies, row: c::BodyRow| {
        (0..all.len()).rfind(|&i| c::exactly(|| all.row(i) == row))
    };
    for row in old.iter().filter(|row| new.find(row.name()).is_none()) {
        if let Some(i) = place(all, row) {
            all.swap_remove(i);
        }
    }
    for (row, now) in new.iter().enumerate() {
        let before = old.find(now.name());
        match before.and_then(|old| place(all, old)) {
            Some(i) if c::exactly(|| all.row(i) == now) => {}
            Some(i) => all.set(i, new.shared(row)),
            None => all.push_shared(new.shared(row)),
        }
    }
}

/// Exchange rows that can use each other, which stand after those that they
/// use: from the first one that differs, those of `new` come last.
macro_rules! exchange_ordered {
    ($table:expr, $old:expr, $new:expr) => {{
        let (table, old, new) = (&mut $table, &$old, &$new);
        let same = |(a, b): &(_, _)| c::exactly(|| a == b);
        let kept = old.iter().zip(new.iter()).take_while(same).count();
        let gone: Vec<_> = old.iter().skip(kept).map(|d| &d.name).collect();
        let from = table.iter().position(|d| gone.contains(&&d.name));
        if let Some(from) = from {
            let mut after = vec![];
            while table.len() > from {
                after.push(table.swap_remove(table.len() - 1));
            }
            let stay = after.into_iter().rev();
            let stay = stay.filter(|d| !gone.contains(&&d.name));
            stay.for_each(|d| table.push(d));
        }
        new.iter().skip(kept).for_each(|d| table.push(d.clone()));
    }};
}

fn replace(all: &mut c::Program, old: &c::Program, new: &c::Program) {
    exchange_ordered!(all.inductives, old.inductives, new.inductives);
    exchange_ordered!(all.definitions, old.definitions, new.definitions);
    exchange!(
        all.structs,
        old.structs,
        new.structs,
        |d: &c::StructDecl| d.name.clone()
    );
    exchange!(all.enums, old.enums, new.enums, |d: &c::EnumDecl| d
        .name
        .clone());
    exchange!(all.snaps, old.snaps, new.snaps, |d: &c::snaps::SnapDecl| d
        .name
        .clone());
    exchange!(all.traits, old.traits, new.traits, |d: &c::TraitDecl| d
        .name
        .clone());
    exchange!(all.impls, old.impls, new.impls, |d: &c::Impl| d
        .name
        .clone());
    exchange!(all.fns, old.fns, new.fns, |f: &(String, c::FnSig)| f
        .0
        .clone());
    replace_bodies(&mut all.bodies, &old.bodies, &new.bodies);
    exchange!(
        all.statics,
        old.statics,
        new.statics,
        |d: &c::StaticDecl| d.name.clone()
    );
}

/// The rows of `part` as elaboration gives them: with the snapshot types of
/// its structs and enums, which a change of one of those changes too.
pub fn completed(st: &mut Store, part: &c::Program) -> c::Program {
    let library = c::prelude();
    let done = part.clone().complete_after(st, library);
    let mut own = c::Program::default();
    macro_rules! own {
        ($($table:ident),+) => {
            $(own.$table.extend(done.$table.iter().skip(library.$table.len()).cloned());)+
        };
    }
    own!(
        inductives,
        definitions,
        structs,
        enums,
        snaps,
        traits,
        impls,
        fns,
        statics
    );
    for i in library.bodies.len()..done.bodies.len() {
        own.bodies.push_shared(done.bodies.shared(i));
    }
    own
}

/// One small edit of a declaration, which most often is an error elsewhere.
fn edit(p: &mut c::Program, random: &mut Random) {
    fn any<'a, T: Clone>(rows: &'a mut LayeredVec<T>, random: &mut Random) -> Option<&'a mut T> {
        (!rows.is_empty()).then(|| {
            let i = random.below(rows.len());
            &mut rows[i]
        })
    }
    match random.below(13) {
        0..=3 => {
            let Some(d) = any(&mut p.structs, random) else {
                return;
            };
            match random.below(7) {
                0 => d.copy = !d.copy,
                1 => d.plain = !d.plain,
                2 => d.linear = !d.linear,
                3 => d.phantom = !d.phantom,
                4 => drop(d.fields.pop()),
                5 => d.fields.reverse(),
                _ => d
                    .fields
                    .push((format!("more{}", d.fields.len()), c::Ty::Bool)),
            }
        }
        4 | 5 => {
            let Some(d) = any(&mut p.enums, random) else {
                return;
            };
            match random.below(5) {
                0 => d.copy = !d.copy,
                1 => d.plain = !d.plain,
                2 => d.linear = !d.linear,
                3 => drop(d.variants.pop()),
                _ => d
                    .variants
                    .push((format!("More{}", d.variants.len()), vec![c::Ty::Bool])),
            }
        }
        6 => {
            let Some(d) = any(&mut p.traits, random) else {
                return;
            };
            match random.below(2) {
                0 => drop(d.members.pop()),
                _ => d.supers.clear(),
            }
        }
        7 if !p.impls.is_empty() => {
            let i = random.below(p.impls.len());
            match random.below(3) {
                0 => drop(p.impls.swap_remove(i)),
                1 => p.impls.push(p.impls[i].clone()),
                _ => drop(p.impls[i].members.pop()),
            }
        }
        8 if !p.fns.is_empty() => {
            let i = random.below(p.fns.len());
            for q in &mut p.fns[i].1.type_params {
                match random.below(2) {
                    0 => q.copy = !q.copy,
                    _ => q.maybe_linear = !q.maybe_linear,
                }
            }
        }
        9 if !p.structs.is_empty() => drop(p.structs.swap_remove(random.below(p.structs.len()))),
        10 if !p.traits.is_empty() => drop(p.traits.swap_remove(random.below(p.traits.len()))),
        11 if !p.statics.is_empty() => {
            let i = random.below(p.statics.len());
            match &mut p.statics[i].init {
                c::Datum::Const { c } => match c {
                    c::Const::Bool { value } => *value = !*value,
                    c::Const::Str { value } if random.chance(50) => value.push('x'),
                    c::Const::Str { value } => drop(value.pop()),
                    _ => {}
                },
                c::Datum::Array { xs } => drop(xs.pop()),
                _ => {}
            }
        }
        _ => {
            let Some(d) = any(&mut p.inductives, random) else {
                return;
            };
            drop(d.ctors.pop());
        }
    }
}

const PROGRAMS: usize = 3;

pub struct Edits {
    pub random: Random,
    corpus: Vec<Value>,
    /// The programs that stand side by side, with names of their own: each
    /// as it is written, and as it is in `all`.
    parts: Vec<(c::Program, c::Program)>,
    pub all: c::Program,
    accepted: (Vec<(c::Program, c::Program)>, c::Program),
}

impl Edits {
    pub fn new(seed: u64) -> Self {
        let parts = vec![Default::default(); PROGRAMS];
        let all = c::Program::default().after(c::prelude());
        Self {
            random: Random(seed),
            corpus: corpus(),
            accepted: (parts.clone(), all.clone()),
            parts,
            all,
        }
    }

    /// Exchange one of the programs or two, or edit them.
    pub fn next(&mut self, st: &mut Store) {
        let random = &mut self.random;
        for _ in 0..1 + random.below(2) {
            let i = random.below(PROGRAMS);
            let mut part = self.parts[i].0.clone();
            if random.chance(50) {
                let p = &self.corpus[random.below(self.corpus.len())];
                let p = renamed(p, &format!("p{i}_"));
                part = c::terms::with_store(st, || serde_json::from_value(p).unwrap());
            } else {
                edit(&mut part, random);
            }
            let done = completed(st, &part);
            replace(&mut self.all, &self.parts[i].1, &done);
            self.parts[i] = (part, done);
        }
        macro_rules! share {
            ($($table:ident),+) => { $(self.all.$table.share_clients();)+ };
        }
        share!(
            inductives,
            definitions,
            structs,
            enums,
            snaps,
            traits,
            impls,
            fns,
            bodies,
            statics
        );
    }

    /// Most edits after one that is rejected start where it did.
    pub fn judged(&mut self, accepted: bool) {
        if accepted {
            self.accepted = (self.parts.clone(), self.all.clone());
        } else if self.random.chance(80) {
            (self.parts, self.all) = self.accepted.clone();
        }
    }
}

/// PROVERB_SEEDS=FIRST..END runs others than these.
pub fn seeds(few: std::ops::Range<u64>) -> std::ops::Range<u64> {
    let Ok(seeds) = std::env::var("PROVERB_SEEDS") else {
        return few;
    };
    let (first, end) = seeds.split_once("..").unwrap();
    first.parse().unwrap()..end.parse().unwrap()
}
