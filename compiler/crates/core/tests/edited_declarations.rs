//! A session that follows edits of any declaration gives what a check of the
//! whole program gives. The programs are those of the litmus corpus, a few
//! side by side, whose declarations come, go and change at random.
use proverb_core::chapter13 as c;
use proverb_layered::LayeredVec;
use proverb_store::terms::Store;
use serde_json::{Value, json};

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (self.0 >> 33) as usize % n
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

struct Intro;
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
        let mut file: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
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
    let mut all: Vec<_> = programs.filter(followed).collect();
    all.extend((0..4).map(colors));
    all
}

/// An inductive type, a definition of it, and a function whose proof holds
/// only while the definition is its first constructor.
fn colors(variant: usize) -> Value {
    let mut p: Value = serde_json::from_str(include_str!(
        "../../../../litmus-chapter13/erased-calls-cycle.reject.json"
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
                .filter(|(key, _)| !["op", "intrinsic"].contains(&key.as_str()))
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
                let at = (0..table.len()).rfind(|&i| table[i] == *row);
                at.map(|i| table.swap_remove(i));
            }
        }
        for row in new.iter() {
            let before = old.iter().find(|old| $name(old) == $name(row));
            let at = before.and_then(|old| (0..table.len()).rfind(|&i| table[i] == *old));
            match at {
                Some(i) if table[i] == *row => {}
                Some(i) => table[i] = row.clone(),
                None => table.push(row.clone()),
            }
        }
    }};
}

fn replace(all: &mut c::Program, old: &c::Program, new: &c::Program) {
    exchange!(
        all.inductives,
        old.inductives,
        new.inductives,
        |d: &proverb_core::proof_kernel::Inductive| d.name.clone()
    );
    exchange!(
        all.definitions,
        old.definitions,
        new.definitions,
        |d: &proverb_core::proof_kernel::Definition| d.name.clone()
    );
    exchange!(
        all.structs,
        old.structs,
        new.structs,
        |d: &c::StructDecl| d.name.clone()
    );
    exchange!(all.enums, old.enums, new.enums, |d: &c::EnumDecl| d
        .name
        .clone());
    exchange!(all.traits, old.traits, new.traits, |d: &c::TraitDecl| d
        .name
        .clone());
    exchange!(all.impls, old.impls, new.impls, |d: &c::Impl| (
        d.r#trait.clone(),
        d.ty.clone(),
        d.args.clone()
    ));
    exchange!(all.fns, old.fns, new.fns, |f: &(String, c::FnSig)| f
        .0
        .clone());
    exchange!(all.bodies, old.bodies, new.bodies, |f: &(
        String,
        c::Stmt
    )| f.0.clone());
    exchange!(
        all.statics,
        old.statics,
        new.statics,
        |d: &c::StaticDecl| d.name.clone()
    );
}

/// One small edit of a declaration, which most often is an error elsewhere.
fn edit(p: &mut c::Program, random: &mut Random) {
    fn any<'a, T: Clone>(rows: &'a mut LayeredVec<T>, random: &mut Random) -> Option<&'a mut T> {
        (!rows.is_empty()).then(|| {
            let i = random.below(rows.len());
            &mut rows[i]
        })
    }
    match random.below(12) {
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
        _ => {
            let Some(d) = any(&mut p.inductives, random) else {
                return;
            };
            drop(d.ctors.pop());
        }
    }
}

const SLOTS: usize = 3;

fn follow(seed: u64, sessions: usize, steps: usize) -> (usize, usize, usize) {
    let mut random = Random(seed);
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let corpus = corpus();
    let (mut sparse, mut accepted, mut rejected) = (0, 0, 0);
    for _ in 0..sessions {
        let mut live = c::check::FillingSession::new(Intro, Some(&library));
        let mut parts = vec![c::Program::default(); SLOTS];
        let mut given = c::Program::default().after(c::prelude());
        macro_rules! share {
            ($($table:ident),+) => { $(given.$table.share_clients();)+ };
        }
        let mut good = (parts.clone(), given.clone());
        let mut first = true;
        for _ in 0..steps {
            for _ in 0..1 + random.below(2) {
                let i = random.below(SLOTS);
                let mut part = parts[i].clone();
                if random.chance(50) {
                    let p = renamed(&corpus[random.below(corpus.len())], &format!("p{i}_"));
                    part = c::terms::with_store(&mut st, || serde_json::from_value(p).unwrap());
                } else {
                    edit(&mut part, &mut random);
                }
                replace(&mut given, &parts[i], &part);
                parts[i] = part;
            }
            share!(
                inductives,
                definitions,
                structs,
                enums,
                traits,
                impls,
                fns,
                bodies,
                statics
            );
            let (mut fresh, mut filled) = (given.clone(), given.clone());
            let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
            let result = live.check_and_fill(&mut st, &mut filled, 1);
            assert_eq!(result.map(drop), whole);
            assert_eq!(filled, fresh);
            if whole.is_ok() {
                accepted += 1;
                sparse += usize::from(live.sparse() || first);
                first = false;
                good = (parts.clone(), given.clone());
            } else {
                rejected += 1;
                if random.chance(80) {
                    (parts, given) = good.clone();
                }
            }
        }
    }
    (sparse, accepted, rejected)
}

#[test]
fn every_declaration_comes_goes_and_changes_beside_kept_results() {
    // PROVERB_SEEDS=FIRST..END runs others.
    let seeds = std::env::var("PROVERB_SEEDS").ok().map(|seeds| {
        let (first, end) = seeds.split_once("..").unwrap();
        first.parse().unwrap()..end.parse().unwrap()
    });
    for seed in seeds.unwrap_or(1..7) {
        println!("seed {seed}");
        let (sparse, accepted, rejected) = follow(seed, 1, 40);
        println!("{sparse} of {accepted} followed, {rejected} rejected");
    }
}
