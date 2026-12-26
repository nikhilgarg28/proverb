//! Compares the rules in `scopes.rs` with the compiler: for every use of a
//! name the compiler records, in every file of the programs given and of the
//! standard library.
//!
//!     local-names program.prvb..

mod replay;
mod scopes;

use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, ItemKind, LocalKind, PackageSource, Resolved, resolve};
use proverb_syntax::{Kind, Node};
use scopes::{Binding, Scopes, Space};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Whether a use wants a type, from where it stands; `None` where only the
/// declaration it is an argument of says so.
fn space(n: Node) -> Option<Space> {
    let mut at = n.parent();
    let mut first = true;
    while let Some(p) = at {
        let up = p.parent();
        match p.kind() {
            Kind::PathSeg => {
                let path = up?;
                first = path.children().find(|c| c.kind() == Kind::PathSeg)?.index() == p.index();
                let more = path.children().filter(|c| c.kind() == Kind::PathSeg).count() > 1;
                if first && more {
                    return Some(Space::Type);
                }
            }
            Kind::PathExpr => {
                let owner = up.map(|u| u.kind());
                return match owner {
                    Some(Kind::StructExpr | Kind::TakeExpr) => Some(Space::Type),
                    _ => Some(Space::Value),
                };
            }
            Kind::PathType => {
                return match up.map(|u| u.kind()) {
                    Some(Kind::ProofType) => Some(Space::Value),
                    Some(Kind::GenericArgs) => None,
                    _ => Some(Space::Type),
                };
            }
            Kind::StructPat => return Some(Space::Type),
            _ => return Some(Space::Value),
        }
        at = up;
    }
    let _ = first;
    None
}

fn fits(binding: &Binding, want: Option<Space>) -> bool {
    match (binding.space, want) {
        (_, None) | (Space::Both | Space::Bounds, _) => true,
        (a, Some(b)) => a == b,
    }
}

fn check(r: &Resolved, only: Option<usize>, mixed: Option<&HashMap<u32, Space>>, seen: &mut BTreeMap<&'static str, usize>, wrong: &mut Vec<String>) {
    for (id, names) in r.files.iter().enumerate() {
        let file = r.world.file(proverb_resolve::FileId(id as u32));
        if only.is_some_and(|n| id < n) {
            continue;
        }
        let tree = &file.parsed.tree;
        if tree.root().has_error() || !file.parsed.diags.is_empty() {
            *seen.entry("files with syntax errors, left out").or_default() += 1;
            continue;
        }
        let uses: HashMap<u32, Def> = names.uses.iter().map(|u| (u.at, u.def)).collect();
        let matched = |at: u32| uses.contains_key(&at);
        let mut scopes = Scopes { out: vec![], matched: &matched };
        scopes.walk(tree.root(), &file.text, None);
        let by_bounds: HashSet<u32> =
            scopes.out.iter().filter(|b| b.space == Space::Bounds).map(|b| b.decl).collect();
        if let Some(known) = mixed {
            for b in scopes.out.iter_mut().filter(|b| b.space == Space::Bounds) {
                b.space = known.get(&b.decl).copied().unwrap_or(Space::Type);
            }
        }
        let mut replay = replay::Replay::default();
        let mut by_name: HashMap<&str, Vec<&Binding>> = HashMap::new();
        for b in &scopes.out {
            let text = tree.node(b.decl).text(&file.text);
            by_name.entry(text).or_default().push(b);
            replay.bind(text, b);
        }
        *seen.entry("names bound").or_default() += scopes.out.len();
        for u in &names.uses {
            let node = tree.node(u.at);
            let said = match u.def {
                Def::Local(l) => Some(l),
                Def::Member | Def::SelfType => continue,
                _ => None,
            };
            let mut around = node.parent();
            let mut entry = false;
            let mut later = false;
            let mut alternative = false;
            while let Some(p) = around {
                entry |= p.kind() == Kind::UseItem;
                alternative |= p.kind() == Kind::OrPat;
                if p.kind() == Kind::PathSeg {
                    let path = p.parent().unwrap();
                    later |= path.children().find(|c| c.kind() == Kind::PathSeg).unwrap().index() != p.index();
                    break;
                }
                around = p.parent();
            }
            if entry || later {
                continue;
            }
            if node.parent().is_some_and(|p| matches!(p.kind(), Kind::PathPat | Kind::TupleStructPat | Kind::StructPat))
                && node.parent().unwrap().children().find(|c| c.kind() == node.kind()).unwrap().index() != u.at
            {
                continue;
            }
            // a later alternative's names stand for the first's
            if alternative && let Some(l) = said && node.parent().is_some_and(|p| matches!(p.kind(), Kind::IdentPat | Kind::FieldPat | Kind::WitnessPat)) {
                *seen.entry("names of later alternatives").or_default() += 1;
                let _ = l;
                continue;
            }
            let want = match said {
                Some(l) if l.kind == LocalKind::Hidden => None,
                Some(l) if l.type_namespace => Some(Space::Type),
                Some(_) => Some(Space::Value),
                // the spelling says it where names are mixed up
                None => match mixed.map(|_| node.text(&file.text)) {
                    Some("t0" | "t1" | "t2") => Some(Space::Type),
                    Some("v0" | "v1" | "v2") => Some(Space::Value),
                    _ => space(node),
                },
            };
            let text = node.text(&file.text);
            let found = by_name
                .get(text)
                .into_iter()
                .flatten()
                .filter(|b| fits(b, want))
                .filter_map(|b| {
                    b.at.iter().find(|(from, to)| (*from..*to).contains(&u.at)).map(|(from, _)| (*from, !b.import, *b))
                })
                .max_by_key(|(from, local, b)| (*from, *local, b.decl))
                .map(|(_, _, b)| b);
            // two names bound at once are an error, so neither meaning counts
            if let (Some(l), Some(b)) = (said, found)
                && names.diags.iter().any(|d| d.code == proverb_resolve::codes::DECLARED_TWICE)
                && b.decl != l.decl
            {
                *seen.entry("uses of a name declared twice, left out").or_default() += 1;
                continue;
            }
            // with a bound that means nothing any more, the compiler doesn't
            // know what kind of parameter this is
            let broken = |d: u32| by_bounds.contains(&d) && has_broken_bound(&uses, tree.node(d));
            if said.is_some_and(|l| broken(l.decl)) || found.is_some_and(|b| broken(b.decl)) {
                *seen.entry("uses of a parameter with a wrong bound, left out").or_default() += 1;
                continue;
            }
            let same = match (said, found) {
                (Some(l), Some(b)) => !b.import && b.decl == l.decl,
                (None, None) => true,
                (None, Some(b)) => b.import,
                (Some(_), None) => false,
            };
            // `S<x>` where the compiler doesn't know `S`, or `x` is of the
            // other kind than `S` takes; and a name that is reported as out of
            // scope but remembered for the message
            if !same {
                let argument = std::iter::successors(node.parent(), |p| p.parent()).any(|p| p.kind() == Kind::GenericArgs);
                let reported = names
                    .diags
                    .iter()
                    .any(|d| d.code == proverb_resolve::codes::UNRESOLVED && d.message.contains(&format!("`{text}`")));
                if (argument && u.def == Def::Unresolved) || (reported && said.is_some_and(|l| l.kind == LocalKind::Held)) {
                    *seen.entry("uses in wrong programs, left out").or_default() += 1;
                    continue;
                }
            }
            // The local proof has no rule for a block import hiding a local.
            if !found.is_some_and(|b| b.import) {
                replay.query(text, want, u.at, said.map(|l| l.decl));
            }
            *seen.entry(match said {
                Some(_) => "uses of local names",
                None => "uses of other names",
            }).or_default() += 1;
            if !same {
                let line = 1 + file.text.as_str()[..node.span().start as usize].matches('\n').count();
                let shown = |d: u32| {
                    let n = tree.node(d);
                    format!("line {}", 1 + file.text.as_str()[..n.span().start as usize].matches('\n').count())
                };
                wrong.push(format!(
                    "{}:{line}: `{text}` in {:?}: compiler {}, rules {}",
                    file.path,
                    node.parent().map(|p| p.kind()),
                    said.map_or(format!("{:?}", u.def), |l| format!("{:?} {}", l.kind, shown(l.decl))),
                    found.map_or("nothing local".into(), |b| format!("{:?} {}", b.space, shown(b.decl))),
                ));
            }
        }
        *seen.entry("uses checked by generated lookup").or_default() += replay.check(&file.path, wrong);
    }
}

/// Whether a name in the bounds of the parameter declared at `name` means
/// nothing.
fn has_broken_bound(uses: &HashMap<u32, Def>, name: Node) -> bool {
    let Some(param) = name.parent() else { return false };
    (name.index() + 1..param.end_index()).any(|i| uses.get(&i) == Some(&Def::Unresolved))
}

/// Whether a bound of the parameter declared at `name` is a type and no
/// trait, as in `k: Lifetime`: then the parameter is a value.
fn bound_by_a_type(r: &Resolved, uses: &HashMap<u32, Def>, name: Node) -> bool {
    let Some(param) = name.parent() else { return false };
    (name.index() + 1..param.end_index()).any(|i| match uses.get(&i) {
        Some(Def::Item(id)) => r.world.item(*id).kind != ItemKind::Interface,
        Some(Def::Builtin(i)) => BUILTIN[*i as usize].2 == Standing::Type,
        Some(Def::Planned(i)) => PLANNED[*i as usize].2 == Standing::Type,
        Some(Def::Local(_) | Def::Member) => true,
        _ => false,
    })
}

/// The program with every local name replaced by one of three, at random and
/// each occurrence on its own. Most results are wrong programs, but the
/// compiler still says what each name means.
fn renamed(r: &Resolved, id: usize, seed: &mut u64) -> Option<(String, HashMap<u32, Space>)> {
    let file = r.world.file(proverb_resolve::FileId(id as u32));
    let tree = &file.parsed.tree;
    if tree.root().has_error() || !file.parsed.diags.is_empty() {
        return None;
    }
    let names = &r.files[id];
    let uses: HashMap<u32, Def> = names.uses.iter().map(|u| (u.at, u.def)).collect();
    let matched = |at: u32| uses.contains_key(&at);
    let mut scopes = Scopes { out: vec![], matched: &matched };
    scopes.walk(tree.root(), &file.text, None);
    // a name keeps its namespace: what a generic parameter is depends on what
    // its bounds mean, which is not what is tested here
    let mut spaces: HashMap<u32, Space> = HashMap::new();
    for u in &names.uses {
        if let Def::Local(l) = u.def {
            let space = if l.type_namespace { Space::Type } else { Space::Value };
            spaces.insert(u.at, space);
            spaces.insert(l.decl, space);
        }
    }
    for b in &scopes.out {
        spaces.entry(b.decl).or_insert(match b.space {
            Space::Value => Space::Value,
            Space::Bounds if bound_by_a_type(r, &uses, tree.node(b.decl)) => Space::Value,
            _ => Space::Type,
        });
    }
    let locals = names.uses.iter().filter(|u| matches!(u.def, Def::Local(_))).map(|u| u.at);
    let mut at: Vec<u32> = scopes.out.iter().filter(|b| !b.import).map(|b| b.decl).chain(locals).collect();
    at.sort();
    at.dedup();
    let mut out = String::new();
    let mut from = 0;
    for i in at {
        let n = tree.node(i);
        if n.kind() != Kind::Ident {
            continue;
        }
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        out.push_str(&file.text.as_str()[from..n.span().start as usize]);
        out.push_str((if spaces[&i] == Space::Type { ["t0", "t1", "t2"] } else { ["v0", "v1", "v2"] })[(*seed >> 33) as usize % 3]);
        from = n.span().end as usize;
    }
    out.push_str(&file.text.as_str()[from..]);
    Some((out, spaces))
}

fn main() {
    let mut seen = BTreeMap::new();
    let mut wrong = Vec::new();
    let std = resolve(PackageSource::from_example("fn main() {}"));
    let count = std.files.len() - 1;
    check(&std, None, None, &mut seen, &mut wrong);
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // `--rename N`: also check N versions of each program with its names mixed up
    let mut times = 0;
    if args.first().is_some_and(|a| a == "--rename") {
        times = args[1].parse().unwrap();
        args.drain(..2);
    }
    let mut seed = 1;
    for path in args {
        let text = std::fs::read_to_string(&path).unwrap();
        let r = resolve(PackageSource::from_example(&text));
        let from = wrong.len();
        check(&r, Some(count), None, &mut seen, &mut wrong);
        if r.files.len() == count + 1 {
            for _ in 0..times {
                let Some((text, spaces)) = renamed(&r, count, &mut seed) else { break };
                let r = resolve(PackageSource::from_example(&text));
                let from = wrong.len();
                check(&r, Some(count), Some(&spaces), &mut seen, &mut wrong);
                *seen.entry("programs with names mixed up").or_default() += 1;
                if wrong.len() > from && std::env::var_os("SHOW").is_some() {
                    println!("{text}\n{}", wrong[from]);
                    return;
                }
            }
        }
        for w in &mut wrong[from..] {
            *w = format!("{path} {w}");
        }
        *seen.entry("programs").or_default() += 1;
    }
    for (what, n) in seen {
        println!("{n:>8} {what}");
    }
    println!("{:>8} differences", wrong.len());
    for w in wrong.iter().take(60) {
        println!("{w}");
    }
    if !wrong.is_empty() {
        std::process::exit(1);
    }
}
