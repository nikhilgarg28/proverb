use petgraph::algo::tarjan_scc;
use petgraph::graph::{DiGraph, NodeIndex};
use petgraph::visit::EdgeRef;
use quote::ToTokens;
use std::collections::{BTreeMap, HashMap, HashSet};
use syn::*;

const MUT: &[&str] = &["Mutex","RwLock","RefCell","Cell","OnceCell","OnceLock","LazyLock","Lazy","LazyCell","UnsafeCell","ArcSwap","ArcSwapOption","AtomicCell","DashMap","DashSet","SegQueue","ArrayQueue","ReentrantMutex","FairMutex","FairRwLock","AtomicRefCell","GILOnceCell","SyncCell","TrackedCell","Watch","SyncOnceCell"];
const STRONG: &[&str] = &["Arc","Rc","ArcBorrow","TArc","ThinArc"];
const NONE: &[&str] = &["Weak","PhantomData","NonNull","AtomicPtr","WeakSender","WeakUnboundedSender","WeakRc","WeakArc"];
const SEND: &[&str] = &["Sender","SyncSender","UnboundedSender"];
const RECV: &[&str] = &["Receiver","UnboundedReceiver"];

struct Def { name: String, file: String, fields: Vec<(String, Type)>, alias: bool, line: String }
#[derive(Clone, Copy, Default, Debug)]
struct F { arc: bool, cell: bool, send: bool }

fn is_test(attrs: &[Attribute]) -> bool { attrs.iter().any(|a| { let s = a.to_token_stream().to_string(); s.contains("cfg") && (s.contains("(test") || s.contains("loom")) && !s.contains("not (") }) }

fn items(items: &[Item], file: &str, out: &mut Vec<Def>) {
    for i in items { match i {
        Item::Struct(s) if !is_test(&s.attrs) => out.push(Def { name: s.ident.to_string(), file: file.into(), alias: false, line: String::new(),
            fields: s.fields.iter().enumerate().map(|(n, f)| (f.ident.as_ref().map(|i| i.to_string()).unwrap_or(n.to_string()), f.ty.clone())).collect() }),
        Item::Enum(e) if !is_test(&e.attrs) => out.push(Def { name: e.ident.to_string(), file: file.into(), alias: false, line: String::new(),
            fields: e.variants.iter().flat_map(|v| v.fields.iter().map(move |f| (v.ident.to_string(), f.ty.clone()))).collect() }),
        Item::Type(t) if !is_test(&t.attrs) => out.push(Def { name: t.ident.to_string(), file: file.into(), alias: true, line: String::new(), fields: vec![("=".into(), (*t.ty).clone())] }),
        Item::Mod(m) if !is_test(&m.attrs) => if let Some((_, it)) = &m.content { items_(it, file, out) },
        _ => {}
    }}
}
fn items_(i: &[Item], f: &str, o: &mut Vec<Def>) { items(i, f, o) }

fn walk(ty: &Type, f: F, hit: &mut dyn FnMut(&str, F), hidden: &mut dyn FnMut(F, String)) {
    match ty {
        Type::Path(p) => {
            if let Some(q) = &p.qself { let _ = q; return; }
            let Some(seg) = p.path.segments.last() else { return };
            let n = seg.ident.to_string();
            let mut g = f;
            if NONE.contains(&n.as_str()) { return; }
            if n.starts_with("Atomic") && !MUT.contains(&n.as_str()) { return; }
            if MUT.contains(&n.as_str()) { g.cell = true }
            else if STRONG.contains(&n.as_str()) { g.arc = true }
            else if SEND.contains(&n.as_str()) { g.send = true }
            else if RECV.contains(&n.as_str()) { g.arc = true; g.cell = true }
            else if n == "BoxFuture" || n == "LocalBoxFuture" || n == "BoxStream" { hidden(g, n.clone()) }
            else { hit(&n, g) }
            if let PathArguments::AngleBracketed(a) = &seg.arguments { for x in &a.args { match x {
                GenericArgument::Type(t) => walk(t, g, hit, hidden), _ => {} } } }
        }
        Type::TraitObject(t) => hidden(f, t.to_token_stream().to_string()),
        Type::Tuple(t) => for e in &t.elems { walk(e, f, hit, hidden) },
        Type::Array(a) => walk(&a.elem, f, hit, hidden),
        Type::Slice(a) => walk(&a.elem, f, hit, hidden),
        Type::Paren(a) => walk(&a.elem, f, hit, hidden),
        Type::Group(a) => walk(&a.elem, f, hit, hidden),
        _ => {}
    }
}

fn main() {
    let verbose = std::env::args().nth(1).unwrap_or_default();
    let mut dirs: Vec<_> = std::fs::read_dir("/tmp/scan/crates").unwrap().map(|e| e.unwrap().path()).collect();
    dirs.sort();
    let (mut types, mut shared_mut, mut bad, mut crates, mut hid, mut cells, mut sendc) = (0, 0, 0, 0, 0, 0, 0);
    let mut unparsed = 0;
    for d in dirs {
        let krate = d.file_name().unwrap().to_string_lossy().to_string();
        let mut defs = vec![];
        for e in walkdir::WalkDir::new(&d).into_iter().flatten() {
            let p = e.path(); let s = p.to_string_lossy();
            if p.extension().map_or(true, |x| x != "rs") || ["/tests/","/benches/","/examples/","/loom/","/test/","/tests.rs","/test.rs","/build.rs"].iter().any(|x| s.contains(x)) { continue }
            let Ok(src) = std::fs::read_to_string(p) else { continue };
            match parse_file(&src) { Ok(f) => items(&f.items, &s.replace(&*d.to_string_lossy(), ""), &mut defs), Err(_) => unparsed += 1 }
        }
        crates += 1; types += defs.iter().filter(|d| !d.alias).count();
        let mut by: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, d) in defs.iter().enumerate() { by.entry(&d.name).or_default().push(i) }
        let mut g: DiGraph<usize, (F, String)> = DiGraph::new();
        let ix: Vec<NodeIndex> = (0..defs.len()).map(|i| g.add_node(i)).collect();
        for (i, def) in defs.iter().enumerate() {
            let mut any_sm = false;
            for (fname, ty) in &def.fields {
                let text = format!("{}.{}: {}", def.name, fname, ty.to_token_stream().to_string().replace(' ', ""));
                let mut es = vec![]; let mut hs = vec![];
                walk(ty, F::default(), &mut |n, f| es.push((n.to_string(), f)), &mut |f, s| hs.push((f, s)));
                for (n, f) in es {
                    if let Some(c) = by.get(n.as_str()) {
                        let same: Vec<_> = c.iter().filter(|&&j| defs[j].file == def.file).collect();
                        let dir = |s: &str| s.rsplit_once('/').map(|x| x.0.to_string()).unwrap_or_default();
                        let near: Vec<_> = c.iter().filter(|&&j| dir(&defs[j].file) == dir(&def.file)).collect();
                        let pick = if !same.is_empty() { same } else if !near.is_empty() { near } else { c.iter().collect() };
                        if pick.len() > 1 && defs[*pick[0]].file != def.file { continue } // ambiguous name
                        for &j in pick { g.add_edge(ix[i], ix[j], (f, text.clone())); }
                    }
                }
                if hs.iter().any(|(f, _)| f.cell) { hid += 1; if verbose == "hidden" { println!("{krate}\t{text}") } }
                let t = ty.to_token_stream().to_string();
                if MUT.iter().any(|m| t.contains(&format!("{m} <"))) { cells += 1 }
                if (t.contains("Arc <") || t.contains("Rc <")) && MUT.iter().any(|m| t.contains(&format!("{m} <"))) { any_sm = true }
            }
            if any_sm { shared_mut += 1 }
        }
        for with_send in [false, true] {
            let h = g.filter_map(|_, n| Some(*n), |_, e| if e.0.send && !with_send { None } else { Some(e.clone()) });
            for c in tarjan_scc(&h) {
                let set: HashSet<_> = c.iter().copied().collect();
                let es: Vec<_> = h.edge_references().filter(|e| set.contains(&e.source()) && set.contains(&e.target())).collect();
                let (a, m, s) = es.iter().fold((false, false, false), |x, e| (x.0 | e.weight().0.arc, x.1 | e.weight().0.cell, x.2 | e.weight().0.send));
                if with_send { if s { sendc += 1; if verbose == "send" { println!("{krate}: {:?}", es.iter().filter(|e| e.weight().0.send).map(|e| e.weight().1.clone()).collect::<Vec<_>>()) } } continue }
                if a && m {
                    bad += 1;
                    let mut lines: BTreeMap<String, String> = BTreeMap::new();
                    for e in &es { if e.weight().0.arc || e.weight().0.cell { lines.insert(e.weight().1.clone(), format!("{}{}", if e.weight().0.arc { "A" } else { "" }, if e.weight().0.cell { "M" } else { "" })); } }
                    if verbose == "bad" { println!("## {krate}: {} types ({})", c.len(), c.iter().take(8).map(|n| defs[h[*n]].name.clone()).collect::<Vec<_>>().join(", "));
                        println!("   {}", defs[h[c[0]]].file);
                        for (l, k) in lines.iter().take(10) { println!("   [{k}] {}", &l[..l.len().min(170)]) } }
                }
            }
        }
    }
    eprintln!("crates {crates}, structs+enums {types}, types with a field Arc/Rc of a cell {shared_mut}, fields with a cell {cells}, groups refused {bad}, fields with hidden contents in a cell {hid}, sender circles {sendc}, unparsed files {unparsed}");
}
