use super::*;
use std::hint::black_box;
use std::time::Instant;

fn nominal(n: u32) -> Ty {
    Ty::Apply(Data::Item(ItemId(n)), vec![], vec![])
}
fn target(n: u32, t: Ty) -> Ty {
    Ty::Apply(Data::Item(ItemId(n)), vec![t], vec![])
}
fn parameter() -> TypeParameter {
    TypeParameter {
        name: Param::At(0),
        copy: false,
        discard: false,
    }
}
fn app(receiver: Ty, q: Ty) -> TraitApplication {
    TraitApplication {
        interface: ItemId(0),
        receiver,
        types: vec![q],
        indices: vec![],
    }
}
fn decl(a: TraitApplication, n: usize) -> ImplDecl {
    ImplDecl {
        source: crate::ImplId(n as u32),
        parameters: if a.receiver.head().is_some() {
            vec![]
        } else {
            vec![parameter()]
        },
        indices: vec![],
        application: a,
        bounds: vec![],
        associated: vec![],
        projected: vec![],
        fixed: vec![],
    }
}
fn head() -> TraitDecl {
    TraitDecl {
        id: ItemId(0),
        fungible: false,
        scope: false,
        parameters: vec![parameter()],
        indices: vec![],
        bounds: vec![],
        associated: vec![],
        typed: false,
        universal: false,
    }
}
fn catalog(impls: Vec<ImplDecl>) -> Catalog {
    let node = Node::new(
        Ok(Declaration::Trait(Candidates::new(head(), impls))),
        vec![],
    );
    let c = Catalog::default();
    c.nodes
        .get_or_init(|| vec![OnceLock::from(Box::new(node))].into_boxed_slice());
    c
}
fn rules(n: u32, open: u32) -> Vec<ImplDecl> {
    let mut v = vec![];
    for i in 1..=n {
        if open == 0 {
            v.push(decl(app(nominal(i), nominal(i)), v.len()));
        }
        v.push(decl(app(nominal(i), nominal(i + n)), v.len()));
    }
    if open > 0 {
        let t = Ty::Param(Param::At(0));
        v.push(decl(app(t.clone(), t.clone()), v.len()));
        for i in 1..open {
            v.push(decl(app(t.clone(), target(2 * n + i, t.clone())), v.len()));
        }
    }
    v
}
#[test]
fn measure() {
    let mut bad = rules(2, 1);
    bad.push(decl(app(nominal(1), nominal(1)), bad.len()));
    assert!(matching::check_coherence(&head(), &bad).is_err());
    for n in [64, 1024] {
        for open in [0, 1, 8, 32] {
            let declarations = rules(n, open);
            let mut build = vec![];
            for _ in 0..9 {
                let start = Instant::now();
                matching::check_coherence(&head(), black_box(&declarations)).unwrap();
                build.push(start.elapsed().as_nanos());
            }
            build.sort();
            let db = catalog(declarations);
            let goals: Vec<_> = (1..=n)
                .flat_map(|i| [app(nominal(i), nominal(i)), app(nominal(i), nominal(i + n))])
                .collect();
            for filtered in [false, true] {
                if filtered && open != 1 {
                    continue;
                }
                let mut times = vec![];
                let mut candidates = 0;
                for g in &goals {
                    let c = db.candidates(g).filter(|d| {
                        !filtered
                            || d.application.receiver.head().is_some() == (g.receiver != g.types[0])
                    });
                    candidates += c.count();
                }
                for run in 0..10 {
                    let start = Instant::now();
                    for j in 0..32768 {
                        let a = black_box(&goals[(j * 40503) & (goals.len() - 1)]);
                        let c = db.candidates(a).filter(|d| {
                            !filtered
                                || d.application.receiver.head().is_some()
                                    == (a.receiver != a.types[0])
                        });
                        let found = matching::select(c, a).unwrap();
                        black_box(found);
                    }
                    if run > 0 {
                        times.push(start.elapsed().as_nanos())
                    }
                }
                times.sort();
                println!(
                    "receivers {n} open {open} filter {filtered} candidates {} select_ns {} coherence_us {}",
                    candidates / goals.len(),
                    times[4] / 32768,
                    build[4] / 1000
                );
            }
        }
    }
}
