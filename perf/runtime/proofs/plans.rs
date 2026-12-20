// Standalone measurement. Time only the shared planning API on the same
// selected functions, excluding verification, root selection and emission.
use proverb_codegen::{Interface, Options, Prepared, VerifiedProgram, optimize::Reduction};
use std::{hint::black_box, time::Instant};

fn sample(prepared: &Prepared<'_>, ids: &[usize]) -> u128 {
    let mut times = [0; 21];
    for ns in &mut times {
        let start = Instant::now();
        for _ in 0..512 {
            for &id in ids {
                black_box(prepared.optimization(id));
            }
        }
        *ns = start.elapsed().as_nanos() / 512;
    }
    times.sort_unstable();
    times[10]
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let p = serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    let image = VerifiedProgram::new(p, 1).unwrap();
    let ir = image.interface().program();
    let roots: Vec<_> = if args[2] == "private" {
        ir.functions
            .iter()
            .enumerate()
            .filter_map(|(i, f)| {
                (f.name.ends_with("::distance") || f.name.ends_with("::process")).then_some(i)
            })
            .collect()
    } else {
        image.exported_functions().map(|(i, _)| i).collect()
    };
    assert!(!roots.is_empty());
    let opts = Options::model_memory();
    let cached = Prepared::for_roots(image.interface(), &opts, &roots).unwrap();
    let fresh = Prepared::for_roots(Interface::new(ir, 1).unwrap(), &opts, &roots).unwrap();
    let ids = cached.emitted_functions().collect::<Vec<_>>();
    assert!(fresh.emitted_functions().eq(ids.iter().copied()));
    let mut planned = 0;
    let mut fills = 0;
    let mut threshold = 0;
    let mut window = 0;
    let mut diffusion = 0;
    let mut candidates = 0;
    let mut selected = 0;
    let (mut copies, mut maps, mut dense) = (0, 0, 0);
    let mut tables = 0;
    let mut ranks = 0;
    let mut rewritten = ir.clone();
    let (mut dot, mut sad, mut product) = (0, 0, 0);
    for &id in &ids {
        if let Some(a) = cached.optimization(id) {
            assert!(!a.reused && cached.optimization(id).unwrap().reused);
            assert!(!fresh.optimization(id).unwrap().reused);
            planned += 1;
            copies += usize::from(a.plan.without_repeat.is_some());
            maps += a.plan.rewrite(true).byte_maps().len();
            dense += usize::from((0..ir.functions[id].statements.len()).any(|k| {
                a.plan
                    .rewrite(true)
                    .dense(proverb_erase::StmtId(k))
                    .is_some()
            }));

            tables += usize::from(a.plan.table.is_some());
            ranks += usize::from(a.plan.rank.is_some());
            if let Some(body) = a.plan.rewrite(true).body() {
                rewritten.functions[id] = body.clone();
            }
            fills += a.plan.fills().count();
            if let Some(fusion) = &a.plan.scalar {
                candidates += 1;
                selected += usize::from(fusion.selected().is_some());
            }
            match &a.plan.reduction {
                Some(Reduction::Diffusion(_)) => diffusion += 1,
                Some(Reduction::Window(_)) => window += 1,
                Some(Reduction::Threshold(_)) => threshold += 1,
                Some(Reduction::Dot(_)) => dot += 1,
                Some(Reduction::Sad(_)) => sad += 1,
                Some(Reduction::ByteProduct { .. }) => product += 1,
                None => (),
            }
        }
    }
    proverb_codegen::verify(&rewritten, 1).unwrap();
    println!(
        "{},{planned},{fills},{dot},{sad},{product},{threshold},{window},{diffusion},{candidates},{selected},{tables},{ranks},{copies},{maps},{dense},{},{}",
        ids.len(),
        sample(&fresh, &ids),
        sample(&cached, &ids)
    );
}
