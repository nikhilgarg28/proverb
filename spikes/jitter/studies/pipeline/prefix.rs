// Standalone A/B of the public typecheck entry points at the same resolved input.
use proverb_resolve::{PackageSource, StdPrefix, parse_all, resolve_beside};
use proverb_types::{TypesPrefix, check_beside_prefix, check_with_prefix};
use std::time::Instant;

fn main() {
    let target = proverb_target::Target::host();
    let std = StdPrefix::new(target, 4);
    let prefix = TypesPrefix::new(&std, 4);
    println!("functions,round,with_std_ms,beside_std_ms");
    for count in [1, 100, 1000, 5000] {
        let s: String = (0..count)
            .map(|i| format!("pub fn leaf{i}() -> u32 {{ {i}u32 }}\n"))
            .collect();
        let sources = PackageSource::from_example(&s);
        let parsed = parse_all(&sources, 4);
        let r = resolve_beside(&std, sources, parsed, 4);
        assert_eq!(r.errors(), 0);
        for round in 0..18 {
            let mut ms = [0.; 2];
            for j in 0..2 {
                let i = (round + j) % 2;
                let start = Instant::now();
                let result = if i == 0 {
                    check_with_prefix(&prefix, &r, 4, true, target)
                } else {
                    check_beside_prefix(&prefix, &r, 4, true, target)
                };
                ms[i] = start.elapsed().as_secs_f64() * 1000.;
                assert_eq!(result.errors(), 0);
            }
            if round >= 2 {
                println!("{count},{round},{:.4},{:.4}", ms[0], ms[1]);
            }
        }
    }
}
