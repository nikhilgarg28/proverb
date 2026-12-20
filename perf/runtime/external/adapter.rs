// Compiled only in a temporary copy of the LLVM backend. Publish exactly
// one private entry with the already-lowered (ptr[, ptr]) -> i32 ABI.
fn expose(ir: &mut String, p: &Program) {
    // Check the exact operand bundle before LLVM can fold it away.
    if let Some(expected) = std::env::args()
        .nth(7)
        .and_then(|s| s.strip_prefix("prefix-")?.parse::<u64>().ok())
    {
        let bundles = ir.matches("\"dereferenceable\"").count();
        assert_eq!(bundles, usize::from(expected != 0));
        if expected != 0 {
            assert!(ir.contains(&format!("\"dereferenceable\"(ptr %a0, i64 {expected})")));
        }
    }
    // Isolate the hint from the shared rewrite in the benchmark only.
    if std::env::args().nth(7).as_deref() == Some("omit-readable") {
        let line = ir
            .lines()
            .find(|s| s.contains("\"dereferenceable\""))
            .unwrap();
        assert!(
            line.trim_start()
                .starts_with("call void @llvm.assume(i1 true)")
        );
        *ir = ir.replacen(line, "", 1);
        assert!(!ir.contains("\"dereferenceable\""));
    }
    let (id, f) = kernel(p);
    let sig = match f.params.len() {
        1 => "ptr %a0",
        2 => "ptr %a0, ptr %a1",
        _ => panic!("unexpected parameter count"),
    };
    let header = format!("define internal i32 @pv_f{id}({sig})");
    assert_eq!(ir.matches(&header).count(), 1);
    *ir = ir.replace(&header, &format!("define i32 @bench({sig})"));
}

fn kernel(p: &Program) -> (usize, &Function) {
    let mut candidates = p
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name.ends_with("::distance"));
    let (id, f) = candidates.next().unwrap();
    assert!(candidates.next().is_none() && f.linkage.is_internal());
    assert_eq!(p.types[f.result.0], Type::U32);
    let bits = std::env::args().nth(3).unwrap();
    for param in &f.params {
        assert_eq!(param.mode, Mode::Shared);
        let Type::Array(item, len) = p.types[f.locals[param.local.0].ty.0] else {
            panic!()
        };
        let expected = std::env::args().nth(6).map_or(8192, |s| s.parse().unwrap());
        assert_eq!(len, expected);
        assert_eq!(
            p.types[item.0],
            match bits.as_str() {
                "8" => Type::Integer {
                    bits: 8,
                    signed: false
                },
                "32" => Type::U32,
                _ => panic!(),
            }
        );
    }
    (id, f)
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let p: Program = serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    let (id, f) = kernel(&p);
    assert_eq!(f.params.len().to_string(), args[4]);
    let options = Options::model_memory();
    let interface = proverb_codegen::Interface::new(&p, 1).unwrap();
    let prepared = Prepared::for_roots(interface, &options, &[id]).unwrap();
    let opt = NativeOptions {
        optimize: true,
        retain_ir: true,
    };
    let out = emit_for_cpu(&prepared, &opt, None, args[5].parse().unwrap()).unwrap();
    std::fs::write(&args[2], out.object).unwrap();
    std::fs::write(format!("{}.ll", args[2]), out.ir.unwrap()).unwrap();
}
