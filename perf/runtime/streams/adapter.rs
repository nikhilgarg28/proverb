// Only compiled in a temporary copy of the LLVM backend by external/run.py.
fn kernel(p: &Program) -> (usize, &Function) {
    let mut entries = p
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name.ends_with("::process"));
    let (id, f) = entries.next().unwrap();
    assert!(entries.next().is_none() && f.linkage.is_internal());
    assert_eq!(p.types[f.result.0], Type::U32);
    assert_eq!(f.params.len(), 5);
    for (i, param) in f.params.iter().enumerate() {
        let t = &p.types[f.locals[param.local.0].ty.0];
        if i < 2 {
            assert_eq!(param.mode, [Mode::Shared, Mode::Mutable][i]);
            let Type::Array(item, 2097152) = t else {
                panic!()
            };
            assert_eq!(
                p.types[item.0],
                Type::Integer {
                    bits: 8,
                    signed: false
                }
            );
        } else {
            assert_eq!(param.mode, Mode::Value);
            assert_eq!(*t, Type::U32);
        }
    }
    (id, f)
}

fn expose(ir: &mut String, p: &Program) {
    let (id, _) = kernel(p);
    let sig = "ptr %a0, ptr %a1, i32 %a2, i32 %a3, i32 %a4";
    let header = format!("define internal i32 @pv_f{id}({sig})");
    assert_eq!(ir.matches(&header).count(), 1);
    // The lanes harness supplies two complete disjoint fixed arrays.
    // Exercise the real private-definition attributes just for that ABI.
    // Keep the default raw entry for all other measurements.
    let abi_mode = std::env::args().nth(5);
    let signature = match abi_mode.as_deref() {
        Some("old" | "new") => {
            let layouts = proverb_codegen::native_layout::layouts(p).unwrap();
            let mut abi = abi::Abi::function(p, &layouts, id, false);
            abi.checked_borrows(p, &p.functions[id]);
            let args = abi.params().into_iter().enumerate()
                .map(|(i, ty)| format!("{ty} %a{i}")).collect::<Vec<_>>().join(", ");
            if abi_mode.as_deref() == Some("old") {
                args.replace(" dereferenceable(2097152)", "")
            } else {
                args
            }
        }
        _ => sig.to_owned(),
    };
    *ir = ir.replace(&header, &format!("define i32 @bench({signature})"));
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let p: Program = serde_json::from_slice(&std::fs::read(&args[1]).unwrap()).unwrap();
    let (id, _) = kernel(&p);
    let options = Options::model_memory();
    let interface = proverb_codegen::Interface::new(&p, 1).unwrap();
    let prepared = Prepared::for_roots(interface, &options, &[id]).unwrap();
    let opt = NativeOptions {
        optimize: true,
        retain_ir: true,
    };
    let prepared = prepared.with_scalar_fusion(args.get(4).is_none_or(|arg| arg != "control"));
    let out = emit_for_cpu(&prepared, &opt, None, args[3].parse().unwrap()).unwrap();
    if args.get(4).is_some_and(|v| v == "timings") {
        println!(
            "{} {} {} {} {}",
            out.lower_ms, out.packing_ms, out.verify_ms, out.optimize_ms, out.object_ms
        );
    } else if args.len() > 4 {
        println!("{}", out.analysis_ms);
    }
    std::fs::write(&args[2], out.object).unwrap();
    std::fs::write(format!("{}.ll", args[2]), out.ir.unwrap()).unwrap();
}
