// Included only in the private-array benchmark adapter.
fn portable(prepared: Prepared<'_>, id: usize, args: &[String]) {
    let root = std::path::Path::new(&args[2]);
    let p = prepared.program();
    let plan = prepared.optimization(id).unwrap().plan;
    let candidate = plan
        .scalar
        .as_ref()
        .expect("expected scalar fusion candidate");
    let selected = candidate.selected().is_some();
    std::fs::write(root.join("selected"), selected.to_string()).unwrap();
    std::fs::write(root.join("distance"), candidate.distance.to_string()).unwrap();
    let mut check = p.clone();
    check.functions[id] = (*candidate.body).clone();
    proverb_codegen::verify(&check, 1).unwrap();

    for fused in [false, true] {
        // For declined candidates measure the hypothetical rewrite in a
        // fresh, structurally checked image. Normal choices use production selection.
        let image = if fused && !selected { &check } else { p };
        let interface = proverb_codegen::Interface::new(image, 1).unwrap();
        let opts = Options::model_memory();
        let input = Prepared::for_roots(interface, &opts, &[id])
            .unwrap()
            .with_scalar_fusion(fused);
        let suffix = if fused { "after" } else { "before" };
        let name = format!("pv_f{id}");
        let mut c = proverb_backend_c::emit_prepared(&input).unwrap();
        c.push_str(&format!(
            "\nuint32_t bench(const void *x) {{ return {name}((void *)x); }}\n"
        ));
        std::fs::write(root.join(format!("c-{suffix}.c")), c).unwrap();
        let cl = proverb_backend_cranelift::emit_prepared(
            &input,
            &proverb_backend_cranelift::NativeOptions {
                optimize: true,
                retain_ir: false,
            },
        )
        .unwrap();
        std::fs::write(root.join(format!("cl-{suffix}.o")), cl.object).unwrap();
        std::fs::write(root.join("symbol"), name).unwrap();
        for cpu in ["x86-64", "native"] {
            let opt = NativeOptions {
                optimize: true,
                retain_ir: true,
            };
            if fused && selected {
                assert!(input.scalar_body(id).is_some());
            }
            let out = emit_for_cpu(&input, &opt, None, cpu.parse().unwrap()).unwrap();
            std::fs::write(root.join(format!("{cpu}-{suffix}.o")), out.object).unwrap();
            std::fs::write(root.join(format!("{cpu}-{suffix}.ll")), out.ir.unwrap()).unwrap();
        }
    }
}
