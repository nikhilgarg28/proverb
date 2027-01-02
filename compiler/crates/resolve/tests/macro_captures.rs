use proverb_resolve::{Def, PackageSource, parse_all, resolve_parsed, with_std};

#[test]
fn a_closure_argument_captures_the_caller_before_parameter_binding() {
    let code = r#"struct Expr<T> {}
macro fn shield(x: Expr<u32>) -> Expr<u32> {
    `{ let mark = 7u32; $x }`
}
fn caller(mark: u32) -> u32 {
    shield!({ let f = [mark] |mark: u32| mark; f(43u32) })
}"#;
    let sources = with_std(PackageSource::from_example(code));
    let mut parsed = parse_all(&sources, 1);
    let (i, (_, text)) = sources
        .iter()
        .flat_map(|p| &p.files)
        .enumerate()
        .find(|(_, (_, t))| t.contains("macro fn shield"))
        .unwrap();
    parsed[i] = proverb_syntax::parse_direct_captures(text);
    let resolved = resolve_parsed(sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let mut bindings = Vec::new();
    for (names, file) in resolved.files.iter().zip(&resolved.world.files) {
        if file.text.trim() != code {
            continue;
        }
        for u in &names.uses {
            let tok = file.parsed.tree.node(u.at);
            if tok.text(&file.text) == "mark" {
                let Def::Local(local) = u.def else {
                    panic!("{u:?}");
                };
                bindings.push(file.parsed.tree.node(local.decl).span().start as usize);
            }
        }
    }
    let positions: Vec<_> = code.match_indices("mark").map(|(i, _)| i).collect();
    assert_eq!(
        bindings,
        [positions[1], positions[3]],
        "{}",
        resolved.dump()
    );
}
