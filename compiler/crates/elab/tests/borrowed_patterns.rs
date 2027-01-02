//! Exercise typed binding modes through Core checking. These programs
//! depend on no library declarations, so each can use a fresh store.
use proverb_core::chapter13 as c;
use proverb_elab::from_typed::{Env, FactSearch, elaborate_program};
use proverb_resolve::{PackageSource, resolve};
use proverb_types::{check_with_locals, typed_out};

fn check(text: &str) -> Result<(), c::check::Rule> {
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let decls: Vec<_> = typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, tree)| tree.unwrap())
        .collect();
    let mut st = c::new_store();
    let env = Env::empty(64).with(&mut st, &decls);
    let program = elaborate_program(&mut st, &env, &decls)
        .unwrap()
        .after(c::prelude());
    c::check::check_program_with(&mut st, &program, Some(&FactSearch))
        .map(|_| ())
        .map_err(|e| e.rule)
}

#[test]
fn field_bindings_hold_the_selected_field() {
    for (body, ok) in [
        ("let Pair { x: a, y: _ } = &p; p.x = 7u32; *a", false),
        ("let Pair { x: a, y: _ } = &p; p.y = 7u32; *a", true),
        ("let Pair { x: a, y: _ } = &mut p; p.x = 7u32; *a", false),
        ("let Pair { x: a, y: _ } = &mut p; *a = 7u32; *a", true),
    ] {
        let src = format!("struct Pair {{ x:u32, y:u32 }} fn f(p: &mut Pair) -> u32 {{ {body} }}");
        let expected = if ok {
            Ok(())
        } else {
            Err(c::check::Rule::CheckHold)
        };
        assert_eq!(check(&src), expected, "{src}");
    }
}

#[test]
fn conditional_binding_ends_on_success_and_on_a_failed_link() {
    for (body, ok) in [
        (
            "if let Slot::Full(a) = &p { *p = Slot::Empty; *a } else { 0u32 }",
            false,
        ),
        ("if let Slot::Full(a) = &p { *a } else { 0u32 }", true),
        ("let Slot::Full(a) = &p else { return 0u32; }; *a", true),
        (
            "let Slot::Full(a) = &p else { return 0u32; }; *p = Slot::Empty; *a",
            false,
        ),
        (
            "if let Slot::Full(a) = &mut p && flag { *a = 1u32; } else { *p = Slot::Empty; } *p = Slot::Empty; 0u32",
            true,
        ),
        (
            "while let Slot::Full(a) = &mut p && flag { *a = 1u32; break; } *p = Slot::Empty; 0u32",
            true,
        ),
    ] {
        let src = format!(
            "enum Slot {{ Empty, Full(u32) }} fn f(p: &mut Slot, flag: bool) -> u32 {{ {body} }}"
        );
        let expected = if ok {
            Ok(())
        } else {
            Err(c::check::Rule::CheckHold)
        };
        assert_eq!(check(&src), expected, "{src}");
    }
}
