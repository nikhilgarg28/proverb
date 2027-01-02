from pathlib import Path as P
p=P('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=p.read_text().replace('let mut returns = Tokens::default();','let mut originals = Vec::new();\n    let mut has_array = false;')
s=s.replace('        let forward;', '        let forward;\n        let returned;')
s=s.replace('            // Name a local companion','            returned = quote!([lib] "::logical::sym(" [t] "::returns(v." [field] "))");\n            // Name a local companion')
i=s.index('            returns.splice(')
j=s.index('            close_args.',i)
s=s[:i]+'''            has_array = true;
            returned = quote!([lib] "::logical::sym(" [partial] "::internal_array_returns" [params] "(v." [field] "))");
'''+s[j:]
s=s.replace('            slot = quote!([lib] "::partial::Slot<"', '            returned = quote!("_");\n            slot = quote!([lib] "::partial::Slot<"')
s=s.replace('        parts.push((field, slot, forward));','        originals.push((quote!([field]), t, returned));\n        parts.push((field, slot, forward));')
s=s.replace('    let restore = restore_proof(lib, &companion, &original, &args, &parts);','''    let restore = restore_proof(lib, &companion, &quote!("let q: Snap<Self> =" [original] [args] "::opened(v);"), &parts);
    let returns = if has_array {
        restore_proof(lib, &original, &quote!("let p = v; let q = Self::value(Self::opened(v), Self::opens(v));"), &originals)
    } else {
        quote!("_")
    };''')
s=s.replace('    original: &Tokens,\n    args: &Tokens,','    bindings: &Tokens,').replace('        "let q: Snap<Self> =" [original] [args] "::opened(v);"','        [bindings]').replace('                &quote!("Row"),\n                &Tokens::default(),','                &quote!("let q = Row::opened(v);"),').replace('[returns] "_ }"','[returns] " }"')
p.write_text(s)
