from pathlib import Path
p=Path('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=p.read_text()
s=s.replace('// Keep the leaf contracts and returned proofs in the same declaration\n// order, including when a nested finish supplies several proofs.', '// Return the leaf contracts in declaration order.')
for line in ['    count: usize,','        self.count += 1;', '    bindings: &mut Tokens,','            let proof = Tokens::ident(format!("leaf{}", leaves.count));','            bindings.splice(&quote!(","[proof]));','    let mut finish_args = Tokens::default();','    let mut moves = Tokens::default();','    let mut finish = Tokens::default();','        let part = Tokens::ident(format!("part{}", parts.len()));','        finish_args.splice(&quote!([evidence] ","));','            let mut bindings = Tokens::default();','                &mut bindings,','        finish.splice(&quote!([field] ":" [part] ","));']:
    s=s.replace(line+'\n','')
s=s.replace('leaves, bindings, visiting','leaves, visiting')
a=s.index('            moves.splice(')
s=s[:a]+s[s.index('        } else {',a):]
a=s.index('            moves.splice(')
s=s[:a]+s[s.index('            equations.splice(',a):]
a=s.index('        "let p = snap!(self);')
s=s[:a]+'''        "let out # (eq) =" [lib] "::partial::finish<" [original] [args] ">(self);"
'''+s[s.index('        "out # (eq',a):]
p.write_text(s)
