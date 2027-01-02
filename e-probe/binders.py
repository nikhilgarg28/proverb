from pathlib import Path
f=Path('compiler/crates/types/src/check.rs')
s=f.read_text()
a=s.index('    fn proof_closure(')
b=s.index('    /// `|x: A',a)
c=s[a:b].replace('        let outer = self.hypotheses.len();','''        // In a typed let the forall domains have already been checked.
        // An index such as y[i] needs its base type before checking the
        // rest of the proof can constrain y. Use only the leading forall,
        // leaving implications and the proof itself to elaboration.
        let mut domains = n
            .parent()
            .filter(|p| p.kind() == K::LetStmt)
            .and_then(|p| p.proof_annotation())
            .and_then(proposition_of)
            .map(unparen)
            .filter(|q| q.kind() == K::QuantExpr && q.child(K::Exists).is_none())
            .and_then(|q| q.child(K::Params))
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|p| p.kind() == K::ClosureParam);
        let outer = self.hypotheses.len();''').replace('            let ty = match p.children()', '''            let stated = domains
                .next()
                .and_then(|d| d.child(K::IdentPat)?.child(K::Ident))
                .and_then(|name| self.locals.get(&name.index()))
                .map(|local| local.ty)
                .filter(|&ty| matches!(self.kind(ty), Kind::Std(Std::Snap, _)));
            let ty = match p.children()''').replace('                None => {','                None if let Some(t) = stated => t,\n                None => {')
f.write_text(s[:a]+c+s[b:])
s=f.read_text()
s=s.replace('''                None if let Some(t) = stated => t,
                None => {
                    let ty = self.fresh(VarKind::Any);
                    self.hypotheses.push(ty);
                    ty
                }''','''                None => stated.unwrap_or_else(|| {
                    let ty = self.fresh(VarKind::Any);
                    self.hypotheses.push(ty);
                    ty
                }),''')
f.write_text(s)
