def s(p,*r):
    t=open(p).read()
    for a,b in r:
        assert t.count(a)==1,(p,a[:70],t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
D='driver/src/pipeline/callbacks'
s(D+'/logic.rs',('''use proverb_resolve::{Def, LocalKind, Uses};''','''use proverb_resolve::{Def, LocalKind, Use};'''),
('    pub uses: &\'a Uses,\n',''),
('self.uses.within(at..at + 1).first()?.def','self.used(at)?.def'),
('''    /// A path, where a local's''','''    fn used(&self, at: u32) -> Option<&'a Use> {
        let uses = &self.site.resolved.files[self.site.file.0 as usize].uses;
        uses.within(at..at + 1).first()
    }

    /// A path, where a local's'''),
('''                && names.values().any(|t| t.mentions(part.text(self.src)))
''','''                && names.iter().any(|(&of, t)| {
                    let name = part.text(self.src);
                    tree.node(of).text(self.src) != name && t.mentions(name)
                })
'''))
s(D+'.rs',('mod parameters;','mod logic;\nmod parameters;'),
('''    let [method] = sigs.traits.get(&bound.interface)?.methods.as_slice() else {
        return None;
    };
    let method = signature(sigs, *method);
''','''    let members = closure_interface(sigs, bound.interface)?;
    let method = signature(sigs, members.method);
    let answer = members.answer.map(|id| signature(sigs, id));
'''),
('closure_inputs, items::contract_entries','closure_inputs, closure_interface, items::contract_entries'),
('''    let mut init = Tokens::default();
    let mut fields = Tokens::default();
''','''    let mut init = Tokens::default();
    let mut fields = Tokens::default();
    // What a captured value and a parameter are in the function of the logic
    // that says what the closure answers. An open body names only what every
    // caller sees (`logic.fn.open`).
    let itself = Tokens::invented(format!("_{prefix}Closure"), closure, src);
    let mut named = HashMap::new();
    let shown = Tokens::literal(if answer.is_some() { "pub" } else { "" });
'''),
('''        fields.splice(&quote!([field] ":" [t] ","));
        init.splice(&quote!([field] ":" [value] ","));
''','''        fields.splice(&quote!([shown] [field] ":" [t] ","));
        init.splice(&quote!([field] ":" [value] ","));
        named.insert(declaration, quote!([itself] "." [field]));
'''),
('''    let def = world.file(method.file);
    let def_src = &def.input(method.file);
    let declaration = def.parsed.tree.node(method.node);
''','''    let def = world.file(method.file);
    let def_src = &def.input(method.file);
    let declaration = def.parsed.tree.node(method.node);
    let (mut body, mut result) = (body, result);
'''),
('''    // What the closure needs goes through associated types of the trait.
''','''    let mut said = Tokens::default();
    if let Some(answer) = answer {
        if borrows || !logic::agrees(method, answer, declaration, def_src) {
            return None;
        }
        let written = def.parsed.tree.node(answer.node).child(K::Params)?;
        let mut written = (written.children()).filter(|p| p.kind() == K::Param);
        let names = std::iter::once(&itself).chain(params_by_decl.iter().map(|(_, arg)| arg));
        let mut takes = Tokens::default();
        for name in names {
            let ty = written.next()?.children().find(|n| n.kind().is_type_node())?;
            takes.splice(&quote!([name] ":" [restated(ty)?] ","));
        }
        for (p, (_, arg)) in (params.children())
            .filter(|n| n.kind() == K::ClosureParam)
            .zip(&params_by_decl)
        {
            if let Some(name) = p.child(K::IdentPat).and_then(|n| n.child(K::Ident)) {
                named.insert(name.index(), quote!([arg]));
            }
        }
        let context = logic::Context {
            site,
            sigs,
            body: enclosing,
            view,
            src,
            generics: scope.params,
        };
        let proposition = context.proposition(expr, &named).ok()?;
        let name = Tokens::ident(&answer.name);
        said = quote!("open logic fn" [name] "(" [takes] ") -> Prop {" [proposition] "}");
        let of = Tokens::capture(logic::result_name(declaration)?, def_src);
        result = quote!("(" [of] ":" [result] ")");
        // Only a branch of the program learns what a `matches!` says.
        if inside.clone().any(|i| tree.node(i).kind() == K::MatchesExpr) {
            body = quote!("if (" [body] ") { true } else { false }");
        }
    }
    // What the closure needs goes through associated types of the trait.
'''),
('''        &body,
        &arguments,
        &result,''','''        &body,
        &said,
        &arguments,
        &result,'''),
('''        "{" [associated] "fn" [apply]''','''        "{" [associated] [said] "fn" [apply]'''))
s(D+'/diagnostics.rs',('''                    diags.extend(needs(round, target, *position, c, source));
''','''                    diags.extend(needs(round, target, *position, c, source));
                    diags.extend(unread(round, f, body, target, *position, c));
'''),('''/// The entries of a closure's `needs` that the function''','''/// The part of a closure's body that has no reading in the logic, where the
/// closure stands for a trait with a function of the logic that says what it
/// answers (`fn.closure.function`).
fn unread(
    round: super::Round<'_>,
    f: &FnSig,
    body: &Body,
    target: &FnSig,
    position: usize,
    closure: Node<'_>,
) -> Option<Diagnostic> {
    let sigs = &round.checked.sigs;
    let formal = target.params[position].ty;
    let bound = target.bounds.iter().find(|b| b.receiver == formal)?;
    closure_interface(sigs, bound.interface)?.answer?;
    let world = &round.resolved.world;
    let site = super::Site {
        resolved: round.resolved,
        file: f.file,
    };
    let context = super::logic::Context {
        site,
        sigs,
        body,
        view: proverb_types::View {
            global: &sigs.interner,
            local: &body.local,
        },
        src: &world.file(f.file).input(f.file),
        generics: &f.generics,
    };
    let expr = closure.children().last()?;
    let read = context.proposition(expr, &Default::default());
    let name = &world.item(bound.interface).name;
    read.err().map(|e| e.report(name))
}

/// The entries of a closure's `needs` that the function'''))
