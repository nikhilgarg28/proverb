import re
def s(p,*r):
    t=open(p).read()
    for a,b in r:
        assert t.count(a)==1,(p,a[:70],t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
T='crates/types/src/'
s(T+'lib.rs',('''/// What a callback passed at `position` of `f` is called with by `method`,
''','''/// What a trait says of a closure that stands for it (`fn.closure.move.trait`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureInterface {
    /// the method that the closure's body is
    pub method: FnId,
    /// the open function of the logic that says what the method answers
    /// (`fn.closure.function`)
    pub answer: Option<FnId>,
}

/// The members of `interface` as those of a closure's trait: one method, and
/// with it at most one open `logic fn` that gives a proposition about the
/// closure and the method's arguments.
pub fn closure_interface(sigs: &Sigs, interface: ItemId) -> Option<ClosureInterface> {
    let members = sigs.traits.get(&interface)?.methods.as_slice();
    if let &[method] = members {
        let answer = None;
        return Some(ClosureInterface { method, answer });
    }
    let &[a, b] = members else { return None };
    let sig = |id: FnId| &sigs.fns[id.0 as usize];
    let (answer, method) = if sig(a).logic { (a, b) } else { (b, a) };
    let (f, m) = (sig(answer), sig(method));
    let agree = f.logic
        && f.open
        && f.receiver.is_none()
        && matches!(sigs.interner.kind(f.ret), Kind::Prop)
        && f.params.len() == m.params.len() + 1
        && !m.logic
        && !m.erase
        && matches!(m.receiver, Some((Mode::Shr, _)))
        && m.params.iter().all(|p| p.mode != Mode::Mut)
        && matches!(sigs.interner.kind(m.ret), Kind::Bool);
    agree.then_some(ClosureInterface {
        method,
        answer: Some(answer),
    })
}

/// What a callback passed at `position` of `f` is called with by `method`,
'''))
s(T+'check.rs',('''            let method = self.cx.sigs.traits.get(&bound.interface);
            let method = method.and_then(|tr| match tr.methods.as_slice() {
                [id] => Some(&self.cx.sigs.fns[id.0 as usize]),
                _ => None,
            });
''','''            let method = crate::closure_interface(self.cx.sigs, bound.interface);
            let method = method.map(|i| &self.cx.sigs.fns[i.method.0 as usize]);
'''))
D='crates/driver/src/pipeline/callbacks/'
s(D+'diagnostics.rs',('''    let interface = bound.and_then(|b| Some((b.interface, sigs.traits.get(&b.interface)?)));
    let Some((interface, declared)) = interface else {
        return Vec::new();
    };
    let [method] = declared.methods.as_slice() else {
        return Vec::new();
    };
    let method = &sigs.fns[method.0 as usize];
''','''    let interface =
        bound.and_then(|b| Some((b.interface, closure_interface(sigs, b.interface)?)));
    let Some((interface, declared)) = interface else {
        return Vec::new();
    };
    let method = &sigs.fns[declared.method.0 as usize];
'''),('use proverb_types::{Body, FnId, FnSig, Mode as TypeMode, codes, takes_closure};','use proverb_types::{Body, FnId, FnSig, Mode as TypeMode, closure_interface, codes, takes_closure};'))
s(D+'local.rs',('''            let [method] = checked
                .sigs
                .traits
                .get(&bound.interface)?
                .methods
                .as_slice()
            else {
                return None;
            };
            let method = signature(&checked.sigs, *method);
''','''            let interface = proverb_types::closure_interface(&checked.sigs, bound.interface)?;
            let method = signature(&checked.sigs, interface.method);
'''))
s(D+'parameters.rs',('''    let methods = bound.and_then(|b| Some(&sigs.traits.get(&b.interface)?.methods));
    methods.is_some_and(|methods| match methods.as_slice() {
        [method] => {
            let method = &sigs.fns[method.0 as usize];
            closure_inputs(sigs, callee, pos, method).len() == arity(literal)
        }
        _ => false,
    })
''','''    let interface = bound.and_then(|b| closure_interface(sigs, b.interface));
    interface.is_some_and(|interface| {
        let method = &sigs.fns[interface.method.0 as usize];
        closure_inputs(sigs, callee, pos, method).len() == arity(literal)
    })
'''),('''    Body, BodyCall, FnSig, Selected, closure_inputs, implied_places, takes_closure,''','''    Body, BodyCall, FnSig, Selected, closure_inputs, closure_interface, implied_places,
    takes_closure,'''))
