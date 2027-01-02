from pathlib import Path
s=Path('std/partial.prvb').read_text()
a=s.index('pub fn finish_mut<')
b=s.index('#[attr(Erase)]\nfn scalar_images',a)
c=s.find('impl Partible for f32')
if c>=0:s=s[:c]
base=s[:a]+s[b:]
Path('trial-d/base.txt').write_text(base)
loan=s[a:b]
i=loan.index('    let write:')
loan=loan[:i]+'''    let _all: @(forall |w: Snap<T>| T::full(T::opened(w))) = |w| T::opens(w);
    let out = &mut view_mut_from<Partial<T>, T>(&mut p, T::value(q, h), |w: Snap<T>| T::opened(w))
        # (_, T::closes(q, h), one, _, _);
    out # (_, _, prove!(_) by STRATEGY)
}
'''
prefix='''use std::partial::{Partible, Partial};
use foundation::mem::{reinterprets, view_mut_from};
use foundation::logical::{sym, trans, subst, List};
use foundation::proof::{Goal, Proof, Term, Fact};
'''+s[s.index('logic fn unique<'):s.index('pub fn finish<')]
special='''logic fn apply_at(g: Goal, facts: List<Fact>, w: Term) -> Option<Proof> {
    match facts {
        List::Nil => None,
        List::Cons(f, rest) => match f.specialize(w) {
            Some(h) => match g.have(h).check() {
                Some(p) => Some(p),
                None => apply_at(g, rest, w),
            },
            None => apply_at(g, rest, w),
        },
    }
}

logic fn remaining(g: Goal) -> Option<Proof> {
    let goal = g.substitute();
    match goal.want() {
        Term::Call(_, Term::Call(_, w)) => apply_at(goal, goal.facts(), w),
        _ => None,
    }
}

'''
for i,st in enumerate(['|g: Goal| g.substitute().search(names!())','|g: Goal| g.substitute().check()','remaining','|g: Goal| g.search(names!())']):
 Path('trial-d/mut%d.prvb'%i).write_text(prefix+(special if i==2 else '')+loan.replace('STRATEGY',st))
Path('trial-d/mut4.prvb').write_text(prefix+loan.replace('let out = &mut view_mut_from','(view_mut_from').replace('one, _, _);\n    out #','one, _, _)) #').replace('STRATEGY','|g: Goal| g.substitute().search(names!())'))
