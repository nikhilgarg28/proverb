import sys; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
C='compiler/crates/'
go(C+'core/src/chapter13/check.rs',['b']); go(C+'core/src/chapter13/tests.rs',['b'])
go('lean/Proverb/CoreSpec/Rules.lean',['b']); go('lean/Proverb/CoreSpec/Exec.lean',['b'])
go('lean/Reference/Resolve.lean',[lambda a,b:a.replace('return { w with items, macroSome }','return { w with items := items ++ localItems w, macroSome }')])
go('lean/Reference/rule-revisions.tsv',['ab'])
go(C+'types/src/image.rs',['b']); go(C+'types/src/coherence.rs',['b'])
go(C+'types/src/founded.rs',[lambda a,b:b.replace('            out.push((\n                imp.file,\n                Diagnostic::new(\n',a),lambda a,b:b+None if False else None])
go(C+'types/src/items.rs',['b',None,None,None,'b','b','b'])
go(C+'types/src/lib.rs',['ab'])
go(C+'types/src/check.rs',[None,
 '        // `*f(..)` is the place that an `f` which returns by a borrow returns\n        let borrows = self.f.ret_mode != Mode::Val || f.ret_mode != Mode::Val;\n        // Even without typed output, an ordinary call with no type\n        // arguments can connect a declaring body to a generated member.\n        if self.cx.locals\n            || self.logic\n            || !f.generics.is_empty()\n            || borrows\n            || !self.cx.sigs.declaring_methods.is_empty()\n            || !self.cx.sigs.declaring_helpers().is_empty()\n        {\n',
 lambda a,b:b.replace('if is_ref && !self.is_place(e) {','if is_ref && !self.is_place(e) && !(written == Mode::Shr && self.witness_splice(e)) {'),
 'b',
 lambda a,b:a[:a.index('        let Some(bty) =')]+b])
go(C+'types/src/check/deref.rs',['b','b','b'])
go(C+'types/src/typed_out.rs',['b',None,lambda a,b:a.replace('match n.kind() {','match self.plain(n) {',1),None,None])
go(C+'types/src/typed_out/logic.rs',[lambda a,b:a.replace('match n.kind() {','match self.plain(n) {',1)])
go(C+'elab/src/from_typed.rs',['b','b',None])
go(C+'elab/src/from_typed/logic.rs',[lambda a,b:b.replace('t::Ty::Slice(_) =>','t::Ty::Slice(_) | t::Ty::Str =>'),'ab',None,None])
go(C+'types/tests/ui/generic-methods/errors.txt',['b']); go('diagnostics/P0238.md',['b','b'])
go(C+'resolve/src/resolve.rs',[lambda a,b:a.replace('self.lookup_outer(name) {','self.lookup_outer(name, text) {'),lambda a,b:a.replace('            return self.path(&[name], false);\n',b)])
go('CHANGELOG.md',['a b'])
