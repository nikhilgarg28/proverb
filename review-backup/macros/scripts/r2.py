import sys; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
C='compiler/crates/'
def founded(a,b): return b.replace('            out.push((\n                imp.file,\n                Diagnostic::new(\n',a)
go(C+'types/src/founded.rs',[founded,lambda a,b:a+'}\n\n'+b])
go(C+'types/src/items.rs',['a',
 lambda a,b:a.replace('resolved: &Resolved, threads: usize) -> Sigs','resolved: &Resolved, threads: usize, target: proverb_target::Target) -> Sigs').replace('collect_library(resolved, threads).0','collect_library(resolved, threads, target).0').replace('pub(crate) fn collect_library(resolved: &Resolved, threads: usize) -> (Sigs, Producers)','pub(crate) fn collect_library(\n    resolved: &Resolved,\n    threads: usize,\n    target: proverb_target::Target,\n) -> (Sigs, Producers)').replace('identities, threads, None, false, None, None)','identities, threads, target, None, None, None)'),
 lambda a,b:a.replace('threads, cache, verify, prefix','threads, target, cache, prefix')])
go(C+'types/src/lib.rs',['        let (mut sigs, producers) = items::collect_library(resolved, threads, std.target());\n',
 lambda a,b:a.replace('            files.iter_mut().for_each(FileTypes::order);\n',b),
 lambda a,b:a.replace('    files.iter_mut().for_each(FileTypes::order);\n',b)])
go(C+'types/src/check.rs',[lambda a,b:a+'}\n\n'+b])
go(C+'types/src/typed_out.rs',[
 lambda a,b:a.replace('n.kind() == K::ParenExpr','self.plain(n) == K::ParenExpr')+'            }\n'+b[b.index('            // nor of'):],
 lambda a,b:a+'    }\n\n'+b,
 'a'])
s=open(C+'types/src/typed_out.rs').read()
ends='''        // RFC 0239. A complete set of unguarded tags moves the token
        // even though there is no payload binding to set `moves`.
        let ends_token = self.body.exprs.get(&scrut.index()).is_some_and(|&ty| {
            let Kind::Adt(id, _) = self.view.kind(ty) else {
                return false;
            };
            self.sigs.adts.get(&id).is_some_and(|adt| {
                adt.not_discard
                    && !adt.variants.is_empty()
                    && adt.variants.iter().all(|v| {
                        v.payload.is_empty()
                            && arms
                                .iter()
                                .any(|a| a.guard.is_none() && a.pat.names_variant(&v.name))
                    })
            })
        });
'''
old='        let scrutinee = self.scrutinee(scrut, moves)?;\n        if matches!(self.form'
assert s.count(old)==1
s=s.replace(old,ends+old.replace('moves)','moves || ends_token)'))
open(C+'types/src/typed_out.rs','w').write(s)
go(C+'elab/src/from_typed.rs',[lambda a,b:b.replace('let snapshot =','let fixed =')])
go(C+'elab/src/from_typed/logic.rs',[lambda a,b:b.replace('            K::Struct { fields, base: None } if let t::Ty::Snap(u) = self.d.ty(e.ty) => {\n',a),
 lambda a,b:a+'                        continue;\n                    }\n'+b])
go(C+'types/src/replay.rs',[lambda a,b:a+b.split('\n',1)[1]])
D='proverb_elab::diagnostics::'
go(C+'driver/src/build.rs',['a','b'])
go(C+'driver/src/pipeline.rs',['a'])
go(C+'testkit/src/litmus.rs',[lambda a,b:a.split('\n',1)[0]+'\n'+b])
go('std/mem.prvb',['b'])
go(C+'syntax/src/configuration.rs',[lambda a,b:a.replace('`decidable`, `repr`','`decidable`, `check`, `repr`')])
go(C+'syntax/src/items.rs',[lambda a,b:a.replace('for `#[decidable(p)]`','for `#[check(c)]`, for `#[decidable(p)]`'),lambda a,b:b+a,'a'])
go('compiler/crates/syntax/GRAMMAR.md',[
 lambda a,b:'            | `#` `[` `repr` `(` layout `)` `]`\n            | `#` `[` `check` `(` expr `)` `]`   -- a proof field\n'+a.split('derive-entry')[0]+''.join(l+'\n' for l in b.splitlines() if l.startswith(('layout','tag-type')))+'derive-entry'+a.split('derive-entry',1)[1],
 lambda a,b:b+a.split('\n',1)[1]])
go('design/decisions/README.md',[None])
