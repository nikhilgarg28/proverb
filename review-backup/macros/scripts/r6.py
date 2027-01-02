import sys,re; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
def sub(p,o,n,c=1):
    s=open(p).read(); assert s.count(o)==c,(p,o[:60],s.count(o)); open(p,'w').write(s.replace(o,n))
P='compiler/crates/resolve/src/package.rs'
go(P,['''fn collect(root: Node<'_>, text: &str, out: &mut Vec<(u32, ItemKind, bool)>) -> bool {
    let mut pending = false;
    for item in root.children() {
        if let Some(kind) = ItemKind::of(item.kind()) {
            if kind == ItemKind::Macro {
                pending |= crate::module_macros::candidate(item, text);
            }
            out.push((item.index(), kind, false));
        } else if item.kind() == Kind::MacroInvocation {
            pending = true;
        }
        if item.kind() == Kind::ForeignBlock {
            if let Some(list) = item.child(Kind::ItemList) {
                collect(list, text, out);
            }
        } else {
            let locals = local_items(item, text);
            out.extend(locals.into_iter().map(|(node, kind)| (node, kind, true)));
'''])
T='lean/Proverb/CoreSpec/TreeRun.lean'
go(T,['''/-- Count the root even for an empty array, struct or variant. A cursor over
inputs counts its whole range, and a made value itself and its parts. -/
partial def nodes : Val → Nat
  | .struct vs | .enum _ vs | .array vs | .made _ vs => vs.foldl (fun n v => n + nodes v) 1
  | .pack _ n _ => n
  | _ => 1

''','''def runObserved (observe : String → Bool) (P : IProgram) (entry : String) (args : List Val) (budget : Budget := {})
    (host : Nat → String → List Val → Option (Except String Val) := fun _ _ _ => none)
    (prepared : Bool := false) : (Outcome × Used) × Array Val :=
  let direct := reachable P false {} [.call entry]
  let reach := if !prepared && direct.indirect then reachable P true {} [.call entry] else direct
''','''  match go.run { left := budget, host, observe, allowed := if prepared then some direct.functions else none } with
  | .ok (v, h) => ((.returned v, {
''','b'])
sub(T,'''    (host : Nat → String → List Val → Option (Except String Val) := fun _ _ _ => none) : Outcome × Used :=
  (runObserved (fun _ => false) P entry args budget host).1''','''    (host : Nat → String → List Val → Option (Except String Val) := fun _ _ _ => none)
    (prepared : Bool := false) : Outcome × Used :=
  (runObserved (fun _ => false) P entry args budget host prepared).1''')
sub(T,'.struct _ | .array _ | .enum .. => spend (nodes v)','.struct _ | .array _ | .enum .. | .made .. | .pack .. | .binder .. => spend (nodes v)')
G='lean/Reference/Parse/Grammar.lean'
go(G,['''`#[decreases(e)]`, for `#[check(c)]`, for `#[decidable(p)]`, for the alignment of
`#[repr(align(e))]`, and for the value of a named field attribute. -/
partial def attr (field : Bool) : P Unit := do
''','ba','a'])
sub(G,'''  else if ← at_ "LParen" then list "RParen" "TupleType" atTypeElement typeElement
  discard <| close m entry''','''  else if ← at_ "LParen" then list "RParen" "TupleType" atTypeElement typeElement
  if entry == "Variant" then
    if ← eat "Eq" then
      discard <| eat "Minus"
      expect "Int"
  discard <| close m entry''')
go('lean/Reference/Types.lean',[lambda a,b:a.replace('"cmp.eq"]','"cmp.eq", "bytes.into", "bytes.try", "bytes.from"]'),lambda a,b:a.rstrip('\n')+'\n\n'+b])
C='lean/Reference/Check.lean'
def one(a,b):
    a=a.replace('(valueExits f n).filter (entriesAfterValue f)','((valueExits f n).map (returnedValue f)).filter (entriesAfterValue f)')
    return b.rstrip('\n')+'\n\n'+a
def four(a,b): return a[:a.index('  if (← get).logic ||')]+b
go(C,[one,'a b','a',four,'ab','a','a b','b',
 lambda a,b:b.replace('l.ty.text))','(index l.ty).text))')])
