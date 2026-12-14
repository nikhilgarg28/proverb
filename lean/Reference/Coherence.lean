import Reference.Types
import Proverb.GenericHead

/-! Independent G7a frontend head extraction. This does not validate member
contracts, applicability, or the core declaration environment. -/
namespace Reference.Types
open Reference Proverb.GenericHead

partial def headPattern (w : World) : Ty → Option Pattern
  | .param n => some (.variable n)
  | .int n => some (.node n [])
  | .float n => some (.node s!"f{n}" [])
  | .bool => some (.node "bool" [])
  | .char => some (.node "char" [])
  | .str => some (.node "str" [])
  | .never => some (.node "!" [])
  | .tuple ts => do return .node "tuple" (← ts.mapM (headPattern w))
  | .constLen n => some (.node s!"const:{n}" [])
  | .array t (some n) => do return .node "array" [← headPattern w t, ← headPattern w n]
  | .slice t => do return .node "slice" [← headPattern w t]
  | .ptr t => do return .node "Ptr" [← headPattern w t]
  | .fnPtr ps r ext => do return .node s!"fn:{ext}" ((← ps.mapM (headPattern w)) ++ [← headPattern w r])
  | .lent t m => do return .node s!"lent:{m}" [← headPattern w t]
  | .snap t => do return .node "Snap" [← headPattern w t]
  | .adt k args => do
    let adt ← w.adts[k]?
    if args.length != adt.generics.size then none else do
      let mut out := []
      for (g,t) in adt.generics.toList.zip args do
        if g.kind == .logical then continue
        out := out ++ [← headPattern w t]
      return .node k out
  | _ => none

partial def rigidReceiver : Pattern → Pattern
  | .variable n => .node s!"abstract:{n}" []
  | .node k xs => .node k (xs.map rigidReceiver)

def receiverMayMatch (w : World) (head actual : Ty) : Bool :=
  -- A fresh argument can keep a pattern open, but an unrelated
  -- nominal head cannot become a candidate under any substitution.
  match head, actual with
  | .adt h _, .adt a _ => h == a && mayOverlap
  | _, _ => mayOverlap
where
  mayOverlap : Bool :=
    match headPattern w head, headPattern w actual with
    | some h, some a => overlap [h] [rigidReceiver a]
    | _, _ => true

structure ImplHead where
  file : Nat
  node : Nat
  traitId : String
  parts : List Pattern
  deriving Inhabited

/-- Return known structural heads and explicitly unsupported declarations.
Bounds and associated outputs deliberately never enter the patterns. -/
def implementationHeads (w : World) : Array ImplHead × Array (Nat × Nat) := Id.run do
  let mut heads := #[]
  let mut skipped := #[]
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" then continue
      let tys := (f.nodes n).filter (fun c => isType (f.kind c))
      if tys.size != 2 then continue
      let some tok := (segments f tys[0]!).1.back? | continue
      let some (.item key) := tf.names[tok]? |
        skipped := skipped.push (fi,n)
        continue
      let some (declFile, declNode) := w.locate key |
        skipped := skipped.push (fi,n)
        continue
      let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
      let parameters := genericsOf w declFile declNode
      let args := argNodes f (segments f tys[0]!).2
      let found : Option (List Pattern) := do
        if args.size != parameters.size then none else do
          let mut parts := [← headPattern w (readTy w sc tys[1]!)]
          for (g,a) in parameters.toList.zip args.toList do
            if g.kind == .logical then continue
                parts := parts ++ [← headPattern w (readTy w sc a)]
          return parts
      match found with
      | none => skipped := skipped.push (fi,n)
      | some parts => heads := heads.push {file := fi, node := n, traitId := key, parts}
  return (heads, skipped)

def coherenceErrors (w : World) : Array (Nat × Nat) × Array (Nat × Nat) := Id.run do
  let (heads, skipped) := implementationHeads w
  let mut errors := #[]
  for i in [:heads.size] do
    let h := heads[i]!
    if (heads.toList.take i).any (fun g => g.traitId == h.traitId && overlap g.parts h.parts) then
      errors := errors.push (h.file,h.node)
  return (errors,skipped)
end Reference.Types
