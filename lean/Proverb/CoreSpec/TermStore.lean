import Proverb.TermStore
import Proverb.CoreSpec.Kernel

/-!
Core terms in the shared store (`Proverb.ProofKernel.Store`): the model of
`chapter13::terms` in `proverb-core`. A Core term is a term of the same
store as kernel terms, so a kernel term inside a Core term is the kernel
term's own. The forms Core adds and the snapshot shapes they name have two
kinds of their own (`Store.ops` gives each operand's sort).

As for kernel terms, the order things are put in is fixed: a term's parts
before the term, left to right as the fields of `KTm` and `Shape` are
written, a list's items before the list. A shape's named part is a node
of its name and shape.
-/
namespace Proverb.CoreSpec.TermStore
open Proverb.ProofKernel.Store
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev SM := Proverb.ProofKernel.Store.M

mutual
/-- As `Store.spine`: what a call calls and its arguments, or the term itself
and none. -/
def spineTm : KTm → SM (UInt32 × Array UInt32)
  | .app f x => do
    let (function, args) ← spineTm f
    pure (function, args.push (← call (← spineTm x)))
  | .var x => do pure (← leaf tagVar (← sym x).toNat, #[])
  | .bound i => do pure (← leaf tagBound i, #[])
  | .sort u => do pure (← leaf tagSort (← numeric u), #[])
  | .const name levels => do pure (← constant name (← levels.mapM numeric), #[])
  | .lam d b => do
    let d ← call (← spineTm d); let b ← call (← spineTm b)
    pure (← mk tagLam #[d, b], #[])
  | .pi d b => do
    let d ← call (← spineTm d); let b ← call (← spineTm b)
    pure (← mk tagPi #[d, b], #[])
  | .letE t v b => do
    let t ← call (← spineTm t); let v ← call (← spineTm v); let b ← call (← spineTm b)
    pure (← mk tagLetE #[t, v, b], #[])
  | .nat n => do pure (← nat (toString n), #[])
  | .field t f => do
    let t ← call (← spineTm t)
    pure (← mk tagField #[t, ← sym f], #[])
  | .setField t f v => do
    let t ← call (← spineTm t); let f ← sym f; let v ← call (← spineTm v)
    pure (← mk tagSetField #[t, f, v], #[])
  | .record s values => do
    let s ← internShape s
    let l ← list (← internTms values)
    pure (← mk tagRecord #[s, l], #[])
  | .isBool t value => do
    let t ← call (← spineTm t)
    pure (← mk tagIsBool #[t, if value then 1 else 0], #[])
  | .variant s v values => do
    let s ← internShape s; let v ← sym v
    let l ← list (← internTms values)
    pure (← mk tagVariant #[s, v, l], #[])
  | .shapeTy s => do pure (← mk tagShapeTy #[← internShape s], #[])
  | .cases s t R u arms => do
    let s ← internShape s; let t ← call (← spineTm t); let R ← call (← spineTm R)
    let u ← leaf tagSort u
    let arms ← internTms arms
    let l ← list (#[u, R] ++ arms)
    pure (← mk tagCases #[s, t, l], #[])
  | .model t R => do
    let t ← call (← spineTm t); let R ← call (← spineTm R)
    pure (← mk tagModel #[t, R], #[])
  | .unrepresented what => do pure (← mk tagUnrepresented #[← sym what], #[])
  | .hole id => do pure (← leaf tagHole id, #[])
  | .now id x => do
    let x ← sym x
    pure (← mk tagNow #[← word id, x], #[])
def internTms : KTms → SM (Array UInt32)
  | .nil => pure #[]
  | .cons t rest => do
    let t ← call (← spineTm t)
    pure (#[t] ++ (← internTms rest))
def internShape : Shape → SM UInt32
  | .scalar ty => do mk tagShapeScalar #[← call (← spineTm ty)]
  | .proof ty => do mk tagShapeProof #[← call (← spineTm ty)]
  | .record name fields => do
    let n ← sym name
    let l ← list (← internFields fields)
    mk tagShapeRecord #[n, l]
  | .named name args => do
    let n ← sym name
    let l ← list (← internTms args)
    mk tagShapeNamed #[n, l]
def internFields : Fields → SM (Array UInt32)
  | .nil => pure #[]
  | .cons f s rest => do
    let f ← sym f; let s ← internShape s
    let p ← mk tagShapePart #[f, s]
    pure (#[p] ++ (← internFields rest))
end

/-- The id of a Core term, putting in what the store lacks. -/
def internTm (t : KTm) : SM UInt32 := do call (← spineTm t)

mutual
/-- The Core term an id names, as a tree; the fuel bounds the depth. -/
def unfoldTmF (s : Store) : Nat → UInt32 → Option KTm
  | 0, _ => none
  | fuel + 1, id => do
    let sub := unfoldTmF s fuel
    let subs (l : UInt32) : Option KTms := do
      let items ← s.lists[l.toNat]?
      pure (KTms.ofList (← items.toList.mapM sub))
    let shape := unfoldShapeF s fuel
    let name (x : UInt32) : Option String := s.names[x.toNat]?
    let kind := kindOf id
    let n := payload id
    if kind == tagVar then pure (.var (← name n))
    else if kind == tagBound then pure (.bound n.toNat)
    else if kind == tagSort then pure (.sort n.toNat)
    else if kind == tagHole then pure (.hole n.toNat)
    else if kind == tagConstant then
      let (name, levels) ← nearConstant s id
      pure (.const name (levels.map ProofKernel.Univ.num))
    else if kind == tagNat then pure (.nat (← (← digitsOf s id).toNat?))
    else
      let node ← s.byId.get? id
      let tag := node.tag
      if kindOf tag == tagApp then
        let f :: args := ← node.operands.toList.mapM sub | none
        pure (args.foldl .app f)
      else match node.operands.toList with
        | [a] =>
          if tag == tagShapeTy then pure (.shapeTy (← shape a))
          else if tag == tagUnrepresented then pure (.unrepresented (← name a))
          else none
        | [a, b] =>
          if tag == tagLam then pure (.lam (← sub a) (← sub b))
          else if tag == tagPi then pure (.pi (← sub a) (← sub b))
          else if tag == tagModel then pure (.model (← sub a) (← sub b))
          else if tag == tagField then pure (.field (← sub a) (← name b))
          else if tag == tagRecord then pure (.record (← shape a) (← subs b))
          else if tag == tagIsBool then pure (.isBool (← sub a) (b == 1))
          else if tag == tagNow then pure (.now a.toNat (← name b))
          else if tag == tagFarConstant then
            let (name, levels) ← constantOf s a b
            pure (.const name (levels.map ProofKernel.Univ.num))
          else none
        | [a, b, c] =>
          if tag == tagLetE then pure (.letE (← sub a) (← sub b) (← sub c))
          else if tag == tagSetField then pure (.setField (← sub a) (← name b) (← sub c))
          else if tag == tagVariant then pure (.variant (← shape a) (← name b) (← subs c))
          else if tag == tagCases then
            match (← subs c) with
            | .cons (.sort (.num u)) (.cons R arms) => pure (.cases (← shape a) (← sub b) R u arms)
            | _ => none
          else none
        | _ => none
/-- The shape an id names. -/
def unfoldShapeF (s : Store) : Nat → UInt32 → Option Shape
  | 0, _ => none
  | fuel + 1, id => do
    let node ← s.byId.get? id
    match node.operands.toList with
    | [a] =>
      if node.tag == tagShapeScalar then pure (.scalar (← unfoldTmF s fuel a))
      else if node.tag == tagShapeProof then pure (.proof (← unfoldTmF s fuel a))
      else none
    | [a, b] => do
      let name ← s.names[a.toNat]?
      let items ← s.lists[b.toNat]?
      if node.tag == tagShapeRecord then
        let fields ← items.toList.mapM fun part => do
          let #[f, shape] := (← s.byId.get? part).operands | none
          pure ((← s.names[f.toNat]?), (← unfoldShapeF s fuel shape))
        pure (.record name (Fields.ofList fields))
      else if node.tag == tagShapeNamed then
        pure (.named name (KTms.ofList (← items.toList.mapM (unfoldTmF s fuel))))
      else none
    | _ => none
end

def unfoldTm (s : Store) (id : UInt32) : Option KTm :=
  if s.has .term id then unfoldTmF s s.depth id else none

end Proverb.CoreSpec.TermStore
