import Proverb.TermStore
import Proverb.CoreSpec.Kernel

/-!
Core terms in the shared store (`Proverb.ProofKernel.Store`): the model of
`chapter13::terms` in `proverb-core`. A Core term is a node of the same
store as kernel terms, so a kernel term inside a Core term is the kernel
term's own node. The forms Core adds have tags from 32 and the snapshot
shapes they name tags from 48 (`Store.ops` gives each operand's kind).

As for kernel terms, the order things are put in is fixed: a term's parts
before the term, left to right as the fields of `KTm` and `Shape` are
written, a list's items before the list. A shape's named part is a node
of its name and shape; a numeral is stored as its decimal digits.
-/
namespace Proverb.CoreSpec.TermStore
open Proverb.ProofKernel.Store
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev SM := Proverb.ProofKernel.Store.M

mutual
def internTm : KTm → SM UInt32
  | .var x => do mk { tag := tagVar, a := ← sym x }
  | .bound i => do mk { tag := tagBound, a := ← small i }
  | .sort u => do mk { tag := tagSort, a := ← small u }
  | .const name levels => do
    let n ← sym name
    let l ← list (← levels.toArray.mapM small)
    mk { tag := tagConstant, a := n, b := l }
  | .app f x => do
    let f ← internTm f; let x ← internTm x
    mk { tag := tagApp, a := f, b := x }
  | .lam d b => do
    let d ← internTm d; let b ← internTm b
    mk { tag := tagLam, a := d, b := b }
  | .pi d b => do
    let d ← internTm d; let b ← internTm b
    mk { tag := tagPi, a := d, b := b }
  | .letE t v b => do
    let t ← internTm t; let v ← internTm v; let b ← internTm b
    mk { tag := tagLetE, a := t, b := v, c := b }
  | .nat n => do mk { tag := tagNat, a := ← sym (toString n) }
  | .field t f => do
    let t ← internTm t
    mk { tag := tagField, a := t, b := ← sym f }
  | .setField t f v => do
    let t ← internTm t; let f ← sym f; let v ← internTm v
    mk { tag := tagSetField, a := t, b := f, c := v }
  | .record s values => do
    let s ← internShape s
    let l ← list (← internTms values)
    mk { tag := tagRecord, a := s, b := l }
  | .isBool t value => do
    let t ← internTm t
    mk { tag := tagIsBool, a := t, b := if value then 1 else 0 }
  | .variant s v values => do
    let s ← internShape s; let v ← sym v
    let l ← list (← internTms values)
    mk { tag := tagVariant, a := s, b := v, c := l }
  | .shapeTy s => do mk { tag := tagShapeTy, a := ← internShape s }
  | .cases s t R u arms => do
    let s ← internShape s; let t ← internTm t; let R ← internTm R
    let U ← mk { tag := tagSort, a := ← small u }
    let arms ← internTms arms
    let l ← list (#[U, R] ++ arms)
    mk { tag := tagCases, a := s, b := t, c := l }
  | .model t R => do
    let t ← internTm t; let R ← internTm R
    mk { tag := tagModel, a := t, b := R }
  | .unrepresented what => do mk { tag := tagUnrepresented, a := ← sym what }
  | .hole id => do mk { tag := tagHole, a := ← small id }
  | .now id x => do
    let id ← small id
    mk { tag := tagNow, a := id, b := ← sym x }
def internTms : KTms → SM (Array UInt32)
  | .nil => pure #[]
  | .cons t rest => do
    let t ← internTm t
    pure (#[t] ++ (← internTms rest))
def internShape : Shape → SM UInt32
  | .scalar ty => do mk { tag := tagShapeScalar, a := ← internTm ty }
  | .proof ty => do mk { tag := tagShapeProof, a := ← internTm ty }
  | .record name fields => do
    let n ← sym name
    let l ← list (← internFields fields)
    mk { tag := tagShapeRecord, a := n, b := l }
  | .named name args => do
    let n ← sym name
    let l ← list (← internTms args)
    mk { tag := tagShapeNamed, a := n, b := l }
def internFields : Fields → SM (Array UInt32)
  | .nil => pure #[]
  | .cons f s rest => do
    let f ← sym f; let s ← internShape s
    let p ← mk { tag := tagShapePart, a := f, b := s }
    pure (#[p] ++ (← internFields rest))
end

mutual
/-- The Core term an id names, as a tree; the fuel bounds the depth (every
child is a smaller id, so the id plus one is enough). -/
def unfoldTmF (s : Store) : Nat → Nat → Option KTm
  | 0, _ => none
  | fuel + 1, i => do
    let n ← s.nodes[i]?
    let sub (j : UInt32) : Option KTm :=
      if j.toNat < i then unfoldTmF s fuel j.toNat else none
    let subs (l : UInt32) : Option KTms := do
      let items ← s.lists[l.toNat]?
      pure (KTms.ofList (← items.toList.mapM sub))
    let shape (j : UInt32) : Option Shape :=
      if j.toNat < i then unfoldShapeF s fuel j.toNat else none
    let name (j : UInt32) : Option String := s.names[j.toNat]?
    if n.tag == tagVar then pure (.var (← name n.a))
    else if n.tag == tagBound then pure (.bound n.a.toNat)
    else if n.tag == tagSort then pure (.sort n.a.toNat)
    else if n.tag == tagConstant then do
      let levels ← s.lists[n.b.toNat]?
      pure (.const (← name n.a) (levels.toList.map UInt32.toNat))
    else if n.tag == tagApp then pure (.app (← sub n.a) (← sub n.b))
    else if n.tag == tagLam then pure (.lam (← sub n.a) (← sub n.b))
    else if n.tag == tagPi then pure (.pi (← sub n.a) (← sub n.b))
    else if n.tag == tagLetE then pure (.letE (← sub n.a) (← sub n.b) (← sub n.c))
    else if n.tag == tagNat then pure (.nat (← (← name n.a).toNat?))
    else if n.tag == tagField then pure (.field (← sub n.a) (← name n.b))
    else if n.tag == tagSetField then pure (.setField (← sub n.a) (← name n.b) (← sub n.c))
    else if n.tag == tagRecord then pure (.record (← shape n.a) (← subs n.b))
    else if n.tag == tagIsBool then pure (.isBool (← sub n.a) (n.b == 1))
    else if n.tag == tagVariant then pure (.variant (← shape n.a) (← name n.b) (← subs n.c))
    else if n.tag == tagShapeTy then pure (.shapeTy (← shape n.a))
    else if n.tag == tagCases then do
      match (← subs n.c) with
      | .cons (.sort u) (.cons R arms) => pure (.cases (← shape n.a) (← sub n.b) R u arms)
      | _ => none
    else if n.tag == tagModel then pure (.model (← sub n.a) (← sub n.b))
    else if n.tag == tagUnrepresented then pure (.unrepresented (← name n.a))
    else if n.tag == tagHole then pure (.hole n.a.toNat)
    else if n.tag == tagNow then pure (.now n.a.toNat (← name n.b))
    else none
/-- The shape an id names. -/
def unfoldShapeF (s : Store) : Nat → Nat → Option Shape
  | 0, _ => none
  | fuel + 1, i => do
    let n ← s.nodes[i]?
    let parts (l : UInt32) : Option Fields := do
      let items ← s.lists[l.toNat]?
      let ps ← items.toList.mapM fun j => do
        if j.toNat ≥ i then none
        let p ← s.nodes[j.toNat]?
        if p.tag != tagShapePart || p.b.toNat ≥ j.toNat then none
        pure ((← s.names[p.a.toNat]?), (← unfoldShapeF s fuel p.b.toNat))
      pure (Fields.ofList ps)
    if n.tag == tagShapeScalar then
      if n.a.toNat < i then pure (.scalar (← unfoldTmF s fuel n.a.toNat)) else none
    else if n.tag == tagShapeProof then
      if n.a.toNat < i then pure (.proof (← unfoldTmF s fuel n.a.toNat)) else none
    else if n.tag == tagShapeRecord then pure (.record (← s.names[n.a.toNat]?) (← parts n.b))
    else if n.tag == tagShapeNamed then do
      let items ← s.lists[n.b.toNat]?
      let args ← items.toList.mapM fun j => if j.toNat < i then unfoldTmF s fuel j.toNat else none
      pure (.named (← s.names[n.a.toNat]?) (KTms.ofList args))
    else none
end

def unfoldTm (s : Store) (i : Nat) : Option KTm := unfoldTmF s (i + 1) i

end Proverb.CoreSpec.TermStore
