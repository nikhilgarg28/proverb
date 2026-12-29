import Reference.Validity.ReplaceAgreement
import Reference.Validity.ReplaceHome
import Reference.Validity.PartExchange

/-! Cases at the boundary after typing and evaluation. In particular,
a self-move and an uninitialized target cannot supply an old value.
The transfer and array calculations use arbitrary payload types. -/
namespace Reference.Validity.ReplaceCases
open Proverb.CoreSpec ReplaceGate

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT)
  (D : Decls Tm LT) (O : Oracle Tm LT)

-- spec: core.check.replace core.check.call.part
def slot (x : Content Tm LT) : State Tm LT :=
  {locals := [("dest",⟨.param "T",.owned,x⟩)]}

-- spec: core.check.replace core.check.call.part
def target (x : Content Tm LT) : ReplaceGate.Target Tm LT :=
  ⟨⟨.loc "dest",[]⟩,.param "T",x⟩

-- spec: core.check.replace core.check.call.part core.check.hold
theorem whole (x v : Tm) :
    let a : Source Tm LT := ⟨.param "T",v,slot (.whole x)⟩
    let b : ReplaceGate.Target Tm LT := target (.whole x)
    requireOld (ReplaceCore.access K) (fun _ _ _ => true) a b = .ok x ∧
    requireOld (ReplaceCore.access K) (fun _ _ _ => false) a b = .error () ∧
    ReplaceCore.applyWrite K D O a b = .ok (slot (.whole v)) :=
  ⟨rfl,rfl,rfl⟩

-- spec: core.check.replace core.check.move
theorem vacancy (v : Tm) :
    let a : Source Tm LT := ⟨.param "T",v,slot .moved⟩
    requireOld (ReplaceCore.access K) (fun _ _ _ => true) a (target .moved) = .error () := rfl

-- spec: core.check.replace core.check.hold
theorem shared (x v : Tm) :
    let s : State Tm LT :=
      {locals := [("dest",⟨.param "T",.lent false,.whole x⟩)]}
    requireOld (ReplaceCore.access K) (fun _ _ _ => true) ⟨.param "T",v,s⟩ (target (.whole x)) =
      .error () := rfl

-- spec: core.check.replace core.check.case
theorem indices (i j : Tm) (xs ys : List (RProj Tm)) (S : State Tm LT) :
    let a : RPlace Tm := ⟨.loc "a",.elem i :: xs⟩
    let b : RPlace Tm := ⟨.loc "a",.elem j :: ys⟩
    ¬ Retention.Retained S a b :=
  fun h => h.2 ⟨rfl,.indices .element .element⟩

-- spec: core.check.replace core.check.case
theorem array_facts {a : Source Tm LT} {b : ReplaceGate.Target Tm LT}
    {out : State Tm LT} (ctx : Write.Context D O) (i j : Tm)
    (xs ys : List (RProj Tm)) (addr : b.address = ⟨.loc "a",.elem i :: xs⟩)
    (write : ReplaceCore.applyWrite K D O a b = .ok out) (tag : String) (term : Tm) :
    let q : RPlace Tm := ⟨.loc "a",.elem j :: ys⟩
    (q,tag) ∉ out.known ∧ (q,tag,term) ∉ out.payloads := by
  intro q
  obtain ⟨hk,hp⟩ := ReplaceCore.variants K D O ctx write q tag term
  rw [addr] at hk hp
  exact ⟨fun h => indices i j xs ys a.after (hk.mp h).2,
    fun h => indices i j xs ys a.after (hp.mp h).2⟩

-- spec: core.check.replace core.check.call.part
theorem dependent (x : String) (T : CTy Tm LT) (f : String)
    (dep : D.dependedOn T f) (old v : Tm) (path : List (RProj Tm))
    (s : State Tm LT) (mode : Proverb.CoreSpec.Access)
    (lookup : s.lookup x = some ⟨T,mode,.whole old⟩) :
    ¬ ∃ t, WritesHere K D s ⟨.loc x,.field f :: path⟩ (.whole v) t := by
  rintro ⟨t,y,l,c,root,found,write,_⟩
  cases root
  rw [lookup] at found
  cases found
  cases write with
  | part th =>
    cases th with
    | field _ _ no _ => exact no dep

-- spec: core.check.replace values.element.move
theorem generic (x y v : A) :
    let s : BundleArray.Snapshot A 2 := ⟨[x,y],rfl⟩
    PartInstall.exchange (PartExchange.element ⟨1,by decide⟩) s v =
      .ok (⟨[x,v],rfl⟩,y) := rfl

-- spec: core.check.replace values.element.move
theorem second :
    let s : BundleArray.Snapshot Nat 2 := ⟨[1,2],rfl⟩
    let t : BundleArray.Snapshot Nat 2 := ⟨[1,7],rfl⟩
    PartInstall.exchange (PartExchange.element ⟨1,by decide⟩) s 7 = .ok (t,2) ∧
    t.val[1]? = some 7 := ⟨generic ..,rfl⟩

-- spec: core.check.replace core.check.case
def option (p : Option Nat) (v : Nat) : Option Nat :=
  match p with
  | none => none
  | some x =>
    let field : PartInstall.Location Nat Nat := ⟨some,fun _ y => y,fun _ _ => rfl⟩
    (PartInstall.exchange field x v).toOption.map Prod.fst

-- spec: core.check.replace core.check.case
theorem payload (x v : Nat) :
    option (some x) v = some v ∧ option none v = none ∧
    (option (some 1) 5).getD 0 = 5 := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ReplaceCases
