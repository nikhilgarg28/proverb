import Reference.Validity.OpeningRecord
import Reference.Validity.StrategyCycle

/-! Declaration identities are resolved across the workspace. A module
edge alone never connects two bodies. Proof inputs are taken after
ordinary checking, not from names discovered while running a strategy.
A grant is recorded even if no particular equation is ever requested. -/
namespace Reference.Validity.ProofInputs
open NameGrant OpeningRecord

-- spec: logic.unfold.dependencies mod.check
inductive Item where
  | signature (id : Nat)
  | logical (id : Nat)
  | runtime (id : Nat)
  deriving DecidableEq

-- spec: logic.unfold.dependencies mod.check
inductive Use where
  | call (id : Nat)
  | opened (receipt : Receipt)
  | named (grant : Grant)

-- spec: logic.unfold.dependencies mod.check
def target : Use → Nat
  | .call k => k
  | .opened o => o.id
  | .named g => key g

-- spec: logic.unfold.dependencies mod.check
def version : Use → Option (Nat × Nat)
  | .call _ => none
  | .opened o => some (o.id,o.version)
  | .named g => dependency g

-- spec: logic.unfold.dependencies mod.check
def requires (u : Use) : List Item :=
  .signature (target u) :: (version u).toList.map (fun p => .logical p.1)

-- spec: logic.unfold.dependencies mod.check
inductive Needs : Use → Item → Prop where
  | call : Needs (.call k) (.signature k)
  | law : Needs (.named (.lemma k s)) (.signature k)
  | defSig : Needs (.named (.definition k b)) (.signature k)
  | defBody : Needs (.named (.definition k b)) (.logical k)
  | openSig : Needs (.opened r) (.signature r.id)
  | openBody : Needs (.opened r) (.logical r.id)

-- spec: logic.unfold.dependencies mod.check
theorem needed (u : Use) (i : Item) : i ∈ requires u ↔ Needs u i := by
  constructor
  · cases u with
    | call => simp [requires,version,target]; rintro rfl; exact .call
    | opened =>
      simp [requires,version,target]
      rintro (rfl|rfl)
      · exact .openSig
      · exact .openBody
    | named g =>
      cases g with
      | lemma => simp [requires,version,target,key,dependency]; rintro rfl; exact .law
      | definition =>
        simp [requires,version,target,key,dependency]
        rintro (rfl|rfl)
        · exact .defSig
        · exact .defBody
  · intro h
    cases h <;> simp [requires,version,target,key,dependency]

-- spec: logic.unfold.dependencies mod.check
theorem exact_body (u : Use) (k : Nat) :
    Needs u (.logical k) ↔ ∃ v, version u = some (k,v) := by
  rw [← needed]
  cases u with
  | named g => cases g <;> simp [requires,version,dependency,eq_comm]
  | _ => simp [requires,version,eq_comm]

-- spec: logic.unfold.dependencies logic.strategy.names
theorem named (gs : List Grant) (id v : Nat) :
    (id,v) ∈ (gs.map Use.named).filterMap version ↔ (id,v) ∈ NameEffect.bodies gs := by
  simp [NameEffect.bodies,List.mem_filterMap,version]

-- spec: logic.unfold.dependencies mod.check
abbrev Book := List (Item × List Use)

-- spec: logic.unfold.dependencies mod.check
def Direct (book : Book) (a b : Item) :=
  ∃ us, (a,us) ∈ book ∧ ∃ u ∈ us, Needs u b

-- spec: logic.unfold.dependencies mod.check
inductive Depends (book : Book) : Item → Item → Prop where
  | same : Depends book a a
  | via : Direct book a b → Depends book b c → Depends book a c

-- spec: logic.unfold.dependencies mod.check
theorem trans {book : Book} {a b c : Item}
    (ab : Depends book a b) (bc : Depends book b c) : Depends book a c := by
  induction ab with
  | same => exact bc
  | via d _ ih => exact .via d (ih bc)

-- spec: logic.unfold.dependencies mod.check
theorem runtime (book : Book) (a : Item) (i : Nat) :
    Depends book a (.runtime i) ↔ a = .runtime i := by
  refine ⟨fun h => ?_,fun eq => eq ▸ Depends.same⟩
  generalize e : Item.runtime i = b at h
  induction h with
  | same => rfl
  | via d _ ih =>
    obtain ⟨_,_,_,_,needs⟩ := d
    rw [ih e,← e] at needs
    cases needs

-- spec: logic.unfold.dependencies mod.check
theorem signature_only (book : Book) (a : Item) (k : Nat)
    (other : a ≠ .logical k)
    (only : ∀ b, Direct book a b → ∃ j, b = .signature j ∧ ¬ Depends book b (.logical k)) :
    ¬ Depends book a (.logical k) := by
  intro h
  cases h with
  | same => exact other rfl
  | via d p => obtain ⟨_,_,no⟩ := only _ d; exact no p

end Reference.Validity.ProofInputs
