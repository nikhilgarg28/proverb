import Reference.Validity.StakeHistory
import Reference.Validity.LawUses

/-! After checking the other charter members, admission still needs a
proof that the empty stake is valid. Construct the exact ledger
dictionary from the proof. Every successful admission supplies a safe
initial state for all the subsequent share actions. -/
namespace Reference.Validity.StakeDeclaration
open Proverb StakeEmpty

variable {R : Type} (a : Algebra R)

-- spec: perm.charter.empty perm.invariant
abbrev Input := Option (PLift (a.valid a.empty))

-- spec: perm.charter.empty perm.invariant
inductive Admitted : Input a → Charter R → Prop where
  | supply (proof : a.valid a.empty) : Admitted (some ⟨proof⟩) (complete a proof)

-- spec: perm.charter.empty perm.invariant
def install : Input a → Except Unit (Charter R)
  | none => .error ()
  | some h => .ok (complete a h.down)

-- spec: perm.charter.empty perm.invariant
theorem installed (i : Input a) (out : Charter R) :
    install a i = .ok out ↔ Admitted a i out := by
  constructor
  · rcases i with _|⟨h⟩ <;> intro e <;> cases e
    exact .supply _
  · intro h; cases h; rfl

-- spec: perm.charter.empty perm.invariant
def stage := Stage.ofDecision (install a) (Admitted a) (installed a)

-- spec: perm.charter.empty perm.invariant
theorem missing : (stage a).check none = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩; cases h

-- spec: perm.charter perm.charter.empty perm.invariant
theorem dictionary (c : Charter R) :
    (∃ i, (stage a).check i = .ok c) ↔ forget c = a := by
  constructor
  · rintro ⟨i,h⟩
    have admitted : Admitted a i c := (Stage.accepts ..).mp h
    cases admitted; rfl
  · rintro rfl
    exact ⟨some ⟨c.valid_empty⟩,(Stage.accepts ..).mpr (.supply _)⟩

-- spec: perm.charter perm.charter.empty
theorem possible : (∃ i c, (stage a).check i = .ok c) ↔ ∃ v, a.valid v := by
  rw [← inhabited,← extends_iff]
  constructor
  · rintro ⟨i,c,h⟩; exact ⟨c,(dictionary ..).mp ⟨i,h⟩⟩
  · rintro ⟨c,h⟩
    obtain ⟨i,ok⟩ := (dictionary ..).mpr h
    exact ⟨i,c,ok⟩

-- spec: perm.charter perm.charter.empty gen.trait.laws
theorem laws :
    (∃ i c, (stage a).check i = .ok c) ↔ LawUses.Charter a.join a.empty a.valid := by
  rw [possible,← inhabited]
  exact ⟨fun e => ⟨a.comm,a.assoc,a.unit,a.part,e⟩,fun h => h.2.2.2.2⟩

-- spec: perm.charter perm.charter.empty perm.invariant
theorem history (h : (stage a).check i = .ok c) :
    letI : Charter R := c
    StakeStore.Safe (StakeStore.initial : StakeStore.State R) ∧
    ∀ cs rs, (StakeTrace.stage (StakeStore.initial : StakeStore.State R)).check cs = .ok rs →
      ∀ r ∈ rs, StakeStore.Safe r.store := by
  have admitted : Admitted a i c := (Stage.accepts ..).mp h
  cases admitted with
  | supply proof =>
    letI := complete a proof
    exact ⟨StakeStore.start,fun _ _ run => (StakeTrace.initial_run run).1⟩

-- spec: perm.charter.empty perm.invariant
theorem trivial_valid :
    ∃ i c, (stage (nullary True)).check i = .ok c ∧
      @Charter.Inv Unit c (fun _ => []) := by
  obtain ⟨c,eq,h⟩ := trivial_charter
  obtain ⟨i,ok⟩ := (dictionary ..).mpr eq
  exact ⟨i,c,ok,h⟩

-- spec: perm.charter.empty perm.invariant
theorem none_valid (i : Input (nullary False)) :
    (stage (nullary False)).check i = .error () := by
  rw [Stage.errors]
  rintro ⟨c,h⟩
  exact impossible ⟨c,(dictionary ..).mp ⟨i,(Stage.accepts ..).mpr h⟩⟩

end Reference.Validity.StakeDeclaration
