import Reference.Validity.ScopeTupleShares

/-! A single outstanding unit of an exclusive asset makes the equality
alternative indispensable. A ledger with two occurrences of the same
stake really can validate that stake twice when the Charter allows it. -/
namespace Reference.Validity.ScopeTupleExclusive
open Proverb Proverb.Charter ScopeTupleShares

-- spec: perm.rules.validate-two.borrowed
abbrev quota (limit : Nat) : Charter Nat where
  join := Nat.add
  valid n := n ≤ limit
  empty := 0
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  unit := Nat.add_zero
  valid_part a b h := Nat.le_trans (Nat.le_add_right a b) h
  valid_empty := Nat.zero_le _

-- spec: perm.rules.validate-two.borrowed
def once : Ledger Nat := fun _ => [1]

-- spec: perm.rules.validate-two.borrowed
theorem one :
    letI := quota 1
    Inv once ∧ Present once ⟨0,1⟩ ∧
      (stage Nat).check (⟨0,1⟩,⟨0,1⟩) = .ok (.alternative 1 1) ∧
      Denotes (Result.alternative (1 : Nat) 1) ∧ ¬ valid (join (1 : Nat) 1) := by
  letI := quota 1
  exact ⟨fun _ => Nat.le_refl 1,.head _,(Stage.accepts ..).mpr .sameAsset,
    Or.inl rfl,Nat.not_succ_le_self 1⟩

-- spec: perm.rules.validate-two.borrowed
theorem cannot_join :
    letI := quota 1
    ¬ (∀ (l : Ledger Nat) (k a b : Nat), Inv l → a ∈ l k → b ∈ l k → valid (join a b)) := by
  intro general
  exact one.2.2.2.2 (general once 0 1 1 one.1 one.2.1 one.2.1)

-- spec: perm.rules.validate-two.borrowed perm.rules.validate-two
theorem twice :
    letI := quota 2
    let ledger : Ledger Nat := fun _ => [1,1]
    Inv ledger ∧ valid (join (1 : Nat) 1) := by
  letI := quota 2
  have inv : Inv (fun _ => [1,1] : Ledger Nat) := fun _ => Nat.le_refl 2
  exact ⟨inv,by_value (asset := 0) inv (List.Perm.refl _)⟩

-- spec: perm.rules.validate-two.borrowed perm.fungible.held
theorem necessary :
    letI := quota 1
    ∃ x y : Nat, x ≠ y ∧ (valid (join (1 : Nat) 1) → x = y) :=
  ⟨0,1,Nat.zero_ne_one,fun joinable => False.elim (one.2.2.2.2 joinable)⟩

-- spec: perm.rules.validate-two.borrowed perm.fungible.held
theorem necessary_join :
    letI := quota 1
    let l : Ledger Nat := fun _ => [0,1]
    Inv l ∧ (0 : Nat) ∈ l 0 ∧ (1 : Nat) ∈ l 0 ∧ (0 : Nat) ≠ 1 ∧ valid (join (0 : Nat) 1) :=
  ⟨fun _ => Nat.le_refl 1,.head _,.tail _ (.head _),Nat.zero_ne_one,Nat.le_refl 1⟩

end Reference.Validity.ScopeTupleExclusive
