import Proverb.CoreSpec.Exported

/-!
# Order lemmas on `Nat` for proof search

Proved with tactics and exported (`Proverb.CoreSpec.Exported`): what the
search uses to weaken and chain facts of the order on `Nat`. Each
statement is over the kernel vocabulary (`Nat.le`, `Nat.succ`, `Nat.add`,
`Nat.sub`), and its name in the prelude is the string beside it.
-/
namespace Proverb.CoreSpec.NatLemmas

/-- `a < b -> a <= b`. -/
theorem lt_le (a b : Nat) (h : Nat.le (Nat.succ a) b) : Nat.le a b := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

/-- `a <= b -> b <= c -> a <= c`. -/
theorem le_trans (a b c : Nat) (h : Nat.le a b) (k : Nat.le b c) : Nat.le a c := by
  induction k with
  | refl => exact h
  | step _ ih => exact Nat.le.step ih

/-- `pred n <= n`. -/
theorem pred_le (n : Nat) : Nat.le (Nat.pred n) n := by
  cases n with
  | zero => exact Nat.le.refl
  | succ m => exact Nat.le.step Nat.le.refl

/-- `a - b <= a`. -/
theorem sub_le (a b : Nat) : Nat.le (Nat.sub a b) a := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact le_trans _ _ _ (pred_le _) ih

/-- `a <= a + b`. -/
theorem le_add (a b : Nat) : Nat.le a (Nat.add a b) := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih

/-- `0 <= n`, by induction (Lean's own is by structural recursion). -/
theorem zero_le' (n : Nat) : Nat.le 0 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih

/-- `a <= b -> a + 1 <= b + 1`. -/
theorem succ_le_succ' (a b : Nat) (h : Nat.le a b) : Nat.le (Nat.succ a) (Nat.succ b) := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

/-- `!(b < a) -> a <= b`: the fact `!a` of `a || b` (`logic.and.fact`)
used as an order. -/
theorem le_of_not_lt (a b : Nat) (h : Nat.le (Nat.succ b) a → False) : Nat.le a b := by
  induction a generalizing b with
  | zero => exact zero_le' b
  | succ k ih =>
    cases b with
    | zero => exact (h (succ_le_succ' _ _ (zero_le' k))).elim
    | succ m => exact succ_le_succ' _ _ (ih m (fun x => h (succ_le_succ' _ _ x)))

#export_definitions exported [
  "Nat.lt_le", lt_le; "Nat.le_trans", le_trans; "Nat.sub_le", sub_le; "Nat.le_add", le_add; "Nat.pred_le", pred_le;
  "Nat.zero_le'", zero_le'; "Nat.succ_le_succ'", succ_le_succ'; "Nat.le_of_not_lt", le_of_not_lt]

/-- The exported lemmas, each after the library constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.NatLemmas
