import Reference.Validity.ScopeTupleExclusive

/-! Sufficient conditions for lifting return guarantees to a whole library.
The relation includes helpers and calls through generic evidence after
instantiation. Rank orders the evidence, not the two operands of same.
No rule here selects a body restriction for the open design question. -/
namespace Reference.Validity.ScopeTupleAgreement
open ScopeTupleCoexists

variable {V : Type}

-- spec: perm.fungible perm.fungible.held
def Total (w : World V) (returns : Nat → Nat → Prop) :=
  ∀ i j, w.live i → w.live j → returns i j

-- spec: perm.fungible perm.fungible.held
theorem dependencies {I : Type} {S : I → Type} (world : ∀ i, World (S i)) (returns : I → Nat → Nat → Prop)
    (calls : I → I → Prop) (rank : I → Nat)
    (lower : ∀ i j, calls i j → rank j < rank i)
    (localProof : ∀ i, (∀ j, calls i j → Total (world j) (returns j) ∧ Agrees (world j)) →
      Total (world i) (returns i) ∧ Guarantees (world i) (returns i)) :
    ∀ i, Total (world i) (returns i) ∧ Agrees (world i) := by
  suffices ∀ n i, rank i < n → Total (world i) (returns i) ∧ Agrees (world i) from
    fun i => this _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i h
    have checked := localProof i (fun j edge =>
      ih j (Nat.lt_of_lt_of_le (lower i j edge) (Nat.le_of_lt_succ h)))
    exact ⟨checked.1,(all_pairs _ _ checked.1).mp checked.2⟩

-- spec: perm.fungible perm.fungible.held
theorem cycle {I : Type} {a b : I} (calls : I → I → Prop) (rank : I → Nat)
    (lower : ∀ i j, calls i j → rank j < rank i)
    (forward : calls a b) (back : calls b a) : False :=
  (Nat.lt_asymm (lower _ _ forward)) (lower _ _ back)

-- spec: perm.fungible perm.fungible.held
theorem circular :
    let w : World Nat := ⟨fun _ => True,id⟩
    let done := fun (_ _ : Nat) => False
    (Total w done ∧ Agrees w → Total w done ∧ Guarantees w done) ∧ ¬ Agrees w :=
  ⟨fun h => ⟨h.1,no_return.1⟩,no_return.2⟩

-- spec: perm.fungible perm.fungible.held
theorem loop (w : World V) (h : w.live i) :
    ¬ Total w (fun _ _ => False) := fun ok => ok i i h h

open Proverb Proverb.Charter

-- spec: perm.fungible perm.fungible.held perm.rules.validate-two.borrowed
theorem arena {R B : Type} [Charter R] (ledger : Ledger R) (inv : Inv ledger) (key : Nat)
    (state : Nat → V) (stake : Nat → R) (pages : World B)
    (holds : ∀ i, pages.live i → stake i ∈ ledger key)
    (fixed : ∀ i j, pages.live i → pages.live j → stake i = stake j → state i = state j)
    (exclusive : ∀ i j, pages.live i → pages.live j → ¬ valid (join (stake i) (stake j)))
    (base : Agrees pages) :
    Agrees ⟨pages.live,fun i => (state i,pages.snap i)⟩ := by
  intro i j a b
  have equal := ScopeTupleShares.apart inv (holds i a) (holds j b) (exclusive i j a b)
  exact Prod.ext (fixed i j a b equal) (base i j a b)

-- spec: perm.fungible perm.fungible.held
theorem wrapper (w : World V) (proof : Agrees w) (f : V → W) :
    Agrees ⟨w.live,fun i => f (w.snap i)⟩ :=
  fun i j a b => congrArg f (proof i j a b)

end Reference.Validity.ScopeTupleAgreement
