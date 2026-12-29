/- Erased cell identity (mem.cell.identity, mem.cell.origin).

This is the ghost model, not a machine representation or an allocator.
Create's historical freshness is stronger than an empty deed list.
The core-checker refinement to this model remains a separate obligation.
-/
import Proverb.Ledger
namespace Proverb

structure CellId where
  origin : Nat
  path : List Nat
  deriving DecidableEq, BEq, Repr

structure Pointer where
  address : Nat
  cell : CellId
  deriving DecidableEq, BEq, Repr

/-- Indexing uses the logical slot even when its byte stride is zero. -/
def Pointer.slot (p : Pointer) (stride i : Nat) : Pointer :=
  { address := p.address + stride * i, cell := { origin := p.cell.origin, path := p.cell.path ++ [i] } }

theorem zero_stride_same_address (p : Pointer) (i j : Nat) :
    (p.slot 0 i).address = (p.slot 0 j).address := by simp [Pointer.slot]

theorem distinct_slots (p : Pointer) {i j : Nat} (h : i ≠ j) :
    (p.slot 0 i).cell ≠ (p.slot 0 j).cell := by
  intro e
  have hp := congrArg CellId.path e
  simp only [Pointer.slot, List.append_cancel_left_eq, List.cons.injEq, and_true] at hp
  exact h hp

/-- A raw-address cast preserves the byte address but supplies no owned cell. -/
def rawAddress (p : Pointer) : Nat := p.address

namespace Charter
variable {R : Type} [Charter R]

structure World (R : Type) where
  ledger : Ledger R
  issued : List Nat

/-- The issuance history accounts for every occupied ledger entry. -/
def World.Accounted (w : World R) : Prop := ∀ l, l ∉ w.issued → w.ledger l = []

omit [Charter R] in
theorem World.empty_accounted : World.Accounted (⟨fun _ => [], []⟩ : World R) :=
  fun _ _ => rfl

omit [Charter R] in
private theorem accounted_set {w : World R} (h : w.Accounted)
    {issued : List Nat} (retained : ∀ k, k ∈ w.issued → k ∈ issued)
    {loc : Nat} (known : loc ∈ issued) (deeds : List R) :
    World.Accounted ⟨w.ledger.set loc deeds, issued⟩ := by
  intro k missing
  have other : k ≠ loc := fun eq => missing (eq ▸ known)
  have notIssued : k ∉ w.issued := fun mem => missing (retained k mem)
  simpa [Ledger.set, other] using h k notIssued

/-- Complete deed rules including Create's historical freshness. `Step`
is their ledger projection, whose validity-preservation proof is reused. -/
inductive WorldStep : World R → World R → Prop
  | create (w : World R) (l : Nat) (v : R) :
      l ∉ w.issued → w.ledger l = [] → valid v →
      WorldStep w { ledger := w.ledger.set l [v], issued := l :: w.issued }
  | split (w : World R) (l : Nat) (a b : R) (rest : List R) :
      (w.ledger l).Perm (join a b :: rest) →
      WorldStep w { w with ledger := w.ledger.set l (a :: b :: rest) }
  | merge (w : World R) (l : Nat) (a b : R) (rest : List R) :
      (w.ledger l).Perm (a :: b :: rest) →
      WorldStep w { w with ledger := w.ledger.set l (join a b :: rest) }
  | update (w : World R) (l : Nat) (a b : R) (rest : List R) :
      (w.ledger l).Perm (a :: rest) → (∀ f, valid (join a f) → valid (join b f)) →
      WorldStep w { w with ledger := w.ledger.set l (b :: rest) }

theorem WorldStep.project {w w' : World R} (s : WorldStep w w') : Step w.ledger w'.ledger := by
  cases s with
  | create l v _ he hv => exact Step.create w.ledger l v he hv
  | split l a b rest h => exact Step.split w.ledger l a b rest h
  | merge l a b rest h => exact Step.merge w.ledger l a b rest h
  | update l a b rest h hf => exact Step.update w.ledger l a b rest h hf

theorem WorldStep.valid {w w' : World R} (h : Inv w.ledger) (s : WorldStep w w') : Inv w'.ledger :=
  step_inv h s.project

theorem WorldStep.accounted {w w' : World R} (step : WorldStep w w') (h : w.Accounted) :
    w'.Accounted := by
  have occupied {loc : Nat} (nonempty : w.ledger loc ≠ []) : loc ∈ w.issued := by
    -- Keep the issuance proof constructive without the general order instances.
    letI : LawfulBEq Nat := {
      eq_of_beq := fun h => of_decide_eq_true h
      rfl := fun {_} => decide_eq_true rfl }
    by_cases mem : loc ∈ w.issued
    · exact mem
    · exact False.elim (nonempty (h loc mem))
  cases step with
  | create loc v _ _ _ =>
      exact accounted_set h (fun _ mem => List.mem_cons_of_mem _ mem) (by simp) [v]
  | split loc a b rest entries =>
      exact accounted_set h (fun _ mem => mem) (occupied (perm_cons_ne_nil entries)) (a :: b :: rest)
  | merge loc a b rest entries =>
      exact accounted_set h (fun _ mem => mem) (occupied (perm_cons_ne_nil entries)) (join a b :: rest)
  | update loc a b rest entries _ =>
      exact accounted_set h (fun _ mem => mem) (occupied (perm_cons_ne_nil entries)) (b :: rest)

/-- Create needs only a proof of validity at an accounted world. A finite
history leaves a fresh asset available even when earlier assets are
empty again. The chosen natural is internal to this ghost construction. -/
theorem World.can_create {w : World R} (h : w.Accounted) {v : R} (hv : valid v) :
    ∃ l w', l ∉ w.issued ∧ w'.ledger l = [v] ∧ WorldStep w w' := by
  have bound (ks : List Nat) {k : Nat} (mem : k ∈ ks) : k ≤ ks.sum := by
    induction ks with
    | nil => cases mem
    | cons a ks ih =>
        rcases List.mem_cons.mp mem with eq | rest
        · simp [eq, List.sum_cons]
        · simp only [List.sum_cons]
          exact Nat.le_trans (ih rest) (Nat.le_add_left ks.sum a)
  let fresh := w.issued.sum + 1
  have missing : fresh ∉ w.issued := fun mem => Nat.not_succ_le_self _ (bound _ mem)
  exact ⟨fresh, ⟨w.ledger.set fresh [v], fresh :: w.issued⟩, missing,
    by simp [Ledger.set], .create w fresh v missing (h fresh missing) hv⟩

/-- Finishing all deeds never erases the fact that an origin was issued. -/
theorem WorldStep.remembers {w w' : World R} (s : WorldStep w w') {l : Nat}
    (h : l ∈ w.issued) : l ∈ w'.issued := by
  cases s <;> simp_all

inductive WorldSteps : World R → World R → Prop
  | refl (w : World R) : WorldSteps w w
  | tail {a b c : World R} : WorldSteps a b → WorldStep b c → WorldSteps a c

theorem WorldSteps.accounted {w w' : World R} (steps : WorldSteps w w') (h : w.Accounted) :
    w'.Accounted := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact step.accounted ih

theorem WorldSteps.remembers {w w' : World R} (s : WorldSteps w w') {l : Nat}
    (h : l ∈ w.issued) : l ∈ w'.issued := by
  induction s with
  | refl => exact h
  | tail _ step ih => exact step.remembers ih

/-- A subsequent Create cannot use an earlier origin, even at an empty ledger entry. -/
theorem no_reuse {w w' : World R} (s : WorldSteps w w') {old fresh : Nat}
    (ho : old ∈ w.issued) (hf : fresh ∉ w'.issued) : old ≠ fresh := by
  intro e
  exact hf (e ▸ s.remembers ho)
end Charter
end Proverb
