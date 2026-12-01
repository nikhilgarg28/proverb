/- Erased cell identity (mem.cell.identity, mem.cell.origin).

This is the ghost model, not a machine representation or an allocator.
Create's historical freshness is stronger than an empty token list.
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

namespace Resource
variable {R : Type} [Resource R]

structure World (R : Type) where
  ledger : Ledger R
  issued : List Nat

/-- Complete token rules including Create's historical freshness. `Step`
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

/-- Finishing all tokens never erases the fact that an origin was issued. -/
theorem WorldStep.remembers {w w' : World R} (s : WorldStep w w') {l : Nat}
    (h : l ∈ w.issued) : l ∈ w'.issued := by
  cases s <;> simp_all

inductive WorldSteps : World R → World R → Prop
  | refl (w : World R) : WorldSteps w w
  | tail {a b c : World R} : WorldSteps a b → WorldStep b c → WorldSteps a c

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
end Resource
end Proverb
