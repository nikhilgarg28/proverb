import Proverb.Partial

/- A model experiment. No source program can supply a conversion by
   constructing a Lean value. The defining scope must authorize the pair. -/
namespace HeldView
open Proverb.Partial

structure Lending (α : Type) where
  value : α

/-- Hypothesis for a transparent wrapper whose only field is at offset zero.
    Actual target layouts must be checked separately. -/
def wrapper (a : Layout α) : Layout (Lending α) :=
  ⟨a.size, a.align, fun x => a.observe x.value⟩

/-- A total view. There is no initialization or disposal authority in it. -/
def asLending (a : Layout α) : Conversion a (wrapper a) where
  full _ := True
  empty _ := False
  finish x _ := ⟨x⟩
  opened y := y.value
  opened_full _ := trivial
  fin_opened _ := rfl
  opened_fin _ _ := rfl
  size_eq := rfl
  align_eq := rfl
  image_eq _ _ := rfl
  empty_clean _ h := False.elim h

/-- Reuse precisely the release theorem of partial values. A shared
    loan is stable. An exclusive loan returns the actual final field. -/
theorem release_wrapper (a : Layout α) (x : Place α) (y : Place (Lending α))
    (h : ((asLending a).lend x trivial).Step y) :
    x.Step ⟨x.site, x.mode, y.value.value⟩ := by
  have ok := ((asLending a).release x trivial y h).1
  exact ⟨rfl, rfl, ok.2.2⟩

/-- A full slot can lend its payload to a second, nested wrapper loan.
    No extra FinishesTo pair or transitivity rule is used. -/
theorem release_nested (a : Layout α) (x : Place (Option α))
    (full : x.value.isSome) (y : Place (Lending α))
    (step : ((asLending a).lend ((Conversion.slot a).lend x full) trivial).Step y) :
    x.Step ⟨x.site, x.mode, some y.value.value⟩ := by
  exact ((Conversion.slot a).release x full _ (release_wrapper a _ y step)).1

/-- A stronger private invariant can rule out the destination even when
    the two layouts have the same size and alignment. -/
def unsigned : Layout Nat := ⟨1, 1, fun n => ⟨[some n], [], []⟩⟩
def nonzero : Layout { n : Nat // 0 < n } :=
  ⟨unsigned.size, unsigned.align, fun x => unsigned.observe x.val⟩

theorem cannot_wrap_zero (p : Conversion unsigned nonzero) : ¬ p.full 0 := by
  intro h
  have eq := p.image_eq 0 h
  have bad := (p.finish 0 h).property
  simp [nonzero, unsigned] at eq
  omega

/-- In the reverse direction, a mutable borrower of a Nat may write zero.
    Even a valid initial positive value does not make this safe. -/
theorem cannot_restore_zero (p : Conversion nonzero unsigned) : False := by
  have eq := p.opened_image 0
  have bad := (p.opened 0).property
  simp [nonzero, unsigned] at eq
  omega

end HeldView
