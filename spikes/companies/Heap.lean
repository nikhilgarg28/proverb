import Machine

namespace Companies.Heap
open Proverb

/-- One allocated block. The interpreter controls the first two roles.
    A client or another Company may hold one of the last two. -/
inductive Role where
  | emptyBlock | initializedBlock | uninit | pointsTo
  deriving DecidableEq
open Role

def zero : Assets := fun _ => 0

def charter (p : Stakes Role) (a : Assets) :=
  a = zero ∧
  ((p emptyBlock = 1 ∧ p initializedBlock = 0 ∧ p uninit = 1 ∧ p pointsTo = 0) ∨
   (p emptyBlock = 0 ∧ p initializedBlock = 1 ∧ p uninit = 0 ∧ p pointsTo = 1))

def empty := issue emptyBlock + issue uninit
def full := issue initializedBlock + issue pointsTo

theorem init : Exchange charter empty zero full zero := by
  intro f s h
  obtain ⟨rfl,h⟩ := h
  refine ⟨zero,?_,fun _ => Nat.zero_le 1,rfl⟩
  simp [charter,empty,full,issue] at *
  omega

theorem take : Exchange charter full zero empty zero := by
  intro f s h
  obtain ⟨rfl,h⟩ := h
  refine ⟨zero,?_,fun _ => Nat.zero_le 1,rfl⟩
  simp [charter,empty,full,issue] at *
  omega

theorem noGhostInit : ¬ Exchange charter (issue uninit) zero (issue pointsTo) zero := by
  intro ex
  obtain ⟨_,bad,_⟩ := ex (issue emptyBlock) zero (by simp [charter,issue])
  simp [charter,issue] at bad

/-- A balance-only exchange is paired with actual execution. The binder
    over the other heap permissions comes from the reference machine. -/
def linked (st : MState) (ps : Perms) (b : Nat) (p : Stakes Role) :=
  Agree st.heap ps ∧ charter p zero ∧
    ((p = empty ∧ ps b = some .uninit) ∨ (p = full ∧ ps b = some .pointsTo))

theorem actualTake (st : MState) (ps : Perms) (b : Nat) (ok : linked st ps b full) :
    ∃ v next, callTrusted "take" [.ptr b] st = .ok (v,next) ∧
      linked next (ps.set b (some .uninit)) b empty := by
  have ne : full ≠ empty := fun h => by
    have := congrFun h pointsTo
    simp [full,empty,issue] at this
  have hp := (ok.2.2.resolve_left (fun h => ne h.1)).2
  obtain ⟨v,next,step,agree,_⟩ := take_ok st ps ok.1 b hp
  let z : Stakes Role := fun _ => 0
  have null (p : Stakes Role) : p + z = p := by funext j; simp [z]
  have h := applyExchange (f := z) (s := zero) (t := zero) take
    (by rw [null]; exact ok.2.1) rfl
  rw [null] at h
  exact ⟨v,next,step,agree,h,Or.inl ⟨rfl,by simp [Perms.set]⟩⟩

theorem actualInit (st : MState) (ps : Perms) (b : Nat) (ok : linked st ps b empty) (v : Int) :
    ∃ next, callTrusted "init" [.ptr b,.int v] st = .ok (.unit,next) ∧
      linked next (ps.set b (some .pointsTo)) b full := by
  have ne : empty ≠ full := fun h => by
    have := congrFun h pointsTo
    simp [full,empty,issue] at this
  have hp := (ok.2.2.resolve_right (fun h => ne h.1)).2
  obtain ⟨next,step,agree,_⟩ := init_ok st ps ok.1 b (.int v) hp rfl
  let z : Stakes Role := fun _ => 0
  have null (p : Stakes Role) : p + z = p := by funext j; simp [z]
  have h := applyExchange (f := z) (s := zero) (t := zero) init
    (by rw [null]; exact ok.2.1) rfl
  rw [null] at h
  exact ⟨next,step,agree,h,Or.inr ⟨rfl,by simp [Perms.set]⟩⟩

open Lifetime Lifetime.Right

/-- A view and one Live unit justify reading a stored scalar without
    withdrawing the full permission. All the other shares are arbitrary. -/
theorem readFrozen {i : Cell} {r : Cell → Nat} {st : MState} {ps : Perms}
    {Q : Nat} {f : Stakes Right} {s outside : Assets}
    (h : At i (balanced Q) (issue live + issue readView + f) s)
    (fit : Fits r st ps (s + outside)) :
    ∃ v, callTrusted "read" [.ptr (r i)] st = .ok (v,st) ∧ v.isEmpty = false := by
  obtain ⟨n,ok,rfl⟩ := h
  have hn := mayRead _ _ _ ok
  have bound := (fit.2.2 i).1
  apply read_ok _ _ fit.2.1
  apply (fit.2.2 i).2
  simp [single,hn] at *
  omega

end Companies.Heap
