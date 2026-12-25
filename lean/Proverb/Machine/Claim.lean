/-
Access through a claim (RFC 0107 `ptr.borrow`): a claim ties a Corp's stake to
a state the library chooses. `foundation::corp` declares one shared and one
exclusive borrow. These theorems are what makes their contracts true.
-/
import Proverb.Machine.Place

namespace Proverb.Machine
open Charter

variable {S : Setting}

/-- What a library says of its state `G` at an index `I` that never changes:
    the invariant between the two, and the stake the state stands for in the
    books of Corp `c` (`foundation::corp::State`). -/
structure ClaimState (S : Setting) (c : Nat) (I G : Type _) where
  holds : G → I → Prop
  stake : G → I → S.F.S c

namespace ClaimState
variable {c : Nat} {t : S.Vs.Ty} {a : Loc} {I G : Type _} (K : ClaimState S c I G)

/-- What a claim to the state `g` owns: that stake, and nothing of any other
    Corp. -/
def owns (g : G) (i : I) : Holding S.F := .single c (K.stake g i)

/-- `may_read`: the books say what is at `a`. -/
def mayRead (t : S.Vs.Ty) (g : G) (i : I) (a : Loc) (v : S.Vs.V) : Prop :=
  reads S c t (K.stake g i) a v

/-- `may_write`: `old` is at `a`, and writing any value `v` there leaves
    books that accept the stake of `next v`, which keeps the invariant. -/
def mayWrite (t : S.Vs.Ty) (g : G) (i : I) (a : Loc) (old : S.Vs.V) (next : S.Vs.V → G) : Prop :=
  K.mayRead t g i a old ∧
  ∀ v, S.Vs.hasTy v t → K.holds (next v) i ∧ writes S c t (K.stake g i) a v (K.stake (next v) i)

/-- `borrow`: the memory at `a` holds `v` for as long as the claim is
    lent. -/
theorem borrow {w : World S} (hw : Inv S w) {g : G} {i : I} {v : S.Vs.V} {o : Holding S.F}
    (ok : K.mayRead t g i a v) (own : w.own = join (K.owns g i) o) :
    observe w.mem t a = some v := by
  have books := hw.2 c
  simp only [own, Holding.join_apply, owns, Holding.single_same] at books
  rw [assoc] at books
  exact (ok w.mem _ hw.1 books).2

/-- `borrow_mut`: `old` is there to begin with. Writing `v` does not fault
    and gives back `old`, and the global invariant holds with the claim at
    `next v`. Anything the caller proved of `next v` for every `v` is then
    true of the claim it gets back. -/
theorem borrow_mut {w : World S} (hw : Inv S w) {g : G} {i : I} {old v : S.Vs.V}
    {next : S.Vs.V → G} {o : Holding S.F} {after : G → S.Vs.V → Prop}
    (ok : K.mayWrite t g i a old next) (promised : ∀ v, after (next v) v)
    (typed : S.Vs.hasTy v t)
    (own : w.own = join (K.owns g i) (join (S.gst (S.Vs.ghost v)) o)) :
    observe w.mem t a = some old ∧
    (∃ m, Replace w.mem t a v old m) ∧
    ∀ was m, Replace w.mem t a v was m →
      was = old ∧ K.holds (next v) i ∧ after (next v) v ∧
      Inv S ⟨m, join (K.owns (next v) i) (join (S.gst (S.Vs.ghost was)) o)⟩ := by
  have seen := K.borrow hw ok.1 own
  obtain ⟨kept, write⟩ := ok.2 v typed
  have write : writes S c t (K.owns g i c) a v (K.owns (next v) i c) := by
    simpa only [owns, Holding.single_same] using write
  have others : ∀ d, d ≠ c → K.owns (next v) i d = K.owns g i d := by
    intro d ne
    simp only [owns, Holding.single_ne _ (Ne.symm ne)]
  obtain ⟨room, post⟩ := replace_step hw write others typed own
  refine ⟨seen, replace_exists seen room typed, fun was m step => ?_⟩
  exact ⟨take_val step.choose_spec.1 seen, kept, promised v, post was m step⟩

end ClaimState
end Proverb.Machine
