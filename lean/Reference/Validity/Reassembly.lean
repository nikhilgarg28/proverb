import Reference.Validity.HomeHistory

/-! Choose a deterministic ghost name after explicit destruction.
Only the owner of the checked field bundles may reassemble them.
This names an enclosing obligation, independent of storage origin. -/
namespace Reference.Validity.Reassembly
open LinearHome HomeHistory

-- spec: core.check.destruct core.ghost.linear
def next : List Token → Nat
  | [] => 0
  | .duty _ n :: ts => max (n+1) (next ts)
  | .permission _ :: ts => next ts

-- spec: core.check.destruct core.ghost.linear
theorem bound (ts : List Token) (k : Kind) (n : Nat) (mem : Token.duty k n ∈ ts) :
    n < next ts := by
  induction ts with
  | nil => cases mem
  | cons t ts ih =>
    cases t with
    | permission => exact ih (by simpa using mem)
    | duty u m =>
      rw [next]
      rcases List.mem_cons.mp mem with eq|h
      · cases eq; exact Nat.le_max_left _ _
      · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

-- spec: core.check.destruct core.ghost.linear
theorem fresh (ts : List Token) (k : Kind) : Token.duty k (next ts) ∉ ts :=
  fun h => Nat.lt_irrefl _ (bound ts k _ h)

variable {F : Type} (unrelated retired : List Token) (kind : Kind)

-- spec: core.check.destruct core.ghost.linear
def build (fs : List (F × List Token)) : Place F :=
  let used := (fs.flatMap Prod.snd ++ unrelated) ++ retired
  reassemble (some (kind,next used)) fs

-- spec: core.check.destruct core.ghost.linear
theorem complete (a : Access) (v : Bundle F) (out : Place F)
    (ok : destruct a (.whole v) = .ok out)
    (inv : Valid ⟨held (.whole v) ++ unrelated,retired⟩) :
    let done := tickets v.parent ++ retired
    let whole := build unrelated done kind v.fields
    ∃ n, held whole = Token.duty kind n :: held out ∧
      Steps Change ⟨held (.whole v) ++ unrelated,retired⟩ ⟨held whole ++ unrelated,done⟩ ∧
      (held whole ++ unrelated).Nodup ∧ ∀ old ∈ tickets v.parent, old ∉ held whole ++ unrelated := by
  obtain ⟨_,_,rfl,_⟩ := retains v a out ok
  exact ⟨_,restored a v _ ok kind _,reissued unrelated retired a v _ ok kind _ (fresh _ _),
    new_parent unrelated retired a v _ ok kind _ inv (fresh _ _)⟩

end Reference.Validity.Reassembly
