import Reference.Validity.JoinFactLoop

/-! Query one entering proposition. Effects name resolved places, so
aliases refer to their homes and array or variant writes use the
containing field. Ordinary reads and shared loans never change versions.
The origin of a mutable loan does not change its write effect. -/
namespace Reference.Validity.WrittenEffect
open JoinFactFresh VersionPath VersionRead

-- spec: elab.loop.writes
inductive Borrower where
  | call | closure | alias

-- spec: elab.loop.writes
inductive Effect where
  | assign (w : Place)
  | move (w : Place)
  | lend (to : Borrower) (w : Place)
  | shared (w : Place)
  | observe (w : Place)
  | drop (written : List Place)
  | leaveUsing (written : List Place)

-- spec: elab.loop.writes
inductive Writes : Effect → Place → Prop where
  | assign : Writes (.assign w) w
  | move : Writes (.move w) w
  | lend : Writes (.lend b w) w
  | drop : w ∈ ws → Writes (.drop ws) w
  | leave : w ∈ ws → Writes (.leaveUsing ws) w

-- spec: elab.loop.writes
def places : Effect → List Place
  | .assign w | .move w | .lend _ w => [w]
  | .drop ws | .leaveUsing ws => ws
  | .observe _ | .shared _ => []

-- spec: elab.loop.writes
theorem exact_places (e : Effect) (w : Place) : w ∈ places e ↔ Writes e w := by
  constructor
  · cases e <;> simp [places] <;> intro h
    · cases h; exact .assign
    · cases h; exact .move
    · cases h; exact .lend
    · exact .drop h
    · exact .leave h
  · intro h; cases h <;> simp_all [places]

variable (p : Fact)

-- spec: elab.loop.writes
def safe (es : List Effect) := untouched (es.flatMap places) p

-- spec: elab.loop.writes
def Unchanged (es : List Effect) :=
  ∀ e ∈ es, ∀ w, Writes e w → ∀ a ∈ refs p, ¬Overlap w a

-- spec: elab.loop.writes
theorem safe_iff (es : List Effect) : safe p es = true ↔ Unchanged p es := by
  rw [safe,stable]
  constructor
  · intro ok e m w hit a r
    exact ok a r w (List.mem_flatMap.mpr ⟨e,m,(exact_places ..).mpr hit⟩)
  · intro ok a r w m
    obtain ⟨e,h,j⟩ := List.mem_flatMap.mp m
    exact ok e h w ((exact_places ..).mp j) a r

-- spec: elab.loop.writes logic.version
theorem reads (v : Versions) (es : List Effect) :
    safe p es = true ↔ read (VersionPath.run v (es.flatMap places)) p = read v p :=
  JoinFactFresh.versions ..

-- spec: elab.loop.writes
theorem append (xs ys : List Effect) : safe p (xs ++ ys) = (safe p xs && safe p ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [safe_iff,Unchanged,List.forall_mem_append,Bool.and_eq_true]

end Reference.Validity.WrittenEffect
