import Reference.Validity.MergedReturn

/-! An actual return may refresh the addresses in any order. The plan
itself never changes, so the final observation still reads the two sides
in their original order. -/
namespace Reference.Validity.MergedSchedule
open MergedLoan MergedEffect MergedPlace MergedReturn

-- spec: core.check.merged
abbrev Current (V : Type) := Store (Snapshot V)

-- spec: core.check.merged
def mark (p : Path) (now : Current V) : Current V :=
  fun q => if separate p q then now q else .fresh q

-- spec: core.check.merged
inductive State (V : Type) where
  | pending (todo : List Path) (now : Current V)
  | done (output : Output V)

-- spec: core.check.merged
inductive Step (plan : Plan) : State V → State V → Prop where
  | visit (pre post : List Path) (p : Path) (now : Current V) :
      Step plan (.pending (pre ++ p :: post) now) (.pending (pre ++ post) (mark p now))
  | complete (now : Current V) : Step plan (.pending [] now) (.done (now, read now plan))

-- spec: core.check.merged
def sweep (ps : List Path) (now : Current V) : Current V :=
  fun q => if ps.all (fun p => separate p q) then now q else .fresh q

-- spec: core.check.merged
theorem visit (pre post : List Path) (p : Path) (now : Current V) :
    sweep (pre ++ p :: post) now = sweep (pre ++ post) (mark p now) := by
  funext q
  cases h : separate p q <;> simp [sweep,List.all_append,mark,h]

-- spec: core.check.merged
def meaning (plan : Plan) : State V → Output V
  | .pending todo now => (sweep todo now, read (sweep todo now) plan)
  | .done o => o

-- spec: core.check.merged
def rank : State V → Nat
  | .pending todo _ => todo.length + 1
  | .done _ => 0

-- spec: core.check.merged
def normalization (plan : Plan) : Normalization (Step (V := V) plan) (fun s o => s = .done o) where
  meaning := meaning plan
  smaller t s := rank t < rank s
  wellFounded := (measure rank).wf
  preserves h := by
    cases h with
    | visit => simp only [meaning,visit]
    | complete => rfl
  decreases h := by cases h <;> simp [rank] <;> omega
  reads h := by cases h; rfl
  stops h _ next := by cases h; cases next
  progress := fun
    | .done o => .inl ⟨o,rfl⟩
    | .pending [] now => .inr ⟨_,.complete now⟩
    | .pending (p :: ps) now => .inr ⟨_,.visit [] ps p now⟩

-- spec: core.check.merged
def start (σ : Store V) (plan : Plan) : State V :=
  .pending (addresses plan) (fun q => .known (σ q))

-- spec: core.check.merged
theorem completed (σ : Store V) (plan : Plan) {s : State V}
    (path : Steps (Step plan) (start σ plan) s) :
    Steps (Step plan) s (.done (finish σ plan)) := by
  let n := normalization (V := V) plan
  obtain ⟨_,run,rfl⟩ := n.finishes s
  have eq : finish σ plan = n.meaning s := n.preserves_steps path
  rw [eq]
  exact run

-- spec: core.check.merged
theorem schedules (σ : Store V) (plan : Plan) (out : Output V) :
    Steps (Step plan) (start σ plan) (.done out) ↔ Returns σ plan out := by
  rw [← finished]
  constructor
  · exact fun path => (normalization plan).preserves_steps path
  · rintro rfl
    exact completed σ plan .refl

-- spec: core.check.merged core.check.apart
theorem all_calls (σ : Store V) (t : PermissionType.Ty) (os : Others) (a : Arg) (o : Output V) :
    (call σ t os).check a = .ok o ↔
      ∃ p, Forms .exclusive t a p ∧ Clear .exclusive os p ∧
        Steps (Step p) (start σ p) (.done o) := by
  simp only [called,schedules]

end Reference.Validity.MergedSchedule
