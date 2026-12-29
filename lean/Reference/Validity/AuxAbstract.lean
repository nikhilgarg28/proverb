import Reference.Validity.AuxRender

/-! A generic projection is considered separately for each member. The ordinary generic environment supplies possible instantiations and checked evidence of agreement or two different outcomes. Deriving that evidence from arbitrary generic bounds is outside the scope rule. No enumeration or decision procedure for generic equality is assumed. -/
namespace Reference.Validity.AuxAbstract
open AuxTuple AuxNormalize AuxSides

-- spec: ops.using.needs
inductive Member where
  | shared | mutable
  deriving DecidableEq

-- spec: ops.using.needs
def value (m : Member) (t : Tuple) : List (List Nat) :=
  let result := normalize (gather (components t))
  match m with
  | .shared => [result.shared]
  | .mutable => result.sides

-- spec: ops.using.needs
structure Query where
  identity : Nat
  member : Member
  cases : Nat → Tuple

-- spec: ops.using.needs
def atCase (q : Query) (i : Nat) := value q.member (q.cases i)

-- spec: ops.using.needs
inductive Evidence (q : Query) where
  | same (agreement : ∀ i, atCase q i = atCase q 0)
  | different (i j : Nat) (ne : atCase q i ≠ atCase q j)

-- spec: ops.using.needs
structure Input where
  query : Query
  evidence : Evidence query

-- spec: ops.using.needs
inductive Answer where
  | concrete (parts : List (List Nat))
  | projection (key : Nat) (m : Member)
  deriving DecidableEq

-- spec: ops.using.needs
inductive Projects (q : Query) : Answer → Prop where
  | known : (∀ i, atCase q i = p) → Projects q (.concrete p)
  | abstracted : atCase q i ≠ atCase q j → Projects q (.projection q.identity q.member)

-- spec: ops.using.needs
def reduce (x : Input) : Answer :=
  match x.evidence with
  | .same _ => .concrete (atCase x.query 0)
  | .different .. => .projection x.query.identity x.query.member

-- spec: ops.using.needs
theorem justified (x : Input) : Projects x.query (reduce x) := by
  rcases x with ⟨q,ev⟩
  cases ev with
  | same h => exact .known h
  | different _ _ ne => exact .abstracted ne

-- spec: ops.using.needs
theorem unique (h : Projects q a) (g : Projects q b) : a = b := by
  cases h with
  | known all =>
    cases g with
    | known eq => exact congrArg _ ((all 0).symm.trans (eq 0))
    | abstracted ne => exact (ne ((all _).trans (all _).symm)).elim
  | abstracted ne =>
    cases g with
    | known all => exact (ne ((all _).trans (all _).symm)).elim
    | abstracted => rfl

-- spec: ops.using.needs
theorem reduced (x : Input) (a : Answer) : reduce x = a ↔ Projects x.query a := by
  constructor
  · rintro rfl; exact justified x
  · exact unique (justified x)

-- spec: ops.using.needs
def stage : Stage Input Answer Unit where
  check x := .ok (reduce x)
  valid x := Projects x.query
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,reduced]
  errors _ _ := by simp

-- spec: ops.using.needs
def require (x : Input) (p : List (List Nat)) : Except Unit Unit :=
  if reduce x = .concrete p then .ok () else .error ()

-- spec: ops.using.needs
theorem required (x : Input) (p : List (List Nat)) (u : Unit) :
    require x p = .ok u ↔ ∀ i, atCase x.query i = p := by
  cases u
  simp only [require,guard_success,reduced,and_true]
  constructor
  · intro h; cases h; assumption
  · exact Projects.known

-- spec: ops.using.needs
def constraint (x : Input) := Stage.ofDecision (require x)
  (fun p _ => ∀ i, atCase x.query i = p) (required x)

-- spec: ops.using.needs
theorem cannot_guess {x : Input} (ne : atCase x.query i ≠ atCase x.query j) (p : List (List Nat)) :
    (stage.check x = .ok (.projection x.query.identity x.query.member)) ∧
    (constraint x).check p = .error () := by
  refine ⟨(Stage.accepts ..).mpr (.abstracted ne),?_⟩
  rw [Stage.errors]
  rintro ⟨_,all⟩
  exact ne ((all i).trans (all j).symm)

-- spec: ops.using.needs
def specialize (q : Query) (i : Nat) : Answer → List (List Nat)
  | .concrete p => p
  | .projection _ _ => atCase q i

-- spec: ops.using.needs
theorem late (h : Projects q a) (i : Nat) :
    specialize q i a = value q.member (q.cases i) := by
  cases h with
  | known all => exact (all i).symm
  | abstracted => rfl

end Reference.Validity.AuxAbstract
