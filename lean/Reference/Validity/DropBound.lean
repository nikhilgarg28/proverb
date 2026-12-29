import Reference.Validity.DropTransfer

/-! The Discard and Drop part of a resolved type or associated type
bound. Evidence is relative to the checking context. A contract here
records the visible parts (possibly abstract) and whether exact unit
is established. Absence means that no dictionary is available. Include
the default dictionary even for a plain Discard type. -/
namespace Reference.Validity.DropBound
open DropStatus

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Requirement where
  | unrestricted | method | unitResult
  deriving DecidableEq

-- spec: values.drop.param types.param.discard gen.assoc.discard
structure Bound where
  marked : Bool
  extra : Requirement
  deriving DecidableEq

-- spec: values.drop.param types.param.discard gen.assoc.discard
inductive Meets : Requirement → Option Contract → Prop where
  | any : Meets .unrestricted a
  | method : Meets .method (some c)
  | unit : c.givesUnit = true → Meets .unitResult (some c)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def has : Requirement → Option Contract → Bool
  | .unrestricted,_ => true
  | .method,some _ => true
  | .unitResult,some c => c.givesUnit
  | _,none => false

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem satisfied (r : Requirement) (a : Option Contract) : has r a = true ↔ Meets r a := by
  constructor
  · cases r with
    | unrestricted => exact fun _ => .any
    | method => cases a <;> intro h; cases h; exact .method
    | unitResult => cases a <;> intro h; cases h; exact .unit h
  · intro h; cases h <;> first | rfl | assumption

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.discard
theorem total_bound (r : Requirement) (a : Option Contract)
    (free : classify a = .discard) : Meets r a := by
  cases a with
  | none => cases free
  | some c =>
    cases r with
    | unrestricted => exact .any
    | method => exact .method
    | unitResult => exact .unit (((iff_free _).mp free).2.2)

-- spec: values.drop.param types.param.discard gen.assoc.discard
def Admits (b : Bound) (a : Option Contract) :=
  (b.marked = false → classify a = .discard) ∧ Meets b.extra a

-- spec: values.drop.param types.param.discard gen.assoc.discard
def allows (b : Bound) (a : Option Contract) :=
  (b.marked || decide (classify a = .discard)) && has b.extra a

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem allowed (b : Bound) (a : Option Contract) : allows b a = true ↔ Admits b a := by
  cases b with | mk m r => cases m <;> simp [allows,Admits,satisfied]

-- spec: values.drop.param types.param.discard gen.assoc.discard
def admit (b : Bound) (a : Option Contract) : Except Unit (Option Contract) :=
  if allows b a then .ok a else .error ()

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem admitted (b : Bound) (a o : Option Contract) :
    admit b a = .ok o ↔ Admits b a ∧ a = o := by
  unfold admit
  rw [← allowed]
  split <;> simp_all

-- spec: values.drop.param types.param.discard gen.assoc.discard
def stage (b : Bound) : Stage (Option Contract) (Option Contract) Unit :=
  Stage.ofDecision (admit b) (fun a o => Admits b a ∧ a = o) (admitted b)

-- spec: values.drop.param types.param.discard gen.assoc.discard values.drop.discard
theorem unmarked (r : Requirement) (a : Option Contract) :
    Admits ⟨false,r⟩ a ↔ classify a = .discard :=
  ⟨fun h => h.1 rfl,fun h => ⟨fun _ => h,total_bound _ _ h⟩⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem marked (r : Requirement) (a : Option Contract) :
    Admits ⟨true,r⟩ a ↔ Meets r a :=
  ⟨And.right,fun h => ⟨by simp,h⟩⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem unrestricted (a : Option Contract) : Admits ⟨true,.unrestricted⟩ a :=
  (marked ..).mpr .any

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem bounded (a : Option Contract) :
    Admits ⟨true,.method⟩ a ↔ ∃ c, a = some c := by
  rw [marked]
  exact ⟨by intro h; cases h; exact ⟨_,rfl⟩,by rintro ⟨_,rfl⟩; exact .method⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem gives (a : Option Contract) :
    Admits ⟨true,.unitResult⟩ a ↔ ∃ c, a = some c ∧ c.givesUnit = true := by
  rw [marked]
  exact ⟨by intro h; cases h; exact ⟨_,rfl,by assumption⟩,
    by rintro ⟨_,rfl,h⟩; exact .unit h⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem accepts_free (b : Bound) (a : Option Contract) (h : classify a = .discard) :
    admit b a = .ok a :=
  (admitted ..).mpr ⟨⟨fun _ => h,total_bound _ _ h⟩,rfl⟩

-- spec: values.drop.param types.param.discard gen.assoc.discard
theorem only_marked (r : Requirement) :
    Admits ⟨true,r⟩ none ↔ r = .unrestricted := by
  rw [marked,← satisfied]
  cases r <;> simp [has]

end Reference.Validity.DropBound
