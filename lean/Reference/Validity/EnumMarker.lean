import Reference.Validity.ElideClass
import Reference.Validity.ElideSlots

/-! Select the runtime declarations that can acquire Phantom. Count variants even when a particular payload is uninhabited. The explicit representation check applies to runtime enums. Already logical types use their existing marker regardless of their number of constructors. -/
namespace Reference.Validity.EnumMarker
open ElideClass

-- spec: types.class.phantom
inductive Shape where
  | record (fields : List Part)
  | variants (explicitRepr : Bool) (arms : List (List Part))

-- spec: types.class.phantom
structure Input where
  id : Nat
  requested : Bool
  shape : Shape

-- spec: types.class.phantom
def parts : Shape → List Part
  | .record fs => fs
  | .variants _ arms => arms.flatten

-- spec: types.class.phantom types.enum
def needsRepresentation : Shape → Bool
  | .record _ => false
  | .variants repr arms => repr || decide (1 < arms.length)

-- spec: types.class.phantom
def classify (i : Input) : Decl :=
  ⟨i.id,i.requested,needsRepresentation i.shape,parts i.shape⟩

-- spec: types.class.phantom types.enum
inductive Admissible : Shape → Prop where
  | record : (∀ f ∈ fs, Phantom f) → Admissible (.record fs)
  | variants : arms.length ≤ 1 → (∀ fs ∈ arms, ∀ f ∈ fs, Phantom f) →
      Admissible (.variants false arms)

-- spec: types.class.phantom
inductive Valid : Input → Part → Prop where
  | ordinary : Valid ⟨n,false,s⟩ (.runtime n)
  | requested : Admissible s → Valid ⟨n,true,s⟩ (.marked n)

-- spec: types.class.phantom types.enum
theorem structural (s : Shape) :
    needsRepresentation s = false ∧ (∀ f ∈ parts s, Phantom f) ↔ Admissible s := by
  constructor
  · cases s with
    | record => exact fun h => .record h.2
    | variants repr arms =>
      simp only [needsRepresentation,Bool.or_eq_false_iff,decide_eq_false_iff_not,Nat.not_lt,parts]
      rintro ⟨⟨rfl,small⟩,fields⟩
      exact .variants small fun fs a f m => fields f (List.mem_flatten.mpr ⟨_,a,m⟩)
  · intro h
    cases h with
    | record fs => exact ⟨rfl,fs⟩
    | variants small all =>
      refine ⟨by simp [needsRepresentation,small],?_⟩
      intro f m
      obtain ⟨fs,a,b⟩ := List.mem_flatten.mp m
      exact all fs a f b

-- spec: types.class.phantom
def check (i : Input) := ElideClass.check (classify i)

-- spec: types.class.phantom
theorem checked (i : Input) (p : Part) : check i = .ok p ↔ Valid i p := by
  rw [check,ElideClass.checked]
  constructor
  · rcases i with ⟨n,_|_,s⟩
    · intro h; cases h; exact .ordinary
    · unfold classify
      generalize eq : needsRepresentation s = b
      intro h
      cases h with
      | derive fs => exact .requested ((structural ..).mp ⟨eq,fs⟩)
  · intro h
    cases h with
    | ordinary => exact .ordinary
    | requested good =>
      obtain ⟨b,fs⟩ := (structural ..).mpr good
      simp only [classify,b]
      exact .derive fs

-- spec: types.class.phantom
def stage := Stage.ofDecision check Valid checked

-- spec: types.class.phantom types.enum
theorem enumeration (n : Nat) (repr : Bool) (arms : List (List Part)) :
    stage.check ⟨n,true,.variants repr arms⟩ = .ok (.marked n) ↔
    repr = false ∧ arms.length ≤ 1 ∧ ∀ fs ∈ arms, ∀ f ∈ fs, Phantom f := by
  rw [Stage.accepts]
  constructor
  · intro h; cases h with
    | requested good => cases good with | variants count all => exact ⟨rfl,count,all⟩
  · rintro ⟨rfl,count,all⟩; exact .requested (.variants count all)

-- spec: types.class.phantom
theorem unmarked (n : Nat) (s : Shape) :
    stage.check ⟨n,false,s⟩ = .ok (.runtime n) := rfl

-- spec: types.class.phantom types.enum
theorem rejects (n : Nat) (r : Bool) (arms : List (List Part)) :
    stage.check ⟨n,true,.variants r arms⟩ = .error () ↔
      ¬ (r = false ∧ arms.length ≤ 1 ∧ ∀ fs ∈ arms, ∀ f ∈ fs, Phantom f) := by
  rw [← enumeration n r arms,Stage.errors,Stage.accepts]
  constructor
  · exact fun h ok => h ⟨_,ok⟩
  · rintro bad ⟨p,ok⟩
    cases ok with
    | requested h => exact bad (.requested h)

-- spec: types.class.phantom erase.phantom
theorem logical (arms : List (List Part)) :
    ∀ i, i < arms.length → ElideSlots.skip .stored ⟨i,.value,.logical⟩ = true :=
  fun _ _ => rfl

end Reference.Validity.EnumMarker
