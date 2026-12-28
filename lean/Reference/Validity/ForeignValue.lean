import Reference.Validity.ArrayLayout

/-! Value eligibility for defined C entry points. This is the projection
of a resolved type before erasure. Integer compatibility, runtime kind
and the Copy and Discard judgments are supplied for the selected target
and instantiation. Keep the complete field list, even for private fields. -/
namespace Reference.Validity.ForeignValue

-- spec: trust.abi.values trust.abi.type
inductive Scalar where
  | integer (kind : Nat) (compatible : Bool)
  | boolean
  | float (wide : Bool)

-- spec: trust.abi.values trust.abi.type
structure Flags where
  external : Bool
  runtime : Bool
  copyable : Bool
  discardable : Bool

-- spec: trust.abi.values trust.abi.type
inductive Excluded where
  | enumeration | union | array | pointer | functionPointer | borrowed
  | logical | logicalParameters | other

-- spec: trust.abi.values trust.abi.type
inductive Ty where
  | scalar (s : Scalar)
  | unit
  | record (flags : Flags) (fields : List Ty)
  | alias (target : Ty)
  | excluded (why : Excluded)

-- spec: trust.abi.values
inductive Use where
  | parameter | field | result
  deriving DecidableEq

-- spec: trust.abi.values trust.abi.type
inductive Passing where
  | value | void
  deriving DecidableEq

-- spec: trust.abi.values trust.abi.type
inductive Permitted : Use → Ty → Passing → Prop where
  | integer : Permitted u (.scalar (.integer n true)) .value
  | boolean : Permitted u (.scalar .boolean) .value
  | float : Permitted u (.scalar (.float wide)) .value
  | unit : Permitted .result .unit .void
  | record : fields ≠ [] → (∀ t ∈ fields, Permitted .field t .value) →
      Permitted u (.record ⟨true,true,true,true⟩ fields) .value
  | alias : Permitted u t p → Permitted u (.alias t) p

-- spec: trust.abi.values trust.abi.type
def classify (u : Use) : Ty → Option Passing
  | .unit => if u = .result then some .void else none
  | .scalar (.integer _ false) | .excluded _ => none
  | .scalar _ => some .value
  | .alias t => classify u t
  | .record f ts =>
    if f.external && f.runtime && f.copyable && f.discardable && !ts.isEmpty &&
        ts.all (fun t => classify .field t == some .value) then some .value else none

-- spec: trust.abi.values trust.abi.type
theorem recognized (u : Use) (t : Ty) (p : Passing) :
    classify u t = some p ↔ Permitted u t p := by
  induction t using Ty.rec (motive_2 := fun ts =>
      ∀ a ∈ ts, classify .field a = some .value ↔ Permitted .field a .value)
      generalizing u p with
  | nil _ h => cases h
  | cons x xs ih tail a h =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact ih ..
    · exact tail a mem
  | unit =>
    simp [classify]
    exact ⟨fun ⟨h,r⟩ => h ▸ r ▸ Permitted.unit,by intro h; cases h; simp⟩
  | excluded => simp [classify]; intro h; cases h
  | alias t ih =>
    rw [classify,ih]
    exact ⟨.alias,fun | .alias a => a⟩
  | scalar s =>
    cases s with
    | integer _ ok =>
      cases ok
      · simp [classify]; intro h; cases h
      · simp [classify]; exact ⟨by rintro rfl; exact .integer,by intro h; cases h; rfl⟩
    | boolean =>
      simp [classify]; exact ⟨by rintro rfl; exact .boolean,by intro h; cases h; rfl⟩
    | float =>
      simp [classify]; exact ⟨by rintro rfl; exact .float,by intro h; cases h; rfl⟩
  | record f ts ih =>
    constructor
    · intro h
      rcases f with ⟨e,r,c,d⟩
      rw [classify] at h
      split at h
      case isFalse => contradiction
      rename_i ok
      cases h
      simp [List.all_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,ne⟩,all⟩ := ok
      exact .record ne (fun x hx => (ih x hx).mp (all x hx))
    · intro h
      cases h with
      | record ne all =>
        rw [classify,ite_eq_left]
        · simp [List.all_eq_true,ne]
          exact fun x hx => (ih x hx).mpr (all x hx)

-- spec: trust.abi.values trust.abi.type
def admit (u : Use) (t : Ty) : Except Unit Passing :=
  match classify u t with
  | none => .error ()
  | some p => .ok p

-- spec: trust.abi.values trust.abi.type
theorem admitted (u : Use) (t : Ty) (p : Passing) :
    admit u t = .ok p ↔ Permitted u t p := by
  rw [← recognized]
  unfold admit
  cases classify u t <;> simp

-- spec: trust.abi.values trust.abi.type
def stage (u : Use) : Stage Ty Passing Unit :=
  Stage.ofDecision (admit u) (Permitted u) (admitted u)

-- spec: trust.abi.values trust.abi.type
theorem transparent (u : Use) (t : Ty) : admit u (.alias t) = admit u t := by
  simp [admit,classify]

-- spec: trust.abi.values types.zero-size
theorem unit_result :
    admit .result .unit = .ok .void ∧ admit .field .unit = .error () ∧
    admit .parameter .unit = .error () := by simp [admit,classify]

-- spec: trust.abi.values types.zero-size
theorem empty (u : Use) (f : Flags) : admit u (.record f []) = .error () := by
  simp [admit,classify]

-- spec: trust.abi.values trust.abi.type
theorem forbidden (u : Use) (why : Excluded) : admit u (.excluded why) = .error () := by
  simp [admit,classify]

-- spec: trust.abi.values types.array
theorem array (n limit : Nat) (t : ArrayLayout.Shape) :
    admit .parameter (.excluded .array) = .error () ∧
    ArrayLayout.request limit .definedExtern n t = .error () :=
  ⟨forbidden ..,ArrayLayout.extern_rejected ..⟩

end Reference.Validity.ForeignValue
