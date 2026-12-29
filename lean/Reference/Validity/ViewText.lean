import Reference.Validity.ViewDecode
import Reference.Validity.ViewOrigin
import Reference.Validity.ViewSnapshot

/-! A view of bytes contains its region and offset. A text view has
the same representation with an erased well-formedness proof. The
runtime test provides this proof. Converting a view requires evidence
already available to the caller, even for a well-formed byte literal. -/
namespace Reference.Validity.ViewText
open ViewDecode ViewSnapshot

-- spec: types.slice text.str text.bytes
structure Bytes (w : Nat) where
  region : Nat
  offset : Nat
  content : Snap w UInt8

-- spec: text.str text.str.valid text.bytes
structure Text (w : Nat) where
  bytes : Bytes w
  valid : Valid bytes.content.items

variable {w : Nat}

-- spec: text.str text.bytes core.ctx.unsized
def read (s : Text w) : Bytes w := s.bytes

-- spec: text.str core.check.len text.bytes
def model (s : Text w) := (read s).content.items

-- spec: text.str text.bytes text.str.valid core.ctx.unsized core.check.len
theorem same (s : Text w) :
    (read s).region = s.bytes.region ∧ (read s).offset = s.bytes.offset ∧
    model s = s.bytes.content.items ∧ Valid (model s) ∧
    (size (read s).content).val = (model s).length :=
  ⟨rfl,rfl,rfl,s.valid,rfl⟩

-- spec: text.str text.bytes text.str.valid
inductive Evidence (b : Bytes w) where
  | missing
  | proof (h : Valid b.content.items)

-- spec: text.str text.bytes text.str.valid
def produce (b : Bytes w) : Evidence b → Except Unit (Text w)
  | .missing => .error ()
  | .proof h => .ok ⟨b,h⟩

-- spec: text.str text.bytes text.str.valid
theorem produced (b : Bytes w) (e : Evidence b) (s : Text w) :
    produce b e = .ok s ↔ (∃ h, e = .proof h) ∧ read s = b := by
  cases e with
  | missing => simp [produce]
  | proof h =>
    cases s
    simp [read,produce,h,eq_comm]

-- spec: text.str text.bytes text.str.valid
def stage (b : Bytes w) : Stage (Evidence b) (Text w) Unit :=
  Stage.ofDecision (produce b) (fun e s => (∃ h, e = .proof h) ∧ read s = b) (produced b)

-- spec: text.str text.bytes text.str.valid
theorem need (s : Text w) :
    produce (read s) .missing = .error () ∧
    produce (read s) (.proof s.valid) = .ok s := ⟨rfl,rfl⟩

-- spec: text.str.valid text.bytes
def check (b : Bytes w) : Except Unit (Evidence b) :=
  if h : test b.content.items = true then
    .ok (.proof ((exact_test _).mp h))
  else .error ()

-- spec: text.bytes text.str.valid
theorem checked (b : Bytes w) (e : Evidence b) :
    check b = .ok e ↔ ∃ h, e = .proof h := by
  unfold check
  split
  · cases e <;> simp_all
  · cases e with
    | missing => simp
    | proof h => exact absurd ((exact_test _).mpr h) (by assumption)

-- spec: text.bytes text.str.valid
def checkStage (b : Bytes w) : Stage Unit (Evidence b) Unit :=
  Stage.ofDecision (fun _ => check b) (fun _ e => ∃ h, e = .proof h)
    (fun _ => checked b)

-- spec: text.bytes text.str.valid
def convert (b : Bytes w) : Except Unit (Text w) := do
  let e ← check b
  produce b e

-- spec: text.bytes text.str.valid
theorem converted (b : Bytes w) (s : Text w) :
    convert b = .ok s ↔ read s = b := by
  simp only [convert,bind_ok,checked,produced]
  constructor
  · exact fun ⟨_,_,_,h⟩ => h
  · rintro rfl
    exact ⟨.proof s.valid,⟨_,rfl⟩,⟨_,rfl⟩,rfl⟩

-- spec: text.bytes text.str.valid
def conversion (w : Nat) : Stage (Bytes w) (Text w) Unit :=
  Stage.ofDecision convert (fun b s => read s = b) converted

-- spec: text.bytes text.str.valid
theorem invalid (b : Bytes w) :
    convert b = .error () ↔ ¬ Valid b.content.items := by
  unfold convert check
  split
  · next h => simp [Bind.bind,Except.bind,produce,(exact_test _).mp h]
  · next h => exact iff_of_true rfl (fun v => h ((exact_test _).mpr v))

-- spec: text.str types.slice core.ctx.unsized text.bytes
theorem shared (src : ViewOrigin.Source) (a : ViewOrigin.Access)
    (h : ViewOrigin.Place .text src a) :
    ViewOrigin.run .text src .bytes = .ok a ∧
    ViewOrigin.run .slice (.hold .shared) (.borrow .shared) = .ok .shared ∧
    ViewOrigin.run .slice (.hold .shared) (.borrow .exclusive) = .error () :=
  ⟨(ViewOrigin.library src a h).2,rfl,rfl⟩

end Reference.Validity.ViewText
