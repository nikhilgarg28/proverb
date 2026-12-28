import Reference.Validity.CaptureSchedule
import Reference.Validity.ClosureLocals

/-! Select the non-propositional type entries from the resolved
capture list. The surrounding ordinary type judgment supplies the
type denoted by each resolved type ID, before rebasing free locals.
Propositions take the evidence route even if their type is Fungible. -/
namespace Reference.Validity.CaptureData
open CaptureTypes CaptureResolution ClosureEntries
open UnitOperand (Need)
open PermissionType (Request)
open PermissionPlan (Mode)

-- spec: fn.capture.by-type
abbrev Input := Mode × Request

-- spec: fn.capture.by-type fn.capture.entry fn.capture.fact
def extract (d : Schema) (ty : Nat → Request) : Binding → Option Input
  | .byType m i => match (d (.byType m i)).kind with
    | .data => some (m,ty i)
    | .proof => none
  | _ => none

-- spec: fn.capture.by-type fn.capture.entry fn.capture.fact
theorem included (d : Schema) (ty : Nat → Request) (xs : List Binding) (x : Input) :
    x ∈ xs.filterMap (extract d ty) ↔ ∃ m i, Binding.byType m i ∈ xs ∧
      (d (.byType m i)).kind = .data ∧ x = (m,ty i) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b,h,g⟩
    cases b with
    | value | mutable => cases g
    | byType m i =>
      rw [extract] at g
      cases e : (d (.byType m i)).kind <;> rw [e] at g <;> cases g
      exact ⟨_,_,h,e,rfl⟩
  · rintro ⟨m,i,h,g,rfl⟩; exact ⟨_,h,by rw [extract,g]⟩

-- spec: fn.capture.by-type
def check (e : Env) (x : Input) : Except Unit Need :=
  (ClosureEntries.check e (.permission none x.1 x.2 .closed)).map ClosureMethod.Entry.need

-- spec: fn.capture.by-type perm.merged
def Admits (e : Env) (x : Input) (q : Need) :=
  PermissionType.Resolves e.types x.2 q.type ∧ MergedKind.Permitted e.classes q.type ∧
    (q.mode = .take → MergedKind.Sized e.classes q.type) ∧ q.mode = x.1

-- spec: fn.capture.by-type perm.merged
theorem checked (e : Env) (x : Input) (q : Need) :
    check e x = .ok q ↔ Admits e x q := by
  constructor
  · rw [check]
    cases h : ClosureEntries.check .. <;> intro p <;> cases p
    cases (ClosureEntries.checked ..).mp h with
    | permission a b c => exact ⟨a,b,c,rfl⟩
  · rcases q with ⟨t,m⟩
    rintro ⟨r,f,s,eq⟩
    change m = x.1 at eq
    subst m
    rw [check,(ClosureEntries.checked ..).mpr (.permission r f s)]
    rfl

-- spec: fn.capture.by-type
def stage (e : Env) := Stage.ofDecision (fun xs : List Input => xs.mapM (check e))
  (Each (Admits e)) (fun xs ys => traverse _ _ xs (fun x _ => checked e x) ys)

-- spec: fn.capture.by-type
theorem fungible (h : Each (Admits e) xs ys) :
    ∀ q ∈ ys, MergedKind.Permitted e.classes q.type := by
  induction h with
  | nil => intro q m; cases m
  | cons a _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact a.2.1
    · exact ih q m

-- spec: fn.capture.by-type fn.capture.about
theorem rebasing (ty : Nat → Request) (h : Layout d pre xs fs) :
    (fs.map Field.binding).filterMap (extract d ty) = xs.filterMap (extract d ty) := by
  rw [CaptureTypes.order h]

end Reference.Validity.CaptureData
