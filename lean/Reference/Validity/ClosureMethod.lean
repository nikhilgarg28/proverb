import Reference.Validity.ClosureOwn
import Reference.Validity.BorrowSource

/-! Repetitions of concrete requirements give a local spelling to an
existing permission. They do not introduce a second permission or
contribute to inference of associated needs. Ordinary binder checks
supply these (optional) distinct names. -/
namespace Reference.Validity.ClosureMethod
open UnitOperand (Need)
open ClosureOwn
open BorrowSource (Align)

-- spec: fn.closure.needs.method
structure Entry where
  label : Option Nat
  need : Need

-- spec: fn.closure.needs.method
inductive Origin where
  | inherited | additional

-- spec: fn.closure.needs.method
abbrev Classified := Origin × Entry

-- spec: fn.closure.needs.method
def matchesNeed (x y : Need) :=
  decide (x.mode = y.mode ∧ PermissionNotation.code x.type = PermissionNotation.code y.type)

-- spec: fn.closure.needs.method
theorem same (x y : Need) : matchesNeed x y = true ↔ x = y := by
  rw [matchesNeed,decide_eq_true_eq]
  constructor
  · rcases x with ⟨a,m⟩; rcases y with ⟨b,n⟩
    intro h
    exact congr (congrArg Need.mk (PermissionNotation.faithful a b h.2)) h.1
  · rintro rfl; exact ⟨rfl,rfl⟩

-- spec: fn.closure.needs.method
inductive Classifies (c : Context) : Entry → Classified → Prop where
  | inherited : e.need ∈ c.permissions → Classifies c e (.inherited,e)
  | additional : e.need ∉ c.permissions → Classifies c e (.additional,e)

-- spec: fn.closure.needs.method
def classify (c : Context) (e : Entry) : Classified :=
  if c.permissions.any (matchesNeed e.need) then (.inherited,e) else (.additional,e)

-- spec: fn.closure.needs.method
theorem classified (c : Context) (e : Entry) (o : Classified) :
    classify c e = o ↔ Classifies c e o := by
  have found : c.permissions.any (matchesNeed e.need) = true ↔ e.need ∈ c.permissions := by
    simp [List.any_eq_true,same]
  rw [classify]
  constructor
  · split <;> rename_i h <;> rintro rfl
    · exact .inherited (found.mp h)
    · exact .additional (mt found.mpr h)
  · intro h; cases h with
    | inherited m => exact ite_eq_left (found.mpr m)
    | additional m => exact ite_eq_right (mt found.mp m)

-- spec: fn.closure.needs.method
def prepare (c : Context) (xs : List Entry) := xs.map (classify c)

-- spec: fn.closure.needs.method
theorem prepared (c : Context) (xs : List Entry) (ys : List Classified) :
    prepare c xs = ys ↔ Align (Classifies c) xs ys := by
  constructor
  · rintro rfl; induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons ((classified ..).mp rfl) ih
  · intro h; induction h with
    | nil => rfl
    | cons one _ ih => exact congr (congrArg List.cons ((classified ..).mpr one)) ih

-- spec: fn.closure.needs.method
def stage (c : Context) : Stage (List Entry) (List Classified) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (prepare c xs)) (Align (Classifies c))
    (fun xs ys => by rw [Except.ok.injEq,prepared])

-- spec: fn.closure.needs.method fn.closure.needs.type
def extra : Classified → Option Need
  | (.inherited,_) => none
  | (.additional,e) => some e.need

-- spec: fn.closure.needs.method fn.closure.needs.type
def others (c : Context) (xs : List Entry) := (prepare c xs).filterMap extra

-- spec: fn.closure.needs.method fn.closure.needs.type
theorem residual (c : Context) (xs : List Entry) (q : Need) :
    q ∈ others c xs ↔ (∃ e ∈ xs, e.need = q) ∧ q ∉ c.permissions := by
  rw [others,prepare,List.mem_filterMap]
  constructor
  · rintro ⟨o,m,h⟩
    obtain ⟨e,inList,eq⟩ := List.mem_map.mp m
    cases (classified ..).mp eq with
    | inherited => cases h
    | additional a => cases h; exact ⟨⟨_,inList,rfl⟩,a⟩
  · rintro ⟨⟨e,m,rfl⟩,a⟩
    exact ⟨_,List.mem_map.mpr ⟨e,m,(classified ..).mpr (.additional a)⟩,rfl⟩

-- spec: fn.closure.needs.method fn.closure.needs.type
theorem alias_of (h : Inherits ps es c) (m : ClosureOwn.Entry.permission q ∈ es)
    (i : Nat) (xs : List Entry) :
    prepare c (⟨some i,q⟩ :: xs) = (.inherited,⟨some i,q⟩) :: prepare c xs ∧
    others c (⟨some i,q⟩ :: xs) = others c xs := by
  have eq := (classified c ⟨some i,q⟩ _).mpr (.inherited (((exact_members h).2.2 q).mpr m))
  have head : prepare c (⟨some i,q⟩ :: xs) =
      (.inherited,⟨some i,q⟩) :: prepare c xs := by exact congr (congrArg List.cons eq) rfl
  exact ⟨head,by rw [others,head]; rfl⟩

end Reference.Validity.ClosureMethod
