import Reference.Validity.EmptyLayout
import Reference.Validity.ForeignDeclaration

/-! Compute the C representation of an admitted value after qualification.
The target supplies its arithmetic scalar layouts. Each record places
those and its nested records in declaration order. -/
namespace Reference.Validity.ForeignRecord
open ForeignValue RecordLayout

-- spec: trust.abi.values trust.layout mem.layout
structure ABI where
  scalar : Scalar → Field
  positive : ∀ s, 0 < (scalar s).bytes

variable (abi : ABI)

/- This recursion is internal. Only the checked entry below exposes a
layout. Rejected fields, including erased fields, cannot disappear
from the qualification test. -/
-- spec: trust.layout mem.layout
def field : Ty → Field
  | .scalar s => abi.scalar s
  | .unit | .excluded _ => EmptyLayout.empty
  | .alias t => field t
  | .record _ ts => EmptyLayout.aggregate (ts.map (fun t => some (field t)))

-- spec: trust.layout mem.layout trust.abi.type
def plan : Ty → Plan
  | .alias t => plan t
  | .record _ ts => pack (ts.map (field abi))
  | .scalar s => ⟨[],⟨(abi.scalar s).bytes,(abi.scalar s).align⟩⟩
  | .unit | .excluded _ => ⟨[],⟨0,1⟩⟩

-- spec: trust.layout mem.layout
theorem sizes (t : Ty) :
    (plan abi t).layout = ⟨(field abi t).bytes,(field abi t).align⟩ := by
  induction t using Ty.rec (motive_2 := fun _ => True) with
  | alias t ih => rw [plan,field]; exact ih
  | record f ts =>
    rw [plan,field]
    have eq : (ts.map (fun t => some (field abi t))).filterMap id = ts.map (field abi) := by
      induction ts with
      | nil => rfl
      | cons x xs ih => simp only [List.map,List.filterMap,id,ih]
    simp [EmptyLayout.aggregate,eq]
  | nil | cons => trivial
  | _ => simp [plan,field,EmptyLayout.empty]

-- spec: trust.abi.values trust.layout types.zero-size
theorem value_bytes {u t} (valid : Permitted u t .value) : 0 < (field abi t).bytes := by
  generalize eq : Passing.value = pass at valid
  induction valid with
  | integer | boolean | float => rw [field]; apply abi.positive
  | unit => contradiction
  | alias _ ih => rw [field]; exact ih eq
  | @record ts _ ne _ ih =>
    rw [field]
    apply Nat.pos_of_ne_zero
    intro zero
    cases ts with
    | nil => contradiction
    | cons x xs =>
      exact Nat.ne_of_gt (ih x (.head _) rfl)
        ((EmptyLayout.aggregate_zero _).mp zero _ (.head _))

-- spec: trust.abi.type trust.abi.values trust.layout
def lower (u : Use) (t : Ty) : Except Unit Plan := do
  let _ ← admit u t
  return plan abi t

-- spec: trust.abi.type trust.abi.values trust.layout
theorem lowered (u : Use) (t : Ty) (out : Plan) :
    lower abi u t = .ok out ↔ (∃ p, Permitted u t p) ∧ out = plan abi t := by
  simp only [lower,← admitted]
  cases admit u t <;> simp [Bind.bind,Except.bind,pure,Except.pure,eq_comm]

-- spec: trust.abi.values trust.layout
def stage (u : Use) : Stage Ty Plan Unit :=
  Stage.ofDecision (lower abi u) (fun t out => (∃ p, Permitted u t p) ∧ out = plan abi t)
    (lowered abi u)

-- spec: trust.abi.type trust.layout mem.layout
theorem record (u : Use) (f : Flags) (ts : List Ty) (out : Plan) :
    lower abi u (.record f ts) = .ok out ↔
      f = ⟨true,true,true,true⟩ ∧ ts ≠ [] ∧
      (∀ t ∈ ts, admit .field t = .ok .value) ∧
      Ordered (alignmentOf (ts.map (field abi))) 0 (ts.map (field abi)) out := by
  rw [lowered,plan,← packed]
  simp only [← admitted,ForeignDeclaration.fields]
  constructor
  · rintro ⟨⟨_,ok,ne,all,_⟩,rfl⟩; exact ⟨ok,ne,all,rfl⟩
  · rintro ⟨ok,ne,all,rfl⟩; exact ⟨⟨_,ok,ne,all,rfl⟩,rfl⟩

-- spec: trust.abi.type trust.layout
theorem alias (u : Use) (t : Ty) :
    lower abi u (.alias t) = lower abi u t := by simp [lower,transparent,plan]

-- spec: trust.abi.values trust.layout types.zero-size
theorem payload (u : Use) (t : Ty) (out : Plan) (ok : lower abi u t = .ok out) :
    out.layout.bytes = 0 ↔ admit u t = .ok .void := by
  obtain ⟨⟨p,permitted⟩,rfl⟩ := (lowered ..).mp ok
  rw [sizes,(admitted ..).mpr permitted]
  cases p with
  | value => exact iff_of_false (Nat.ne_of_gt (value_bytes abi permitted)) (by intro h; cases h)
  | void =>
    clear ok
    generalize eq : Passing.void = pass at permitted
    suffices (field abi t).bytes = 0 by simp [this]
    induction permitted with
    | unit => rw [field]; rfl
    | alias _ ih => rw [field]; exact ih eq
    | _ => contradiction

end Reference.Validity.ForeignRecord
