import Reference.Validity.ForeignRecord
import Reference.Validity.PointerABI

/-! A representation judgment for a fixed target. The inputs for
imports are the explicit representations from successful header checks.
The primitive table and ordinary layouts are selected separately.
A pointer option is fixed by the target C pointer representation. -/
namespace Reference.Validity.TargetLayout
open RecordLayout ForeignValue ArrayLayout

-- spec: trust.layout mem.layout
inductive Authority where
  | c | implementation | header | primitive
  deriving DecidableEq

-- spec: trust.layout mem.layout
structure Representation where
  authority : Authority
  plan : Plan

-- spec: trust.layout mem.layout
inductive Request where
  | external (ty : Ty)
  | ordinary (implementation : Plan)
  | imported (checked : Plan)
  | fixed (specified : Plan)
  | nullable (pointee : Nat)

variable (abi : ForeignRecord.ABI) (pointer : PointerABI.Target)

-- spec: trust.layout mem.layout
def choose : Request → Except Unit Representation
  | .external t => (fun p => ⟨.c,p⟩) <$> ForeignRecord.lower abi .field t
  | .ordinary p => .ok ⟨.implementation,p⟩
  | .imported p => .ok ⟨.header,p⟩
  | .fixed p => .ok ⟨.primitive,p⟩
  | .nullable t => .ok ⟨.c,⟨[],PointerABI.layout pointer t true⟩⟩

-- spec: trust.layout mem.layout
def Required (q : Request) (r : Representation) : Prop :=
  match q with
  | .external t => Permitted .field t .value ∧ r = ⟨.c,ForeignRecord.plan abi t⟩
  | .ordinary p => r = ⟨.implementation,p⟩
  | .imported p => r = ⟨.header,p⟩
  | .fixed p => r = ⟨.primitive,p⟩
  | .nullable _ => r = ⟨.c,⟨[],⟨pointer.bytes,pointer.align⟩⟩⟩

-- spec: trust.abi.values trust.layout
theorem field_value (t : Ty) (p : Passing) (h : Permitted .field t p) : p = .value := by
  generalize eq : Use.field = u at h
  induction h with
  | alias _ ih => exact ih eq
  | unit => contradiction
  | _ => rfl

-- spec: trust.layout mem.layout
theorem chosen (q : Request) (r : Representation) :
    choose abi pointer q = .ok r ↔ Required abi pointer q r := by
  cases q with
  | external t =>
    have iff : (∃ p, Permitted .field t p) ↔ Permitted .field t .value :=
      ⟨by rintro ⟨p,h⟩; exact field_value t p h ▸ h,fun h => ⟨_,h⟩⟩
    have ex (out : Plan) : ForeignRecord.lower abi .field t = .ok out ↔
        Permitted .field t .value ∧ out = ForeignRecord.plan abi t := by
      rw [ForeignRecord.lowered,iff]
    simp only [choose,Required]
    cases h : ForeignRecord.lower abi .field t with
    | error =>
      have no : ¬ Permitted .field t .value := by
        intro ok
        have yes := (ex _).mpr ⟨ok,rfl⟩
        rw [h] at yes
        contradiction
      simp [no,Functor.map,Except.map]
    | ok p =>
      obtain ⟨ok,rfl⟩ := (ex p).mp h
      simp [ok,Functor.map,Except.map,eq_comm]
  | _ => simp [choose,Required,PointerABI.layout,eq_comm]

-- spec: trust.layout mem.layout
def stage : Stage Request Representation Unit :=
  Stage.ofDecision (choose abi pointer) (Required abi pointer) (chosen abi pointer)

-- spec: trust.layout types.ptr mem.layout
theorem option {w : PointerSpace.Placement} (t : Nat) (q : Option (PointerSpace.Ptr w))
    (x : PointerABI.Image pointer) (ok : PointerABI.encode pointer q = .ok x) :
    choose abi pointer (.nullable t) = .ok ⟨.c,⟨[],PointerABI.layout pointer t false⟩⟩ ∧
    (x.val = 0 ↔ q = none) ∧ x.val = (PointerSpace.bits q).val := by
  refine ⟨rfl,(PointerABI.nullable pointer q x ok).1,?_⟩
  have h := (PointerABI.encoded ..).mp ok
  cases q with
  | none => exact h
  | some => exact h.1

-- spec: trust.layout mem.layout types.struct
theorem ordinary (p : Plan) :
    choose abi pointer (.ordinary p) = .ok ⟨.implementation,p⟩ ∧
      ∀ c, choose abi pointer (.ordinary p) ≠ .ok ⟨.c,c⟩ :=
  ⟨rfl,fun _ h => nomatch h⟩

-- spec: trust.layout mem.layout
def observe : Stage Representation Layout Empty where
  check r := .ok r.plan.layout
  valid r l := r.plan.layout.bytes = l.bytes ∧ r.plan.layout.align = l.align
  rejects _ _ := False
  accepts r l := by rw [Except.ok.injEq]; cases l; cases r.plan.layout <;> simp
  errors _ e := nomatch e

-- spec: trust.layout mem.layout
def pipeline := (stage abi pointer).thenDo observe

-- spec: trust.layout mem.layout
theorem constants (q : Request) (l : Layout) :
    (pipeline abi pointer).check q = .ok l ↔
      ∃ r, Required abi pointer q r ∧ r.plan.layout.bytes = l.bytes ∧
        r.plan.layout.align = l.align := Stage.accepts ..

-- spec: mem.layout trust.layout
theorem fixed {I : Type} (resolve : I → Request) (t : I) (a b : Layout)
    (left : (pipeline abi pointer).valid (resolve t) a)
    (right : (pipeline abi pointer).valid (resolve t) b) :
    a.bytes = b.bytes ∧ a.align = b.align := by
  cases (pipeline abi pointer).unique left right
  exact ⟨rfl,rfl⟩

end Reference.Validity.TargetLayout
