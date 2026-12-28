import Reference.Validity.DropSignature
import Reference.Validity.WrittenEnd

/-! Resolution has distinguished a direct reference to Drop::drop
from std::mem::drop. The latter has one by-value argument. Its empty
body ends that argument through the ordinary dictionary call. Return
the exact associated result type alongside the new permission state.
The dictionary key retains the full specialized signature. -/
namespace Reference.Validity.DropHelper
open PermissionType DropSignature DropUse DropBound DropStatus

-- spec: values.drop.contract
inductive Target where
  | method | helper

-- spec: values.drop.contract values.drop.param
def bound : Bound := ⟨true,.method⟩

-- spec: values.drop.contract values.drop.param
def summary (m : Members) := PermissionParts.contract m.needs m.needsMut m.gives

-- spec: values.drop.contract
def interface (self : EquationPattern.Expr) (m : Members) :=
  signature .byValue self m

-- spec: values.drop.contract
theorem borrows (self : EquationPattern.Expr) (m : Members) :
    (interface self m).header = header .byValue ∧
    (interface self m).header ≠ header .mutable ∧
    SignatureView.view (interface self m).fields =
      SignatureView.view (signature .mutable self m).fields :=
  ⟨rfl,(by intro h; cases h),rfl⟩

-- spec: values.drop.contract
structure Result (V S : Type) where
  method : Members
  drop : CoreDrop.Result V S
  gives : Ty

variable {V S : Type}
variable (invoke : CoreDrop.Invoke V S) (s : S) (key : Nat) (v : V)

-- spec: values.drop.contract values.drop.param
def call : Target → Option Members → Except Unit (Result V S)
  | .helper,some m =>
    match (DropUse.pipeline invoke s v key bound (.lose .exit)).check (some (summary m)) with
    | .ok (.ended _ o) => .ok ⟨m,o,m.gives⟩
    | _ => .error ()
  | _,_ => .error ()

-- spec: values.drop.contract values.drop.call
inductive Allowed : Target → Option Members → Result V S → Prop where
  | release : (invoke (.dictionary key (summary m)) v).valid s t →
      Allowed .helper (some m) ⟨m,⟨.dictionary key (summary m),v,.moved,t⟩,m.gives⟩

-- spec: values.drop.contract values.drop.param values.drop.call
theorem called (what : Target) (methods : Option Members) (o : Result V S) :
    call invoke s key v what methods = .ok o ↔ Allowed invoke s key v what methods o := by
  constructor
  · cases what with
    | method => intro h; cases h
    | helper =>
      cases methods with
      | none => intro h; cases h
      | some m =>
        rw [call]
        cases h : (DropUse.pipeline invoke s v key bound (.lose .exit)).check (some (summary m)) with
        | error => intro e; cases e
        | ok out =>
          obtain ⟨_,use⟩ := (composed ..).mp h
          unfold bound at use
          cases use with
          | drop dict ok =>
            cases dict with
            | marked _ eq => cases eq; intro e; cases e; exact .release ok
  · intro h
    cases h with
    | @release m t ok =>
      have done : (DropUse.pipeline invoke s v key bound (.lose .exit)).check (some (summary m)) =
          .ok (.ended .exit ⟨.dictionary key (summary m),v,.moved,t⟩) :=
        (composed ..).mpr ⟨(bounded ..).mpr ⟨_,rfl⟩,.drop (.marked (by decide) rfl) ok⟩
      rw [call,done]

-- spec: values.drop.contract
def stage (what : Target) : Stage (Option Members) (Result V S) Unit :=
  Stage.ofDecision (call invoke s key v what) (Allowed invoke s key v what)
    (called invoke s key v what)

-- spec: values.drop.contract
theorem by_name (m : Option Members) :
    call invoke s key v .method m = .error () := rfl

-- spec: values.drop.contract values.drop.param values.drop.call
theorem forwards (m : Members) (out : Result V S) :
    call invoke s key v .helper (some m) = .ok out ↔
    ∃ t, (invoke (.dictionary key (summary m)) v).valid s t ∧
      out = ⟨m,⟨.dictionary key (summary m),v,.moved,t⟩,m.gives⟩ := by
  rw [called]
  exact ⟨by intro h; cases h; exact ⟨_,by assumption,rfl⟩,
    by rintro ⟨_,ok,rfl⟩; exact .release ok⟩

-- spec: values.drop.contract values.drop.param
theorem absent : call invoke s key v .helper none = .error () ∧
    ¬ Admits bound none := by
  exact ⟨rfl,by rw [bound,bounded]; simp⟩

end Reference.Validity.DropHelper
