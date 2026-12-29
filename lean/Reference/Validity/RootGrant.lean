import Reference.Validity.RootKind
import Reference.Validity.SealValue
import Reference.Validity.RootEffects

/-! The std entry receives an authorized list from the separate boundary policy. At this point the resolved kind is nullary, the seal has unit type and the derived Phantom representation carries no runtime payload. Check the private construction also at Core. The policy that determines the grant list is external to this judgment. -/
namespace Reference.Validity.RootGrant
open OpeningAccess RootKind RootDuplicate

-- spec: perm.root
inductive Form where
  | root (k : Kind) (parameters : List Nat)
  | unrelated

-- spec: perm.root
structure Descriptor where
  key : Kind
  layout : SealLayout.Schema
  phantom : Bool
  copy : Bool

-- spec: perm.root
def describe (h : Home) : Form → Except Unit Descriptor
  | .root k [] => .ok ⟨k,schema h,true,false⟩
  | _ => .error ()

-- spec: perm.root
def Describes (h : Home) (f : Form) (o : Descriptor) :=
  f = .root o.key [] ∧ o.layout = schema h ∧ o.phantom = true ∧ o.copy = false

-- spec: perm.root
theorem described (h : Home) (f : Form) (o : Descriptor) :
    describe h f = .ok o ↔ Describes h f o := by
  cases o
  cases f with
  | unrelated => simp [describe,Describes]
  | root k params =>
    cases params <;> simp [describe,Describes,eq_comm]

-- spec: perm.root
def declaration (h : Home) := Stage.ofDecision (describe h) (Describes h) (described h)

-- spec: perm.root perm.struct
theorem empty (h : Home) (k : Kind) (unitValue : Nat) :
    (declaration h).check (.root k []) = .ok ⟨k,schema h,true,false⟩ ∧
    (SealValue.stage (schema h)).check ⟨[],[unitValue]⟩ = .ok ⟨[],[],false⟩ :=
  ⟨rfl,rfl⟩

variable (h : Home) (granted : List Kind)

-- spec: perm.root
structure Request where
  site : SealDefault.Location
  kinds : List Kind

-- spec: perm.root
def Valid (r : Request) (s : Store) :=
  Descendant h r.site.home ∧ r.kinds = granted ∧ s = granted.map Token.root

-- spec: perm.root
def issue (r : Request) : Except Unit Store := do
  let _ ← (SealBoundary.core (schema h)).check ⟨r.site.home,.build⟩
  if r.kinds = granted then .ok (r.kinds.map Token.root) else .error ()

-- spec: perm.root perm.struct
theorem issued (r : Request) (s : Store) : issue h granted r = .ok s ↔ Valid h granted r s := by
  simp only [issue,bind_ok,Stage.accepts,guard_success,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨a,g,eq,out⟩
    exact ⟨((SealAgreement.core_iff (RootKind.barrier h) _ a).mp g).1 trivial,
      eq,by rw [← eq]; exact out.symm⟩
  · rintro ⟨inside,eq,rfl⟩
    exact ⟨.build,(SealAgreement.core_iff (RootKind.barrier h) _ _).mpr
      ⟨fun _ => inside,rfl⟩,eq,by rw [eq]⟩

-- spec: perm.root
def stage := Stage.ofDecision (issue h granted) (Valid h granted) (issued h granted)

-- spec: perm.root
theorem once (r : Request) (s : Store) (ok : Valid h granted r s) (i : Nat) :
    s[i]? = granted[i]?.map Token.root := by rw [ok.2.2,List.getElem?_map]

-- spec: perm.root perm.root.duplicate
theorem origin (r : Request) (s t : Store) (ok : Valid h granted r s)
    (actions : Steps RootEffects.Operation s t) (k : Kind) :
    Token.root k ∈ t ↔ k ∈ granted := by
  rw [(RootEffects.histories actions).2,ok.2.2]
  simp

-- spec: perm.root
theorem extra (r : Request) (ne : r.kinds ≠ granted) :
    (stage h granted).check r = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,eq,_⟩ => ne eq

end Reference.Validity.RootGrant
