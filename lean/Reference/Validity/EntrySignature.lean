import Reference.Validity.EntryRequirements

/-! The contract part of foreign eligibility on fully expanded value types. Product nodes group fields in declaration order. Visibility never truncates a subtree. Conservative C layout is the independent premise of trust.abi.values. -/
namespace Reference.Validity.EntrySignature
open EntryRequirements RootKind

-- spec: trust.abi.definition
inductive Shape where
  | data (id : Nat)
  | logical
  | field (isPrivate : Bool) (child : Shape)
  | pair (left right : Shape)

-- spec: trust.abi.definition
inductive Plain : Shape → Prop where
  | data : Plain (.data n)
  | field : Plain v → Plain (.field visibility v)
  | pair : Plain x → Plain y → Plain (.pair x y)

-- spec: trust.abi.definition
def plain : Shape → Bool
  | .data _ => true
  | .logical => false
  | .field _ x => plain x
  | .pair x y => plain x && plain y

-- spec: trust.abi.definition
theorem classified (s : Shape) : plain s = true ↔ Plain s := by
  induction s with
  | data => exact ⟨fun _ => .data,fun _ => rfl⟩
  | logical => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | field _ _ ih =>
    exact ⟨fun h => .field (ih.mp h),fun h => by cases h; exact ih.mpr ‹_›⟩
  | pair _ _ l r =>
    rw [plain,Bool.and_eq_true,l,r]
    exact ⟨fun h => .pair h.1 h.2, fun h => by cases h; constructor <;> assumption⟩

-- spec: trust.abi.definition
inductive Give where
  | proposition (id : Nat)
  | permission | other | elision

-- spec: trust.abi.definition
def fact : Give → Option Nat
  | .proposition n => some n
  | _ => none

-- spec: trust.abi.definition
structure Parameter where
  mode : Mode
  shape : Shape

-- spec: trust.abi.definition
structure Decl where
  extras : List Nat
  header : Header
  inputs : List Parameter
  result : Shape
  gives : List Give

-- spec: trust.abi.definition
structure Interface where
  required : List Kind
  facts : List Nat

-- spec: trust.abi.definition
def Valid (d : Decl) (o : Interface) :=
  d.extras = [] ∧ (∀ x ∈ d.inputs, x.mode = .take ∧ Plain x.shape) ∧
  Plain d.result ∧ d.gives = o.facts.map Give.proposition ∧
  EntryRequirements.Valid d.header o.required

-- spec: trust.abi.definition
def check (d : Decl) : Except Unit Interface := do
  let ks ← EntryRequirements.stage.check d.header
  let facts := d.gives.filterMap fact
  if d.extras.isEmpty && d.inputs.all (fun x => decide (x.mode = .take) && plain x.shape)
      && plain d.result && d.gives.all (fun g => (fact g).isSome)
  then .ok ⟨ks,facts⟩ else .error ()

-- spec: trust.abi.definition
theorem projects (xs : List Give) (ys : List Nat) :
    (xs.all (fun g => (fact g).isSome) = true ∧ xs.filterMap fact = ys) ↔
      xs = ys.map Give.proposition := by
  constructor
  · rintro ⟨ok,rfl⟩
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨a,b⟩ := ok
      cases x <;> try cases a
      exact congrArg (List.cons _) (ih b)
  · rintro rfl
    induction ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons n ys ih =>
      exact ⟨ih.1,congrArg (List.cons n) ih.2⟩

-- spec: trust.abi.definition
theorem checked (d : Decl) (o : Interface) : check d = .ok o ↔ Valid d o := by
  cases o
  simp only [check,bind_ok,Stage.accepts,guard_success,Except.ok.injEq,Interface.mk.injEq,
    Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true (p := fun x : Parameter =>
      decide (x.mode = .take) && plain x.shape),decide_eq_true_eq,classified,Valid]
  constructor
  · rintro ⟨ks,h,⟨⟨⟨x,y⟩,z⟩,a⟩,rfl,b⟩
    exact ⟨x,y,z,(projects ..).mp ⟨a,b⟩,h⟩
  · rintro ⟨x,y,z,f,h⟩
    obtain ⟨a,b⟩ := (projects ..).mpr f
    exact ⟨_,h,⟨⟨⟨x,y⟩,z⟩,a⟩,rfl,b⟩

-- spec: trust.abi.definition
def stage := Stage.ofDecision check Valid checked

-- spec: trust.abi.definition
theorem private_field (ok : Valid d o) (m : arg ∈ d.inputs)
    (nested : arg.shape = .field true s) : Plain s := by
  have h := (ok.2.1 _ m).2
  rw [nested] at h
  cases h; assumption

-- spec: trust.abi.definition
theorem no_elision (ok : Valid d o) :
    Item.elision ∉ d.header.needs ∧ Give.elision ∉ d.gives := by
  constructor
  · exact fun m => by cases ok.2.2.2.2.1 _ m
  · rw [ok.2.2.2.1]; simp

-- spec: fn.entry.roots trust.abi.definition
theorem boundary (ok : Valid d o) (k : Kind) :
    k ∈ o.required ↔ Item.root .take k ∈ d.header.needs :=
  exact_roots ok.2.2.2.2 k

end Reference.Validity.EntrySignature
