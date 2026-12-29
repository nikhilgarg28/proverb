import Reference.Validity.OpeningScope

/-! One written application at its declaration. The resolver supplies
a unique checked body when available. Its ordinary application test is
indexed by the earlier bindings and instantiated arguments. The test
includes argument typing, bounds and all obligations of the call. -/
namespace Reference.Validity.SignatureCall
open OpeningAccess OpeningRecord OpeningScope EquationPattern

-- spec: logic.unfold.signature
inductive Owner where
  | free
  | traitMember
  | implementation (receiver : Receiver)
  | restated (receiver : Receiver)

-- spec: logic.unfold.signature
def receiver : Owner → Option Receiver
  | .free | .traitMember => none
  | .implementation r | .restated r => some r

-- spec: logic.unfold.signature
inductive Position where
  | parameter (key : Nat)
  | proofParameter (key : Nat)
  | need (key : Nat)
  | output (key : Nat)
  | gives
  | logicalResult
  deriving DecidableEq

-- spec: logic.unfold.signature
structure Binding where
  position : Position
  type : Expr
  deriving DecidableEq

-- spec: logic.unfold.signature logic.unfold.application
structure Frame where
  home : Home
  owner : Owner
  policy : VisibleOpening.Policy
  earlier : List Binding

-- spec: logic.unfold.signature logic.unfold.application
def scope (f : Frame) : OpeningScope.Scope := ⟨⟨f.home,receiver f.owner⟩,f.policy,[]⟩

-- spec: logic.unfold.signature logic.unfold.application
structure Supply where
  origin : Target
  body : NameGrant.Body
  application : List Binding → Args body.arity → Bool

-- spec: logic.unfold.signature logic.unfold.application
structure Site where
  location : Nat
  id : Nat
  reachable : Bool
  supply : Option Supply

-- spec: logic.unfold.signature logic.unfold.application
def request (f : Frame) (k : Nat) (b : Supply) (a : Args b.body.arity) : Request :=
  ⟨k,b.origin,b.body,⟨b.application f.earlier,fun _ => false,fun _ => false⟩,a⟩

-- spec: logic.unfold.signature logic.unfold.application
def openAt (f : Frame) (s : Site) (e : Expr) : Option Receipt :=
  s.supply.bind fun b =>
  if canWrite (scope f) ⟨.helper,s.id,s.reachable⟩ then
    (solve (head b.body.arity s.id) e).bind fun a =>
    (issue (scope f).caller (request f s.id b a)).toOption
  else none

-- spec: logic.unfold.signature logic.unfold.application
def Valid (f : Frame) (s : Site) (e : Expr) (o : Receipt) :=
  s.reachable = true ∧ OpeningAudience.Admits (f.policy (.name s.id)) f.home ∧
    ∃ b, s.supply = some b ∧ ∃ a : Args b.body.arity,
      fill a (head b.body.arity s.id) = e ∧ b.application f.earlier a = true ∧
      Allowed ⟨f.home,receiver f.owner⟩ b.origin ∧
      o = ⟨s.id,b.body.version,⟨e,fill a b.body.rhs⟩⟩

-- spec: logic.unfold.signature logic.unfold.application
theorem issued (f : Frame) (s : Site) (b : Supply) (a : Args b.body.arity) (o : Receipt) :
    (issue (scope f).caller (request f s.id b a)).toOption = some o ↔
      b.application f.earlier a = true ∧ Allowed ⟨f.home,receiver f.owner⟩ b.origin ∧
      o = ⟨s.id,b.body.version,⟨fill a (head b.body.arity s.id),fill a b.body.rhs⟩⟩ := by
  have ok (x : Except Unit Receipt) : x.toOption = some o ↔ x = .ok o := by
    cases x <;> simp [Except.toOption]
  rw [ok,recorded]
  rcases o with ⟨k,v,l,r⟩
  simp [OpeningRecord.Valid,scope,request]

-- spec: logic.unfold.signature logic.unfold.application
theorem opened (f : Frame) (s : Site) (e : Expr) (o : Receipt) :
    openAt f s e = some o ↔ Valid f s e o := by
  have access : canWrite (scope f) ⟨.helper,s.id,s.reachable⟩ = true ↔
      s.reachable = true ∧ OpeningAudience.Admits (f.policy (.name s.id)) f.home :=
    written ..
  rw [openAt,Option.bind_eq_some_iff,Valid]
  constructor
  · rintro ⟨b,mem,yes⟩
    split at yes
    · next h =>
      obtain ⟨path,vis⟩ := access.mp h
      obtain ⟨a,matchEq,ok⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨_,rfl⟩ := (solved ..).mp matchEq
      exact ⟨path,vis,b,mem,a,rfl,(issued ..).mp ok⟩
    · contradiction
  · rintro ⟨path,vis,b,mem,a,rfl,ok⟩
    refine ⟨b,mem,?_⟩
    rw [ite_eq_left (access.mpr ⟨path,vis⟩)]
    exact Option.bind_eq_some_iff.mpr ⟨a,(solved ..).mpr ⟨full _,rfl⟩,(issued ..).mpr ok⟩

-- spec: logic.unfold.signature
theorem abstract_member (f : Frame) (s : Site) (e : Expr) (b : Supply)
    (abstractOwner : f.owner = .traitMember) (body : s.supply = some b)
    (r : Receiver) (member : b.origin.owner = .member r) :
    openAt f s e = none := by
  cases h : openAt f s e with
  | none => rfl
  | some o =>
    obtain ⟨_,_,d,eq,_,_,_,allowed,_⟩ := (opened ..).mp h
    cases Option.some.inj (body.symm.trans eq)
    rw [abstractOwner] at allowed
    have yes := (OpeningAccess.allowed ..).mpr allowed
    rw [receiver,no_context f.home b.origin r member] at yes
    contradiction

-- spec: logic.unfold.signature logic.unfold.application
theorem application (f : Frame) (s : Site) (e : Expr) (o : Receipt)
    (ok : openAt f s e = some o) : o.equation.left = e ∧ o.id = s.id := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (opened ..).mp ok
  exact ⟨rfl,rfl⟩

-- spec: logic.unfold.signature
theorem contexts (r : Receiver) :
    receiver .free = none ∧ receiver .traitMember = none ∧
    receiver (.implementation r) = some r ∧ receiver (.restated r) = some r :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.SignatureCall
