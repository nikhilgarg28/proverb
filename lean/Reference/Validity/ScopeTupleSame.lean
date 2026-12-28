import Reference.Validity.ScopeTupleLaw

/-! The only member, after resolving Self. Inputs to the call are places of
this Self available now, or an operand of the wrong mode. The resulting
ordinary call retains both places even when they coincide. Its proof type
refers to their snapshots. The proof is available only on return. -/
namespace Reference.Validity.ScopeTupleSame
open ScopeTupleLaw (Env Ty Has inferLaw inferred)

-- spec: perm.fungible perm.fungible.held
inductive Context where
  | ordinary | erased | logic
  deriving DecidableEq

-- spec: perm.fungible perm.fungible.held
inductive Formal where
  | sharedSelf | mutSelf | ownSelf | snapshot | other
  deriving DecidableEq

-- spec: perm.fungible perm.fungible.held
structure Member where
  nameIsSame : Bool
  kind : Context
  inputs : List Formal
  provesSnapshotEquality : Bool
  deriving DecidableEq

-- spec: perm.fungible perm.fungible.held
def signature : List Member := [⟨true,.ordinary,[.sharedSelf,.sharedSelf],true⟩]

-- spec: perm.fungible perm.fungible.held
inductive Implements : List Member → Prop where
  | same : Implements [⟨true,.ordinary,[.sharedSelf,.sharedSelf],true⟩]

-- spec: perm.fungible perm.fungible.held
def declare (members : List Member) : Except Unit (List Member) :=
  if members = signature then .ok members else .error ()

-- spec: perm.fungible perm.fungible.held
theorem declared (ms out : List Member) :
    declare ms = .ok out ↔ Implements ms ∧ ms = out := by
  rw [declare,guard_success,Except.ok.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨.same,rfl⟩
  · rintro ⟨h,rfl⟩; cases h; exact ⟨rfl,rfl⟩

-- spec: perm.fungible perm.fungible.held
def declaration := Stage.ofDecision declare (fun ms out => Implements ms ∧ ms = out) declared

-- spec: perm.fungible perm.fungible.held
inductive Arg where
  | shared (id : Nat)
  | owned (id : Nat)
  | snapshot (id : Nat)
  | other

-- spec: perm.fungible perm.fungible.held
structure Request where
  caller : Context
  args : List Arg

-- spec: perm.fungible perm.fungible.held
inductive Code where
  | same (left right : Nat)

variable (env : Env) (t : Ty)

-- spec: perm.fungible perm.fungible.held
inductive Valid : Request → Code → Prop where
  | apply : Has env t →
      Valid ⟨.ordinary,[.shared a,.shared b]⟩ (.same a b)

-- spec: perm.fungible perm.fungible.held
def call : Request → Except Unit Code
  | ⟨.ordinary,[.shared a,.shared b]⟩ =>
    if inferLaw env t then .ok (.same a b) else .error ()
  | _ => .error ()

-- spec: perm.fungible perm.fungible.held
theorem called (req : Request) (out : Code) : call env t req = .ok out ↔ Valid env t req out := by
  constructor
  · unfold call
    split
    · rw [guard_success,inferred,Except.ok.injEq]
      rintro ⟨has,rfl⟩
      exact .apply has
    · intro h; cases h
  · intro h; cases h with
    | apply has => rw [call,ite_eq_left ((inferred ..).mpr has)]

-- spec: perm.fungible perm.fungible.held
def stage := Stage.ofDecision (call env t) (Valid env t) (called env t)

-- spec: perm.fungible perm.fungible.builtin perm.fungible.held
theorem same_place (a : Nat) (h : Has env t) :
    (stage env t).check ⟨.ordinary,[.shared a,.shared a]⟩ = .ok (.same a a) :=
  (Stage.accepts ..).mpr (.apply h)

-- spec: perm.fungible perm.fungible.builtin perm.fungible.held
theorem unit (a b n : Nat) (bound : env.bound n = true) :
    let req : Request := ⟨.ordinary,[.shared a,.shared b]⟩
    (stage env (.tuple [])).check req = .ok (.same a b) ∧
    (stage env (.atom (.parameter n))).check req = .ok (.same a b) :=
  ⟨(Stage.accepts ..).mpr (.apply (.tuple (fun _ m => by cases m))),
    (Stage.accepts ..).mpr (.apply (.parameter bound))⟩

-- spec: perm.fungible perm.fungible.builtin perm.fungible.held
theorem by_value (a b : Nat) :
    (stage env (.tuple [])).check ⟨.ordinary,[.owned a,.shared b]⟩ = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩; cases h

-- spec: perm.fungible perm.fungible.held
theorem by_snapshot (a : Nat) :
    (stage env t).check ⟨.ordinary,[.shared a,.snapshot a]⟩ = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩; cases h

-- spec: perm.fungible perm.fungible.held
theorem wrong_member :
    declaration.check [⟨true,.ordinary,[.snapshot,.sharedSelf],true⟩] = .error () := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; cases h

-- spec: perm.fungible perm.fungible.held
theorem unavailable (ctx : Context) (h : ctx ≠ .ordinary) (args : List Arg) :
    (stage env t).check ⟨ctx,args⟩ = .error () := by
  rw [Stage.errors]; rintro ⟨_,v⟩; cases v; exact h rfl

end Reference.Validity.ScopeTupleSame
