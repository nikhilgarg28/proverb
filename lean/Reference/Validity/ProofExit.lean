import Reference.Validity.PartEvidence

/-! Result and scope of proof elimination, after coverage and resolution
of an ordinary match. For a let, one selected arm is given. The number
of remaining arms determines whether the let covers the declaration.
A witness ID is local even if the result is a proof. -/
namespace Reference.Validity.ProofExit

-- Use Nat's direct equality proof. The alternative via ordering uses choice.
attribute [local instance high] instLawfulBEq
open ArmParts PartUse PartEvidence

-- spec: logic.prop.match.proof logic.prop.match.let
inductive Form where
  | empty
  | ordinary (locals : List Nat)
  | binding (locals : List Nat) (otherArms : Nat)
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof
inductive Use where
  | returned | bound | inType
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof logic.prop.match.let
inductive Result where
  | proof | logicalValue | runtimeValue
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof logic.prop.match.let
structure Request where
  form : Form
  result : Result
  outside : List (Nat × Use) := []
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof logic.prop.match.let
inductive Mode where
  | unreachable | minor | projections
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof logic.prop.match.let
inductive Problem where
  | P0232 | escapes | uncovered
  deriving DecidableEq, Repr

-- spec: logic.prop.match.proof
def Scoped (r : Request) (ws : List Nat) :=
  ∀ use ∈ r.outside, use.1 ∉ ws

-- spec: logic.prop.match.proof logic.prop.match.let
def Allowed (r : Request) (m : Mode) : Prop :=
  match r.form with
  | .empty => m = .unreachable
  | .ordinary ws => m = .minor ∧ r.result = .proof ∧ Scoped r ws
  | .binding ws n => n = 0 ∧
    ((ws = [] ∧ m = .projections) ∨
     (ws ≠ [] ∧ m = .minor ∧ r.result = .proof ∧ Scoped r ws))

-- spec: logic.prop.match.proof logic.prop.match.let
def Reason (r : Request) (e : Problem) : Prop :=
  let denied := fun ws =>
    (r.result ≠ .proof ∧ e = .P0232) ∨
    (r.result = .proof ∧ ¬ Scoped r ws ∧ e = .escapes)
  match r.form with
  | .empty => False
  | .ordinary ws => denied ws
  | .binding ws n => (n ≠ 0 ∧ e = .uncovered) ∨ (n = 0 ∧ ws ≠ [] ∧ denied ws)

-- spec: logic.prop.match.proof logic.prop.match.let
def minor (r : Request) (ws : List Nat) : Except Problem Mode :=
  if r.result != .proof then .error .P0232
  else if r.outside.any (fun u => ws.contains u.1) then .error .escapes
  else .ok .minor

-- spec: logic.prop.match.proof logic.prop.match.let
def route (r : Request) : Except Problem Mode :=
  match r.form with
  | .empty => .ok .unreachable
  | .ordinary ws => minor r ws
  | .binding _ (_+1) => .error .uncovered
  | .binding [] 0 => .ok .projections
  | .binding ws 0 => minor r ws

-- spec: logic.prop.match.proof
theorem scope (r : Request) (ws : List Nat) :
    r.outside.any (fun u => ws.contains u.1) = false ↔ Scoped r ws := by
  simp [Scoped,List.any_eq_false]

-- spec: logic.prop.match.proof logic.prop.match.let
theorem permitted (r : Request) (ws : List Nat) (m : Mode) :
    minor r ws = .ok m ↔ m = .minor ∧ r.result = .proof ∧ Scoped r ws := by
  rw [minor,← scope]
  cases r.result <;> cases r.outside.any (fun u => ws.contains u.1) <;> simp <;> exact eq_comm

-- spec: logic.prop.match.proof logic.prop.match.let
theorem blocked (r : Request) (ws : List Nat) (e : Problem) :
    minor r ws = .error e ↔
    (r.result ≠ .proof ∧ e = .P0232) ∨
    (r.result = .proof ∧ ¬ Scoped r ws ∧ e = .escapes) := by
  rw [minor,← scope]
  cases r.result <;> cases r.outside.any (fun u => ws.contains u.1) <;> simp <;> exact eq_comm

-- spec: logic.prop.match.proof logic.prop.match.let
theorem routed (r : Request) (m : Mode) :
    route r = .ok m ↔ Allowed r m := by
  cases h : r.form with
  | empty => simp [route,Allowed,h,eq_comm]
  | ordinary => simp [route,Allowed,h,permitted]
  | binding ws n => cases n <;> cases ws <;> simp [route,Allowed,h,permitted] <;> exact eq_comm

-- spec: logic.prop.match.proof logic.prop.match.let
theorem refused (r : Request) (e : Problem) :
    route r = .error e ↔ Reason r e := by
  cases h : r.form with
  | empty => simp [route,Reason,h]
  | ordinary => simp [route,Reason,h,blocked]
  | binding ws n => cases n <;> cases ws <;> simp [route,Reason,h,blocked] <;> exact eq_comm

-- spec: logic.prop.match.proof logic.prop.match.let
def stage : Stage Request Mode Problem :=
  ⟨Allowed,Reason,route,routed,refused⟩

-- spec: logic.prop.match.proof
theorem impossible (r : Result) (arm : Fin 0 → Prop) (goal : Prop) :
    route ⟨.empty,r,[]⟩ = .ok .unreachable ∧
    ((∃ i, arm i) → goal) ∧ (False → goal) := by
  exact ⟨rfl,fun ⟨i,_⟩ => Fin.elim0 i,False.elim⟩

-- spec: logic.prop.match.proof
theorem indistinguishable {P : Prop} {α : Sort u} (f : P → α) (a b : P) : f a = f b := rfl

-- spec: logic.prop.match.proof
def Among (n : Nat) (xs : List Nat) := ∃ i : Nat, xs[i]? = some n

-- spec: logic.prop.match.proof
theorem cannot_extract :
    ¬ ∃ pick : Among 5 [5,5] → Nat,
       ∀ (i : Nat) (h : [5,5][i]? = some 5), pick ⟨i,h⟩ = i := by
  rintro ⟨pick,eq⟩
  have zero := eq 0 rfl
  have one := eq 1 rfl
  exact Nat.zero_ne_one (zero.symm.trans ((indistinguishable pick _ _).trans one))

/-- The output explicitly separates all available facts, the names
of individual proofs, and the witnesses local to a minor premise. -/
-- spec: logic.prop.match.let logic.prop.match.parts
structure Scope where
  facts : List Part
  names : List (Nat × List Part)
  witnesses : List Nat
  mode : Mode
  deriving DecidableEq, Repr

-- spec: logic.prop.match.let logic.prop.match.parts
def named (plan : Plan (Option Nat)) :=
  plan.filterMap fun (n,ps) => n.map fun x => (x,ps)

-- spec: logic.prop.match.let logic.prop.match.parts
theorem lookup (plan : Plan (Option Nat)) (key : Nat) (ps : List Part) :
    (key,ps) ∈ named plan ↔ (some key,ps) ∈ plan := by
  induction plan with
  | nil => simp [named]
  | cons slot _ ih =>
    rcases slot with ⟨_|n,target⟩ <;> simp_all [named]

-- spec: logic.prop.match.let logic.prop.match.parts
def bind (ps : List Part) (ws : List Nat) (others : Nat) (result : Result)
    (pat : Pattern) : Except (Sum PartUse.Error Problem) Scope :=
  match assign ps pat with
  | .error e => .error (.inl e)
  | .ok plan =>
    match route ⟨.binding ws others,result,[]⟩ with
    | .error e => .error (.inr e)
    | .ok m => .ok ⟨ps,named plan,ws,m⟩

-- spec: logic.prop.match.let logic.prop.match.parts
theorem bound (ps : List Part) (ws : List Nat) (others : Nat) (result : Result)
    (pat : Pattern) (out : Scope) :
    bind ps ws others result pat = .ok out ↔
      ∃ plan m, Aligned ps pat plan ∧ Allowed ⟨.binding ws others,result,[]⟩ m ∧
        out = ⟨ps,named plan,ws,m⟩ := by
  simp only [bind,← assigned,← routed]
  cases assign ps pat with
  | error => simp
  | ok plan => cases route ⟨.binding ws others,result,[]⟩ <;> simp [eq_comm]

-- spec: logic.prop.match.let logic.prop.match.parts
def bindingStage (ps : List Part) (ws : List Nat) (others : Nat) (result : Result) :
    Stage Pattern Scope (Sum PartUse.Error Problem) where
  valid pat out := ∃ plan m, Aligned ps pat plan ∧ Allowed ⟨.binding ws others,result,[]⟩ m ∧
    out = ⟨ps,named plan,ws,m⟩
  rejects pat
    | .inl e => WrongCount ps pat e
    | .inr e => (∃ plan, Aligned ps pat plan) ∧ Reason ⟨.binding ws others,result,[]⟩ e
  check := bind ps ws others result
  accepts := bound ps ws others result
  errors pat err := by
    cases err <;> simp only [bind,← wrong,← assigned,← refused]
    all_goals cases assign ps pat <;> cases route ⟨.binding ws others,result,[]⟩ <;> simp

-- spec: logic.prop.match.let logic.prop.match.parts
theorem projection (ps : List Part) (plan : Plan (Option Nat)) (pat : Pattern)
    (ok : Aligned ps pat plan) (result : Result) :
    bind ps [] 0 result pat = .ok ⟨ps,named plan,[],.projections⟩ := by
  rw [bind,(assigned ..).mpr ok]
  rfl

-- spec: logic.prop.match.let logic.prop.match.proof
theorem erased {ps : List Part} (t : Family ps) {α : Type}
    (body : Holds t → α) (a b : Holds t) : body a = body b :=
  indistinguishable body a b

-- spec: logic.prop.match.let logic.prop.match.parts
theorem facts {ps : List Part} (t : Family ps) (h : Holds t)
    (x y : Option Nat) (xs : List (Option Nat)) (plan : Plan (Option Nat))
    (ok : Aligned ps (.many x y xs) plan) (result : Result) :
    bind ps [] 0 result (.many x y xs) = .ok ⟨ps,named plan,[],.projections⟩ ∧
    PerSlot t plan := ⟨projection _ _ _ ok _,slots _ _ h ok.2⟩

end Reference.Validity.ProofExit
