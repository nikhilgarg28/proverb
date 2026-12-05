/-! Evidence from ordered match tests. The scrutinee is captured once.
A successful pattern supplies its payload to the guard. The guard returns
both its observed Boolean and the state in which evaluation continues.
A failed guard does not imply failure of the pattern. -/
namespace Proverb.OrderedMatch

structure Arm (Value Payload State : Type) where
  pattern : Value → Option Payload
  guard : Payload → State → Bool × State

inductive Attempt (Payload : Type) where
  | missed
  | guarded (payload : Payload) (passed : Bool)
  deriving DecidableEq

def Arm.test (arm : Arm V P S) (value : V) (state : S) : Attempt P × S :=
  match arm.pattern value with
  | none => (.missed, state)
  | some payload =>
    let (passed, after) := arm.guard payload state
    (.guarded payload passed, after)

def Attempt.selected : Attempt P → Bool
  | .missed => false
  | .guarded _ passed => passed

/-- Evidence is indexed by the exact arms, captured scrutinee and input
state. A later arm carries the failures of each earlier test at its own
input state; only its post-test state is passed to the tail. -/
inductive Selection (v : V) : List (Arm V P S) → S → Type where
  | exhausted : Selection v [] state
  | hit (payload : P) (after : S)
      (evidence : arm.test v state = (.guarded payload true, after)) :
      Selection v (arm :: rest) state
  | skip (observed : Attempt P) (after : S)
      (evidence : arm.test v state = (observed, after))
      (failed : observed.selected = false) (tail : Selection v rest after) :
      Selection v (arm :: rest) state

def select (v : V) (arms : List (Arm V P S)) (state : S) : Selection v arms state :=
  match arms with
  | [] => .exhausted
  | arm :: rest =>
    match h : arm.test v state with
    | (.guarded x true, after) => .hit x after h
    | (.guarded x false, after) => .skip (.guarded x false) after h rfl (select v rest after)
    | (.missed, after) => .skip .missed after h rfl (select v rest after)

/-- The index and payload are only observations of the selection. Its
constructor stores the proof needed in the corresponding branch. -/
def Selection.choice : Selection (P := P) v arms state → Option (Nat × P)
  | .exhausted => none
  | .hit p _ _ => some (0, p)
  | .skip _ _ _ _ tail => tail.choice.map fun (i, p) => (i+1, p)

private def first : Arm (Option Nat) Nat Nat :=
  ⟨id, fun _ s => (s > 0, s+1)⟩
private def second : Arm (Option Nat) Nat Nat :=
  ⟨id, fun _ s => (s == 1, s)⟩

-- Both patterns match Some(7). The first guard fails and changes state.
example : (select (some 7) [first, second] 0).choice = some (1, 7) := rfl
example : (select (some 7) [first, second] 1).choice = some (0, 7) := rfl
example : (select none [first, second] 0).choice = none := rfl

private def literalArm (lit : Nat) (guard : Nat → Bool × Nat) : Arm Nat Nat Nat :=
  ⟨fun value => if value == lit then some value else none, fun _ => guard⟩

-- A failed guard changes the current variable to 9. Further literal patterns
-- still test the captured 7, and a guard on the nonmatching 9 never executes.
example : (select 7 [literalArm 7 (fun _ => (false, 9)),
    literalArm 9 (fun _ => (true, 0)), literalArm 7 (fun s => (s == 9, s))] 7).choice =
    some (2, 7) := rfl

end Proverb.OrderedMatch
