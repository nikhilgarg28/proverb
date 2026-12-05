/-! Evidence from ordered match tests. The scrutinee is captured once.
A successful pattern supplies its payload to the guard. The guard returns
its observed Boolean, final arm bindings and updated outer state.
A failed guard does not imply failure of the pattern. -/
namespace Proverb.OrderedMatch

structure Arm (Value Payload State : Type) where
  pattern : Value → Option Payload
  guard : Payload → State → Bool × Payload × State

inductive Attempt (Payload : Type) where
  | missed
  | guarded (captured localValue : Payload) (passed : Bool)
  deriving DecidableEq

def Arm.test (arm : Arm V P S) (value : V) (state : S) : Attempt P × S :=
  match arm.pattern value with
  | none => (.missed, state)
  | some payload =>
    let (passed, localValue, after) := arm.guard payload state
    (.guarded payload localValue passed, after)

def Attempt.selected : Attempt P → Bool
  | .missed => false
  | .guarded _ _ passed => passed

/-- Evidence is indexed by the exact arms, captured scrutinee and input
state. A later arm carries the failures of each earlier test at its own
input state; only its post-test state is passed to the tail. -/
inductive Selection (v : V) : List (Arm V P S) → S → Type where
  | exhausted : Selection v [] state
  | hit (captured localValue : P) (after : S)
      (evidence : arm.test v state = (.guarded captured localValue true, after)) :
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
    | (.guarded x y true, after) => .hit x y after h
    | (.guarded x y false, after) => .skip (.guarded x y false) after h rfl (select v rest after)
    | (.missed, after) => .skip .missed after h rfl (select v rest after)

/-- The index and final local bindings are observations of the selection. Its
constructor stores the proof needed in the corresponding branch. -/
def Selection.choice : Selection (P := P) v arms state → Option (Nat × P)
  | .exhausted => none
  | .hit _ localValue _ _ => some (0, localValue)
  | .skip _ _ _ _ tail => tail.choice.map fun (i, p) => (i+1, p)

private def first : Arm (Option Nat) Nat Nat :=
  ⟨id, fun p s => (s > 0, p, s+1)⟩
private def second : Arm (Option Nat) Nat Nat :=
  ⟨id, fun p s => (s == 1, p, s)⟩

-- Both patterns match Some(7). The first guard fails and changes state.
example : (select (some 7) [first, second] 0).choice = some (1, 7) := rfl
example : (select (some 7) [first, second] 1).choice = some (0, 7) := rfl
example : (select none [first, second] 0).choice = none := rfl

private def literalArm (lit : Nat) (guard : Nat → Bool × Nat) : Arm Nat Nat Nat :=
  ⟨fun value => if value == lit then some value else none, fun p s => let (pass, after) := guard s; (pass, p, after)⟩

-- A failed guard changes the current variable to 9. Further literal patterns
-- still test the captured 7, and a guard on the nonmatching 9 never executes.
example : (select 7 [literalArm 7 (fun _ => (false, 9)),
    literalArm 9 (fun _ => (true, 0)), literalArm 7 (fun s => (s == 9, s))] 7).choice =
    some (2, 7) := rfl

-- The first guard writes a pattern local and an outer variable. Only the
-- selected body sees the local write. A following pattern binds afresh.
private def writeBinding (pass : Bool) : Arm Nat Nat Bool :=
  ⟨some, fun _ _ => (pass, 7, true)⟩
private def observeWrite : Arm Nat Nat Bool :=
  ⟨some, fun p seen => (seen, p, seen)⟩

example : (writeBinding true).test 42 false = (.guarded 42 7 true, true) := rfl
example : (select 42 [writeBinding true, observeWrite] false).choice = some (0, 7) := rfl
example : (select 42 [writeBinding false, observeWrite] false).choice = some (1, 42) := rfl

-- A scalar place has both its match-time value and its current contents.
-- A borrowed binding observes the latter; a literal pattern tests the former.
private def borrowScalar (guard : Nat → Bool × Nat) : Arm Nat Nat Nat :=
  ⟨some, fun _ current => let (passed, after) := guard current; (passed, after, after)⟩

example : (select 7 [borrowScalar (fun _ => (false, 42)),
    literalArm 42 (fun _ => (true, 0)), borrowScalar (fun n => (true, n))] 7).choice =
    some (2, 42) := rfl

end Proverb.OrderedMatch
