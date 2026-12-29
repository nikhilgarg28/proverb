import Reference.Validity.TupleArithmetic

/-! Each arm gets its own observations and branch hypothesis. The
parameter names of the surrounding function are outer identities
0 and 1. Number 7 names the result inside its own tuple type. -/
namespace Reference.Validity.TupleJoinCases
open TupleProgram TupleSyntaxCases TupleArithmetic TupleValues TupleReads
open TupleOperand (Input)
open SignatureRefs (Root)

-- spec: types.tuple.dependent
def context : Context := ⟨fun _ => .parameter,fun _ _ => false,some,.type⟩

-- spec: types.tuple.dependent
def world (a b : Nat) : World := ⟨fun n => if n = 0 then a else b,id,id⟩

-- spec: types.tuple.dependent
def arm (a b v : Nat) : Arm :=
  ⟨rules,world a b,[.term (.runtime v v),.hole,.hole]⟩

-- spec: types.tuple.dependent
def values (m : Nat) : List Value := [.runtime m m,.proof 0,.proof 0]

-- spec: types.tuple.dependent
def upper : List Field :=
  [⟨.take,.runtime,.rigid 0⟩,plain (fact 4 (.outer 0) (.slot 0)),plain (fact 4 (.outer 1) (.slot 0))]

-- spec: types.tuple.dependent
theorem built (a b v : Nat) (left : a ≤ v) (right : b ≤ v) :
    Built (arm a b v) upper (values v) :=
  .cons (.term rfl ⟨rfl,_,_,rfl⟩) (.cons (.hole rfl ⟨.le left,rfl⟩)
    (.cons (.hole rfl ⟨.le right,rfl⟩) .nil))

-- spec: types.tuple.dependent
theorem max_join (a b c d : Nat) (yes : a < b) (no : ¬ c < d) :
    (TupleProgram.join context [arm a b b,arm c d c]).check maximum =
      .ok [values b,values c] := by
  rw [joined]
  exact ⟨upper,(Stage.accepts ..).mp rfl,
    .cons (built a b b (Nat.le_of_lt yes) (Nat.le_refl _))
      (.cons (built c d c (Nat.le_refl _) (Nat.le_of_not_gt no)) .nil)⟩

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
theorem views (a b m : Nat) (l : a ≤ m) (r : b ≤ m) :
    (view context (arm a b m)).check maximum =
      .ok ⟨TupleFields.pack [m,0,0],TupleFields.pack [m]⟩ := by
  rw [TupleProgram.projected]
  exact ⟨values m,⟨upper,(Stage.accepts ..).mp rfl,built _ _ _ l r⟩,(TupleModel.projected ..).mp rfl⟩

-- spec: types.tuple.dependent
def first (n : Nat) : Arm := ⟨rules,world n 0,[.term (.runtime 0 0),.hole]⟩

-- spec: types.tuple.dependent
theorem inside_option (n : Nat) (pos : 0 < n) :
    (pipeline context (first n)).check optionArg = .ok [.runtime 0 0,.proof 0] := by
  rw [Stage.accepts]
  exact ⟨[⟨.take,.runtime,.rigid 0⟩,plain (fact 3 (.slot 0) (.outer 0))],
    (Stage.accepts ..).mp rfl,.cons (.term rfl ⟨rfl,_,_,rfl⟩)
      (.cons (.hole rfl ⟨.less pos,rfl⟩) .nil)⟩

-- spec: types.tuple.dependent
def lower : TupleSyntax.Group :=
  ⟨[(.named 7,some u32),(.absent,some (fact 4 1 7))],false⟩

-- spec: types.tuple.dependent
def small (a b : Nat) : Arm :=
  ⟨rules,world a b,[.term (.runtime a a),.hole]⟩

-- spec: types.tuple.dependent
theorem wrong (a b : Nat) (yes : a < b) :
    (pipeline context (small a b)).check lower = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨[⟨.take,.runtime,.rigid 0⟩,plain (fact 4 (.outer 1) (.slot 0))],
    (Stage.accepts ..).mp rfl,?_⟩
  rintro ⟨vs,h⟩
  change Built (small a b) _ vs at h
  cases h with
  | cons f rest =>
    cases f
    cases rest with
    | cons g _ =>
      obtain ⟨_,_,ok,_⟩ := (TupleOperand.obligation ..).mp g
      have bad : Holds (.app (.app (.rigid 4) (.ref (some b))) (.ref (some a))) := ok.1
      cases bad with | le h => exact Nat.not_le_of_lt yes h

-- spec: types.tuple.dependent
theorem wrong_branch (a b : Nat) (yes : a < b) (other : Arm) :
    (TupleProgram.join context [small a b,other]).check lower = .error (.inr ()) :=
  including (wrong a b yes) List.mem_cons_self

-- spec: types.tuple.dependent types.struct.literal
theorem omitted :
    (pipeline context {first 3 with args := [.term (.runtime 0 0)]}).check optionArg =
      .error (.inr ()) := rfl

end Reference.Validity.TupleJoinCases
