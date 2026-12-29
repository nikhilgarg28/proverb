import Reference.Validity.YieldLife
import Reference.Validity.YieldReceipts

/-! Receipt and release fixtures at observed values. Rigid
symbols 0 and 1 stand for equality and the Full constructor.
The counterexamples to an unstated receipt fact choose a
different initial field and still satisfy the final update. -/
namespace Reference.Validity.YieldPublic
open YieldFacts YieldPublish YieldReceipts TupleValues
open VersionRead (Tree)

-- spec: fn.accessor.final fn.accessor.yield
def observation (n : Nat) : List Value := [.runtime n n]

-- spec: fn.accessor.final fn.accessor.yield
def before (n : Nat) : World := ⟨fun _ => n,fun _ => 0,fun _ => 0⟩

-- spec: fn.accessor.final fn.accessor.yield
def after (r : YieldEnd.Result (List Nat)) : World :=
  ⟨fun _ => r.received,fun _ => r.finalValue,fun _ => r.finalValue⟩

-- spec: fn.accessor.final fn.accessor.yield
def equation {A : Type} (x y : Tree A) : Tree A := .app (.app (.rigid 0) x) y

-- spec: fn.accessor.final fn.accessor.yield
def packet (t : Bool) : Fact :=
  ⟨.gives,0,equation (.ref ⟨.outer 0,t⟩) (.app (.rigid 1) (.ref ⟨.slot 0,t⟩))⟩

-- spec: fn.accessor.final fn.accessor.yield
def fact (t : Bool) (i : Nat) : Fact :=
  ⟨.result,i,equation (.ref ⟨.outer 0,t⟩) (.ref ⟨.slot 0,t⟩)⟩

-- spec: fn.accessor.final fn.accessor.yield
theorem guarantee :
    (YieldLife.enter .exclusive [packet true,packet false] observation (before 7)
      (List Nat)).check (returned 7 []) =
    .ok (YieldPass.start .exclusive (returned 7 []),
      [(.gives,0,equation (.ref (some 7)) (.app (.rigid 1) (.ref (some 7))))]) :=
  rfl

-- spec: fn.accessor.final fn.accessor.yield
theorem forward_order :
    (YieldFacts.stage.check [packet false,packet true]) = .ok ⟨[packet false],[packet true]⟩ ∧
    YieldFacts.stage.check [packet true,packet false] = .ok ⟨[packet false],[packet true]⟩ :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.final fn.accessor.yield
theorem result_proof :
    (YieldLife.leave [fact true 1] observation update after).check
      ⟨returned 7 [],.exclusive,1⟩ =
    .ok (⟨7,1,[1]⟩,[(.result,1,equation (.ref (some 1)) (.ref (some 1)))]) :=
  rfl

-- spec: fn.accessor.final fn.accessor.yield
theorem early :
    (YieldLife.enter .exclusive [fact true 1] observation (before 7)
      (List Nat)).check (returned 7 []) =
      .ok (YieldPass.start .exclusive (returned 7 []),[]) ∧
    (YieldLife.leave [fact true 1] observation update after).check
      ⟨returned 7 [],.exclusive,2⟩ =
      .ok (⟨7,2,[2]⟩,[(.result,1,equation (.ref (some 2)) (.ref (some 2)))]) :=
  ⟨rfl,rfl⟩

-- spec: fn.accessor.final fn.accessor.yield
theorem hidden :
    emit (before 7) (observation 8) .receipt [packet true] = [] ∧
    (YieldEnd.pipeline update .exclusive [42]).check (returned 8 []) =
      .ok ⟨8,42,[42]⟩ ∧ (8 : Nat) ≠ 7 :=
  ⟨rfl,rfl,by decide⟩

-- spec: fn.accessor.final fn.accessor.yield
theorem stale :
    emit (before 7) (observation 7) .receipt [packet false,packet true] =
      [phrase (before 7) (observation 7) (packet false)] ∧
    phrase (before 7) (observation 7) (packet false) ≠
      phrase (before 7) (observation 11) (packet false) := by
  refine ⟨rfl,?_⟩
  intro h; cases h

-- spec: fn.accessor.yield
def offered : Fact :=
  ⟨.gives,0,equation (.ref ⟨.slot 0,false⟩) (.ref ⟨.outer 0,false⟩)⟩

-- spec: fn.accessor.yield
def update_first : Fact :=
  ⟨.gives,0,equation (.ref ⟨.outer 0,true⟩)
    (.app (.app (.rigid 2) (.ref ⟨.outer 0,false⟩)) (.ref ⟨.slot 0,true⟩))⟩

-- spec: fn.accessor.yield
theorem inserted_fact :
    emit (before 7) (observation 7) .receipt [offered,packet true] =
      [(.gives,0,equation (.ref (some 7)) (.ref (some 7)))] ∧
    (YieldEnd.pipeline update .exclusive [42]).check (returned 7 []) =
      .ok ⟨7,42,[42]⟩ := ⟨rfl,inserted⟩

-- spec: fn.accessor.yield
theorem wrong_value :
    emit (before 7) (observation 7) .receipt [offered,packet true] ≠
      [(.gives,0,equation (.ref (some 7)) (.ref (some 8)))] := by
  intro h; cases h

-- spec: fn.accessor.yield
theorem no_first :
    emit (before 10) (observation 11) .receipt [update_first] = [] ∧
    (YieldEnd.pipeline update .exclusive [7]).check (returned 11 []) =
      .ok ⟨11,7,[7]⟩ ∧ (11 : Nat) ≠ 10 := ⟨rfl,rfl,by decide⟩

-- spec: fn.accessor.yield
theorem ordinary_proof :
    emit (before 1) (observation 1) .receipt [fact false 2] =
      [(.result,2,equation (.ref (some 1)) (.ref (some 1)))] := rfl

end Reference.Validity.YieldPublic
