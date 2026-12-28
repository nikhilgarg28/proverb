import Reference.Validity.RecursiveCall
import Reference.Validity.ArmCases

/-! The induction fixtures, together with failures that would pass if
each site could choose its own parameter or a stated integer measure
needed only a strict decrease. -/
namespace Reference.Validity.InductionCases
open StructuralCalls Smaller CallMeasure RecursiveCall ArmParts
open ArmCases (Reachable first rest)

-- spec: logic.fn.total.prop logic.prop.match.parts
def viaPart : Step := .premise [(some 1,[first]),(some 2,[rest])] 2 []

-- spec: logic.fn.total.prop
def lemma3 : Header 3 := ⟨true,fun i => if i = 2 then .proof 0 else .other⟩

-- spec: logic.fn.total.prop
def recurse (a : Argument 3) : Call 3 := ⟨0,fun i => if i = 2 then a else .computed⟩

-- spec: logic.fn.total.prop logic.prop.match.parts
theorem le_call : structural lemma3 [recurse (.matched 2 [viaPart])] = .ok [2] := rfl

-- spec: logic.fn.total.prop
theorem le {a b : Nat} (h : Reachable a b) : a ≤ b := by
  induction h with
  | same => exact Nat.le_refl _
  | via eq _ ih => rw [eq] at ih; exact Nat.le_trans (Nat.le_succ _) ih

-- spec: logic.fn.total.prop
theorem depth_two :
    structural lemma3 [recurse (.matched 2 [viaPart,viaPart])] = .ok [2] := rfl

-- spec: logic.fn.total.prop logic.fn.total
def transHeader : Header 5 := ⟨true,fun i => if i.val < 3 then .other else .proof 0⟩

-- spec: logic.fn.total.prop logic.fn.total
def atSlot (i : Fin 5) : Call 5 :=
  ⟨i.val,fun j => if j = i then .matched i [viaPart] else .matched j []⟩

-- spec: logic.fn.total.prop logic.fn.total
theorem trans_call : structural transHeader [atSlot 3] = .ok [3] := rfl

-- spec: logic.fn.total.prop
theorem trans {a b c : Nat} (ab : Reachable a b) (bc : Reachable b c) : Reachable a c := by
  induction ab with
  | same => exact bc
  | via eq _ ih => exact .via eq (ih bc)

-- spec: logic.fn.total.prop
theorem different :
    structural transHeader [atSlot 3] = .ok [3] ∧
    structural transHeader [atSlot 4] = .ok [4] ∧
    structural transHeader [atSlot 3,atSlot 4] = .error .P0312 := ⟨rfl,rfl,rfl⟩

-- spec: logic.fn.total.prop logic.prop.decl.recursive
def quantified : Part := ⟨none,⟨5,[],.all [] (.arrow [] (.call 0 []))⟩⟩

-- spec: logic.fn.total.prop
def applyPart (args : List PropOccurrence.Binder) : Call 2 :=
  ⟨0,fun i => if i = 1 then .matched 1 [.premise [(some 3,[quantified])] 3 args]
     else .computed⟩

-- spec: logic.fn.total.prop
def acc : Header 2 := ⟨true,fun i => if i = 1 then .proof 0 else .other⟩

-- spec: logic.fn.total.prop logic.prop.decl.recursive
theorem applied : structural acc [applyPart [.value,.proof]] = .ok [1] := rfl

-- spec: logic.fn.total.prop
theorem unsaturated : structural acc [applyPart [.value]] = .error .P0312 := rfl

-- spec: logic.fn.total.prop
theorem value_result :
    structural {acc with returnsProof := false} [applyPart [.value,.proof]] = .error .P0312 := rfl

-- spec: logic.fn.total.prop
theorem derived : structural lemma3 [recurse .computed] = .error .P0312 := rfl

-- spec: logic.fn.total.prop logic.fn.total
theorem from_whole : structural lemma3 [recurse .found] = .error .P0312 := rfl

-- spec: logic.fn.total.prop logic.prop.match.parts
theorem condition_name : structural lemma3
    [recurse (.matched 2 [.premise [(some 1,[first,rest])] 1 []])] = .error .P0312 := rfl

-- spec: logic.fn.total.prop
def args (x : Nat) (_ : Fin 3) := x

-- spec: logic.fn.total.prop logic.fn.total
def edge (_ : Nat) (x y : Nat) := x = 1 ∧ y = 0

-- spec: logic.fn.total.prop logic.fn.total
def natural (i : Fin 3) : Measure 3 Nat := ⟨[i],.natural (fun xs => xs.headD 0)⟩

-- spec: logic.fn.total.prop logic.fn.total
def count (i : Fin 3) : Evidence (natural i) args edge where
  drop _ := .proved (by rintro _ _ ⟨rfl,rfl⟩; change (0 : Int) < 1; decide)
  floor _ := .missing

-- spec: logic.fn.total.prop logic.fn.total
theorem measured :
    decideCalls lemma3 (recurse .computed) [] (.declared (natural 0) (count 0)) =
      .ok .measure := rfl

-- spec: logic.fn.total.prop
theorem proof_in_measure :
    decideCalls lemma3 (recurse .computed) [] (.declared (natural 2) (count 2)) =
      .error .P0312 := rfl

-- spec: logic.fn.total logic.fn.total.prop
def shifted : Measure 3 Nat :=
  ⟨[0],.integer (fun xs => Int.ofNat (xs.headD 0) - 1)⟩

-- spec: logic.fn.total logic.fn.total.prop
def negative : Evidence shifted args edge where
  drop _ := .proved (by rintro _ _ ⟨rfl,rfl⟩; decide)
  floor _ := .missing

-- spec: logic.fn.total logic.fn.total.prop
theorem no_floor :
    decideCalls lemma3 (recurse (.matched 2 [viaPart])) [] (.declared shifted negative) =
      .error .P0312 ∧ ¬ Nonnegative shifted args edge 0 :=
  ⟨rfl,fun h => (by decide : ¬ 0 ≤ value shifted args 0) (h 1 0 ⟨rfl,rfl⟩)⟩

end Reference.Validity.InductionCases
