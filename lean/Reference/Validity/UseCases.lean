import Reference.Validity.DecisionUse
import Reference.Validity.FunctionCases

/-! Logical placement, the zero comparison and nested guarded reads.
The inner inequality uses the outer bound. The final read additionally
needs the inner bound. -/
namespace Reference.Validity.UseCases
open DecisionAtom DecisionForm DecisionFunction DecisionInput DecisionUse DecisionFact
open DecisionScan DecisionPrimitive
attribute [local instance high] instLawfulBEq

-- spec: logic.decide
theorem one (x y : Int) (op : Op) :
    Related x [(op,y)] ↔ Holds x y op := by
  constructor
  · intro h; cases h; assumption
  · exact fun h => .cons h .nil

-- spec: logic.decide
def zero : Family Unit Nat where
  resolve _ := FormCases.resolve
  scope _ := []
  form _ := .numeric 0 .nat (.equality .identity) []
  claim _ n := n = 0
  term _ n := .transport (.numbers .nat n 0 (.equality .identity) [])
    ((one ..).trans Int.ofNat_eq_zero)

-- spec: logic.decide
theorem runtime (n : Nat) : lower zero (.runtime,(),n) = .error .placement := rfl

-- spec: logic.decide logic.if
theorem condition (m : Interpretation) (n : Nat) :
    ∃ g, lower zero (.logical,(),n) = .ok (⟨zero.form (),[.primitive]⟩,g) ∧
      LogicalIf.splitIf (.boolean g) = .ok (LogicalIf.context g true,LogicalIf.context g false) ∧
      (LogicalIf.select m g true false = true ↔ n = 0) ∧
      LogicalIf.splitIf (.proposition (n = 0)) = .error () := by
  have h : ∃ g, lower zero (.logical,(),n) = .ok (⟨zero.form (),[.primitive]⟩,g) := ⟨_,rfl⟩
  obtain ⟨g,ok⟩ := h
  have fact := DecisionUse.condition _ _ _ _ _ ok m true
  refine ⟨g,ok,fact.1,?_,rfl⟩
  simpa [LogicalIf.select,Fact.holds,zero] using fact.2.2

-- spec: logic.decide logic.decide.decider
theorem undecided (p : FunctionCases.Plain) :
    lower FunctionCases.noEntry (.logical,(),p) = .error (.part (.P0325 5)) := rfl

-- spec: logic.decide logic.facts.flow
def localScope (site : Nat) (ctx : Scope) : Site :=
  let required := if site = 2 then [0,1] else if site = 1 then [0] else []
  ⟨⟨fun _ => false,fun _ => false,⟨fun _ => false,fun k => ctx.contains (.truth k true)⟩⟩,
    required⟩

-- spec: logic.decide logic.facts.flow
def points : Form :=
  .binary .and 0 (.numeric 0 .nat .lt [])
    (.binary .and 1 (.numeric 1 .nat .lt []) (.numeric 2 .nat (.equality .identity) []))

-- spec: logic.decide logic.facts.flow
def read (xs : List Nat) (i : Nat) :=
  i < xs.length ∧ ∀ h : i < xs.length,
    xs[i]'h < xs.length ∧ ∀ j : xs[i]'h < xs.length, xs[xs[i]'h]'j = 0

-- spec: logic.decide logic.facts.flow
def nested : Family (List Nat) Nat where
  resolve _ := localScope
  scope _ := []
  form _ := points
  claim := read
  term xs i := by
    unfold points read
    refine .and (.transport (.numbers .nat i xs.length .lt []) ?_) _ (fun h =>
      .and (.transport (.numbers .nat (xs[i]'h) xs.length .lt []) ?_) _ (fun j =>
        .transport (.numbers .nat (xs[xs[i]'h]'j) 0 (.equality .identity) []) ?_))
    · exact (one ..).trans Int.ofNat_lt
    · exact (one ..).trans Int.ofNat_lt
    · exact (one ..).trans Int.ofNat_eq_zero

-- spec: logic.decide logic.facts.flow
theorem guarded (xs : List Nat) :
    ∃ d, generate nested xs = .ok (⟨points,[.primitive,.primitive,.primitive]⟩,d) ∧
      ∀ i, d i = true ↔ (xs[i]?.bind (xs[·]?)) = some 0 := by
  have h : ∃ d, generate nested xs = .ok (⟨points,[.primitive,.primitive,.primitive]⟩,d) :=
    ⟨_,rfl⟩
  obtain ⟨d,ok⟩ := h
  refine ⟨d,ok,fun i => (((generated ..).mp ok).2.2 i).trans ?_⟩
  change read xs i ↔ _
  constructor
  · rintro ⟨h,rest⟩
    obtain ⟨j,zeroAt⟩ := rest h
    rw [List.getElem?_eq_getElem h,Option.bind_some,List.getElem?_eq_getElem j,zeroAt j]
  · intro found
    by_cases h : i < xs.length
    · rw [List.getElem?_eq_getElem h,Option.bind_some] at found
      obtain ⟨j,atZero⟩ := List.getElem?_eq_some_iff.mp found
      exact ⟨h,fun _ => ⟨j,fun _ => atZero⟩⟩
    · rw [List.getElem?_eq_none (Nat.not_lt.mp h)] at found
      contradiction

end Reference.Validity.UseCases
