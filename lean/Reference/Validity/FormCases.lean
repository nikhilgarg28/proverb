import Reference.Validity.DecisionPrimitive
import Reference.Validity.DecisionScan
import Reference.Validity.DecisionCases

/-! Resolved RFC 0113 examples. Site 2 reads an indexed list element.
Its proof obligation is key 9. Site 0 means i < len and site 1 means
i >= len. This local resolver deliberately knows only those facts. -/
namespace Reference.Validity.FormCases
open DecisionAtom DecisionForm DecisionScan DecisionLogic DecisionFact DecisionCases
attribute [local instance high] instLawfulBEq

-- spec: logic.decide.forms logic.facts.flow
def resolve (site : Nat) (ctx : Scope) : Site :=
  let safe := ctx.contains (.truth 0 true) || ctx.contains (.truth 1 false)
  let facts : DecisionCall.Facts :=
    ⟨fun bound => bound == 4,fun k => k == 9 && safe⟩
  ⟨⟨fun t => t == 4,fun _ => false,facts⟩,if site = 2 then [9] else []⟩

-- spec: logic.decide.forms logic.facts.flow
def access : Form := .numeric 2 .nat (.equality .identity) []

-- spec: logic.decide.forms logic.facts.flow
def guardedRead (op : Binary) (left : Nat) : Form :=
  .binary op left (.numeric left .nat (if left = 0 then .lt else .ge) []) access

-- spec: logic.decide.forms logic.facts.flow logic.decide
theorem right_side :
    compile resolve [] (guardedRead .and 0) =
      .ok ⟨guardedRead .and 0,[.primitive,.primitive]⟩ ∧
    compile resolve [] (guardedRead .implies 0) =
      .ok ⟨guardedRead .implies 0,[.primitive,.primitive]⟩ ∧
    compile resolve [] (guardedRead .or 1) =
      .ok ⟨guardedRead .or 1,[.primitive,.primitive]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.decide.forms logic.facts.flow logic.decide
theorem reversed :
    compile resolve [] (.binary .and 2 access (.numeric 0 .nat .lt [])) = .error (.P0312 2) := rfl

-- spec: logic.decide.forms logic.facts.flow logic.decide
theorem wrong_sign : compile resolve [] (guardedRead .or 0) = .error (.P0312 2) := rfl

-- spec: logic.decide.forms logic.facts.flow
theorem no_fact : compile resolve [] (guardedRead .iff 0) = .error (.P0312 2) := rfl

-- spec: logic.decide.forms logic.facts.flow
theorem accessed (xs : List Nat) (i : Nat) :
    let read := conjunction (numeric (i < xs.length)) (fun h => xs[i]'h = 0)
      (fun h => numeric (xs[i]'h = 0))
    read.result = true ↔ xs[i]? = some 0 := by
  dsimp only
  refine (and_law (numeric (i < xs.length)) (fun h => xs[i]'h = 0)
    (fun h => numeric (xs[i]'h = 0))).trans ?_
  constructor
  · rintro ⟨lt,zero⟩
    rw [List.getElem?_eq_getElem lt,zero lt]
  · intro found
    obtain ⟨lt,zero⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨lt,fun _ => zero⟩

-- spec: logic.decide.forms
def small : Form :=
  .alternatives (.arm 7 (.boolean 8)) (.arm 9 (.numeric 10 .nat .lt []))

-- spec: logic.decide.forms
theorem matching :
    compile resolve [] small = .ok ⟨small,[.primitive,.primitive]⟩ ∧
    compile resolve [] (.matchesP 7) = .ok ⟨.matchesP 7,[.primitive]⟩ := ⟨rfl,rfl⟩

-- spec: logic.decide.forms
theorem every_arm : compile resolve [] (.alternatives small (.arm 8 (.excluded 9 .declared))) =
    .error (.P0325 9) := rfl

-- spec: logic.decide.forms
theorem bad_guard : compile resolve [] (.guarded 7 (.excluded 8 .nonnumericOrder)) =
    .error (.P0325 8) := rfl

-- spec: logic.decide.forms
theorem parameter : compile resolve [] (.excluded 5 .parameter) = .error (.P0325 5) := rfl

-- spec: logic.decide.forms logic.decide.decider
theorem plain : compile resolve [] (.comparison 5 0 .identity) = .error (.P0325 5) := rfl

-- spec: logic.decide.forms gen.std.decidable-eq
theorem generic : compile resolve [] (.comparison 6 3 .identity) = .error (.P0325 6) := rfl

-- spec: logic.decide.forms gen.std.decidable-eq
theorem relation : compile resolve [] (.comparison 6 4 .related) = .error (.P0325 6) := rfl

-- spec: logic.decide.forms gen.std.decidable-eq
theorem identity : compile resolve [] (.comparison 6 4 .identity) =
    .ok ⟨.comparison 6 4 .identity,[.same 4]⟩ := rfl

-- spec: logic.decide.forms logic.decide.fn
theorem unmarked : compile resolve [] (.call 3 none) = .error (.P0325 3) := rfl

-- spec: logic.decide.forms logic.decide.fn
theorem no_bound :
    compile resolve [] (.universal 1 .noImplication (.numeric 5 .nat .le [])) =
      .error (.P0325 1) := rfl

-- spec: logic.decide.forms logic.decide.fn
def indexed : Form := .call 3 (some ⟨4,[0,1],[9],[],.generated 4,[]⟩)

-- spec: logic.decide.forms logic.decide.fn
theorem needs : compile resolve [] indexed = .error (.P0312 3) ∧
    compile resolve [.truth 0 true] indexed = .ok ⟨indexed,[.predicate (.generated 4)]⟩ :=
  ⟨rfl,rfl⟩

-- spec: logic.decide.forms logic.decide.fn.proof
theorem stated :
    let named := Form.call 0 (some ⟨5,[1],[],[],.stated 8,[4]⟩)
    compile resolve [] named = .ok ⟨named,[.predicate (.stated 8)]⟩ := rfl

end Reference.Validity.FormCases
