import Reference.Validity.ProofExit
import Reference.Validity.PropOccurrence

/-! RFC 0070 and RFC 0131 examples at the resolved arm boundary.
0 is the declared proposition. The two proof terms of Via have keys
10 and 11. Key 12 checks the same condition in one piece. -/
namespace Reference.Validity.ArmCases
open ArmParts PartUse PartEvidence PropOccurrence ProofExit

-- spec: logic.prop.decl.parts logic.prop.match.parts logic.prop.build.parts
def first : Part := ⟨none,⟨1,[],.atom .identity []⟩⟩

-- spec: logic.prop.decl.parts logic.prop.match.parts logic.prop.build.parts logic.prop.decl.recursive
def rest : Part := ⟨none,⟨2,[],.call 0 []⟩⟩

-- spec: logic.prop.decl.parts logic.prop.decl.recursive
theorem reachable :
    flatten (.both (.plain first.term) (.plain rest.term)) = [first,rest] ∧
    inspect 0 1 first.term.shape = .ok none ∧
    inspect 0 1 rest.term.shape = .ok (some []) := by
  exact ⟨rfl,rfl,rfl⟩

-- spec: logic.prop.decl.parts
def even : Part := ⟨some 8,first.term⟩

-- spec: logic.prop.decl.parts
def half : Part := ⟨none,⟨3,[8],.atom .identity []⟩⟩

-- spec: logic.prop.decl.parts logic.prop.match.parts
theorem dependent :
    declare (fun prev e => decide (e.key ≠ 3 ∨ prev = [even]))
      (.both (.named 8 first.term) (.plain half.term)) = .ok [even,half] ∧
    assign [even,half] (.many (some 8) none []) = .ok [(some 8,[even]),(none,[half])] :=
  ⟨rfl,rfl⟩

-- spec: logic.prop.decl.parts
theorem late :
    declare (fun _ _ => true)
      (.both (.plain half.term) (.both (.named 8 first.term) (.comparison first.term))) =
      .error () := rfl

-- spec: logic.prop.decl.parts logic.prop.build.parts
theorem together (e : Expr) :
    assign (flatten (.grouped e)) (.many 10 11 []) =
      .error (.P0293 1 2 [.separate 1,.whole]) := rfl

-- spec: logic.prop.decl.parts logic.prop.decl.recursive
theorem hidden :
    inspect 0 1 (inside .grouped ⟨4,[],.atom .conjunction [0]⟩).shape =
      .error (report 1 .grouped) := rfl

-- spec: logic.prop.decl.recursive
theorem accessible :
    inspect 0 0 (.all [] (.arrow [] (.call 0 []))) = .ok (some [.value,.proof]) := rfl

-- spec: logic.prop.decl.recursive
theorem parity :
    ([first,first,rest].map fun p => inspect 0 1 p.term.shape) =
      [.ok none,.ok none,.ok (some [])] := rfl

-- spec: logic.prop.decl.recursive
theorem argument : inspect 0 0 (.call 9 [0]) = .error (report 0 .argument) := rfl

-- spec: logic.prop.decl.recursive
theorem witness : inspect 0 1 (.atom .witness [0]) = .error (report 1 .witness) := rfl

-- spec: logic.prop.decl.recursive
theorem negative :
    inspect 0 0 (.arrow [0] first.term.shape) = .error (report 0 .premise) := rfl

-- spec: logic.prop.decl.recursive
theorem existential :
    inspect 0 1 (.atom .existential [0]) = .error (report 1 .existential) := rfl

-- spec: logic.prop.decl.recursive
theorem negation : inspect 0 0 (.atom .negation [0]) = .error (report 0 .negation) := rfl

-- spec: logic.prop.decl.recursive
theorem disjunction :
    inspect 0 0 (.atom .disjunction [0]) = .error (report 0 .disjunction) := rfl

-- spec: logic.prop.build.parts
inductive Reachable : Nat → Nat → Prop where
  | same : Reachable n n
  | via : m = n + 1 → Reachable m k → Reachable n k

-- spec: logic.prop.build.parts
def via (n k : Nat) (tail : Reachable (n+1) k) : Family [first,rest] :=
  .step (n+1 = n+1) (fun x => if x = 10 then .proved rfl else .invalid) fun _ =>
  .step (Reachable (n+1) k) (fun x => if x = 11 then .proved tail else .invalid)
    fun _ => .done

-- spec: logic.prop.build.parts
def whole (n k : Nat) (tail : Reachable (n+1) k) : Evidence (via n k tail) :=
  fun x => if x = 12 then .proved ⟨rfl,tail,True.intro⟩ else .missing

-- spec: logic.prop.build.parts
theorem two_steps :
    build (via 1 2 .same) (whole 1 2 .same) (.many 10 11 []) =
      .ok [(10,[first]),(11,[rest])] ∧
    build (via 0 2 (.via rfl .same)) (whole 0 2 (.via rfl .same)) (.many 10 11 []) =
      .ok [(10,[first]),(11,[rest])] ∧ Reachable 0 2 :=
  ⟨rfl,rfl,.via rfl (.via rfl .same)⟩

-- spec: logic.prop.build.parts
theorem one_term : build (via 1 2 .same) (whole 1 2 .same) (.one 12) =
    .ok [(12,[first,rest])] := rfl

-- spec: logic.prop.build.parts
theorem swapped : build (via 1 2 .same) (whole 1 2 .same) (.many 11 10 []) =
    .error .unproved := rfl

-- spec: logic.prop.build.parts
theorem extra_proof : build (via 1 2 .same) (whole 1 2 .same) (.many 10 11 [12]) =
    .error (.count (.P0293 2 3 [.separate 2,.whole])) := rfl

-- spec: logic.prop.match.parts
theorem extra_name : assign [first,rest] (.many (some 1) (some 2) [some 3]) =
    .error (.P0293 2 3 [.separate 2,.whole]) := rfl

-- spec: logic.prop.match.parts logic.prop.build.parts
theorem via_names :
    assign [first,rest] (.many (some 1) (some 2) []) =
      .ok [(some 1,[first]),(some 2,[rest])] ∧
    PerSlot (via 1 2 .same) [(some 1,[first]),(some 2,[rest])] :=
  ⟨rfl,(eliminate (via 1 2 .same) (whole 1 2 .same) (.many 10 11 []) _
    two_steps.1 (.many (some 1) (some 2) []) _ rfl).2⟩

-- spec: logic.prop.match.let logic.prop.match.parts
def limit : Part := ⟨none,⟨6,[],.atom .comparison []⟩⟩

-- spec: logic.prop.match.let logic.prop.match.parts
def bounds (low i size : Nat) : Family [first,limit] :=
  .step (low ≤ i) (fun _ => .missing) fun _ =>
  .step (i < size) (fun _ => .missing) fun _ => .done

-- spec: logic.prop.match.let logic.prop.match.parts
theorem within (low i size : Nat) (xs : List Nat) (length : xs.length = size)
    (h : Holds (bounds low i size)) :
    ProofExit.bind [first,limit] [] 0 .runtimeValue (.many none (some 7) []) =
      .ok ⟨[first,limit],[(7,[limit])],[],.projections⟩ ∧
    PerSlot (bounds low i size) [(none,[first]),(some 7,[limit])] ∧
    ∃ x, xs[i]? = some x := by
  have valid := facts (bounds low i size) h none (some 7) [] [(none,[first]),(some 7,[limit])]
    ⟨rfl,rfl⟩ .runtimeValue
  obtain ⟨_,lt,_⟩ := h
  have hi : i < xs.length := length.symm ▸ lt
  exact ⟨valid.1,valid.2,_,List.getElem?_eq_getElem hi⟩

-- spec: logic.prop.match.let
theorem below : ProofExit.bind [first] [] 0 .logicalValue (.one (some 7)) =
    .ok ⟨[first],[(7,[first])],[],.projections⟩ := rfl

-- spec: logic.prop.match.let
theorem two_arms : ProofExit.bind [first] [] 1 .runtimeValue (.one (some 7)) =
    .error (.inr .uncovered) := rfl

-- spec: logic.prop.match.let logic.prop.match.proof
theorem halve : ProofExit.bind [first] [8] 0 .runtimeValue (.one (some 7)) =
    .error (.inr .P0232) := rfl

-- spec: logic.prop.match.proof
theorem index_of : route ⟨.binding [8] 0,.logicalValue,[(8,.returned)]⟩ =
    .error .P0232 := rfl

-- spec: logic.prop.match.proof
theorem no_escape (site : Use) : route ⟨.ordinary [8],.proof,[(8,site)]⟩ =
    .error .escapes := rfl

-- spec: logic.prop.match.proof
theorem no_arms : route ⟨.empty,.proof,[]⟩ = .ok .unreachable := rfl

-- spec: logic.prop.match.proof logic.prop.match.let
theorem explicit_match :
    route ⟨.ordinary [],.logicalValue,[]⟩ = .error .P0232 ∧
    route ⟨.binding [] 0,.logicalValue,[]⟩ = .ok .projections := ⟨rfl,rfl⟩

end Reference.Validity.ArmCases
