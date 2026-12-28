import Reference.Validity.DecisionFunction
import Reference.Validity.DeriveDecisionCases
import Reference.Validity.FormCases

/-! Two equality fixtures and quantified list access. The element read
in the residual of the universal uses the proof of the selected bound. -/
namespace Reference.Validity.FunctionCases
open DecisionFunction DecisionInput DecisionForm DecisionScan DeriveDecisionCases
open RangeBound
attribute [local instance high] instLawfulBEq

-- spec: logic.decide.decider gen.derive.decidable-eq
def colors : Family Unit Color where
  resolve _ := FormCases.resolve
  scope _ := []
  form _ := .comparison 1 4 .identity
  claim _ x := x = .left .unit
  term _ x :=
    .opaqueEq x (.left .unit) Eq .identity
      (fun _ => ⟨DecidableDerive.same (fun i => nomatch i),DecidableDerive.identity _⟩)
      (fun no => by contradiction)

-- spec: logic.decide.decider gen.derive.decidable-eq
theorem color_fn :
    generate colors () =
      .ok (⟨.comparison 1 4 .identity,[.same 4]⟩,
        fun x => DecidableDerive.same (fun i => nomatch i) x (.left .unit)) := rfl

-- spec: logic.decide.decider gen.derive.decidable-eq
theorem cost_of (plan : Program) (d : Color → Bool) (ok : generate colors () = .ok (plan,d))
    (x : Color) : (if d x then 1 else 2) = cost x := by
  rw [color_fn] at ok
  cases ok
  rfl

-- spec: logic.decide.decider logic.decide.forms
inductive Plain where
  | a | b

-- spec: logic.decide.decider logic.decide.forms
def noEntry : Family Unit Plain where
  resolve _ := FormCases.resolve
  scope _ := []
  form _ := .comparison 5 0 .identity
  claim _ x := x = .a
  term _ x := .opaqueEq x .a Eq .identity (fun no => by contradiction) (fun no => by contradiction)

-- spec: logic.decide.decider logic.decide.forms
theorem absent : generate noEntry () = .error (.P0325 5) := rfl

-- spec: logic.decide.decider logic.decide.range
def bound (xs : List Bool) : Conjunction := .atom (.upper .lt (.outer xs.length))

-- spec: logic.decide.decider logic.decide.range
def each (xs : List Bool) (cut : Cut) (first : First (flatten (bound xs)) cut)
    (j : Fin cut.size) :
    Term FormCases.resolve [.inRange 0] (.boolean 1)
      (RangePlan.Residual cut (fun i => xs[i]? = some true) j.val) := by
  have found : some (Cut.mk [] (.upper .lt (.outer xs.length)) [] xs.length) = some cut :=
    (RangeBound.selected ..).mpr first
  cases Option.some.inj found
  have lt : j.val < xs.length := j.isLt
  refine .transport (.boolean (xs[j.val]'lt)) ?_
  rw [RangePlan.Residual, List.getElem?_eq_getElem lt]
  simp [RangePlan.rest, Premise]

-- spec: logic.decide.decider logic.decide.range
def allTrue : Family (List Bool) Unit where
  resolve _ := FormCases.resolve
  scope _ := []
  form xs := .universal 0 (.nat (bound xs)) (.boolean 1)
  claim xs _ := RangePlan.Universal (bound xs) (fun i => xs[i]? = some true)
  term xs _ := .universal _ (bound xs) rfl _ (each xs)

-- spec: logic.decide.decider logic.decide.range
theorem bounded (xs : List Bool) :
    generate allTrue xs = .ok
      (⟨allTrue.form xs,[.bounded ⟨[],.upper .lt (.outer xs.length),[],xs.length⟩,.primitive]⟩,
       fun _ => xs.all id) := by
  apply (generated ..).mpr
  refine ⟨rfl,?_,?_⟩
  · apply (planned ..).mp
    rfl
  · intro _
    change xs.all id = true ↔ ∀ i, i < xs.length → xs[i]? = some true
    rw [List.all_eq_true]
    constructor
    · intro h i lt
      rw [List.getElem?_eq_getElem lt]
      exact congrArg some (h _ (List.getElem_mem lt))
    · intro x _ h
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp h
      have yes := x i lt
      rw [List.getElem?_eq_getElem lt] at yes
      exact Option.some.inj yes

/-- One plan can serve arbitrary outer and inner limits. Only the
position of the selected comparison is fixed by the template. -/
-- spec: logic.decide.decider logic.decide.range
def interval (n : Nat) : Conjunction := .atom (.upper .lt (.outer n))

-- spec: logic.decide.decider logic.decide.range
def over {ctx : Scope} {f : Form} (site n : Nat) (q : Nat → Prop)
    (body : ∀ j : Fin n, Term FormCases.resolve (.inRange site :: ctx) f (q j.val)) :
    Term FormCases.resolve ctx (.universal site (.nat (interval 0)) f)
      (RangePlan.Universal (interval n) q) :=
  .universal (interval 0) (interval n) rfl q (by
    intro cut first
    have found : some (Cut.mk [] (.upper .lt (.outer n)) [] n) = some cut :=
      (RangeBound.selected ..).mpr first
    cases Option.some.inj found
    intro j
    refine .transport (body j) ?_
    simp [RangePlan.Residual, RangePlan.rest, Premise])

-- spec: logic.decide.decider logic.decide.range
def triangle : Family Unit (Nat × Nat) where
  resolve _ := FormCases.resolve
  scope _ := []
  form _ := .universal 0 (.nat (interval 0)) (.universal 1 (.nat (interval 0)) (.boolean 3))
  claim _ args := RangePlan.Universal (interval args.1) (fun i =>
    RangePlan.Universal (interval i) (fun j => (j != args.2) = true))
  term _ args :=
    over 0 args.1 _ (fun i => over 1 i.val _ (fun j => .boolean (j.val != args.2)))

-- spec: logic.decide.decider logic.decide.range
theorem varying :
    ∃ p d, generate triangle () = .ok (p,d) ∧ d (2,1) = true ∧ d (3,1) = false ∧
      ∀ n k, d (n,k) = true ↔ ∀ i, i < n → ∀ j, j < i → j ≠ k := by
  have existsPlan : ∃ out, generate triangle () = .ok out := ⟨_,rfl⟩
  obtain ⟨⟨p,d⟩,ok⟩ := existsPlan
  have law (n k : Nat) : d (n,k) = true ↔ ∀ i, i < n → ∀ j, j < i → j ≠ k := by
    have eq := ((generated ..).mp ok).2.2 (n,k)
    change d (n,k) = true ↔ ∀ i, i < n → ∀ j, j < i → (j != k) = true at eq
    exact eq.trans ⟨fun h i hi j hj => bne_iff_ne.mp (h i hi j hj),
      fun h i hi j hj => bne_iff_ne.mpr (h i hi j hj)⟩
  refine ⟨p,d,ok,(law ..).mpr ?_,Bool.eq_false_iff.mpr ?_,law⟩
  · intro i hi j hj eq
    subst j
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hi) hj
  · intro yes
    exact (law ..).mp yes 2 (by decide) 1 (by decide) rfl

end Reference.Validity.FunctionCases
