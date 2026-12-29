import Reference.Validity.RangeRun

/-! Quantifiers over two Nat variables and the RFC 0113 list examples.
Indexing receives an actual proof of the bound at each visit. -/
namespace Reference.Validity.RangeCases
open DecisionFact RangeBound RangePlan RangeRun

-- spec: logic.decide.range
theorem nested (n : Nat) (inner : Nat → Conjunction) (q : Nat → Nat → Prop)
    (cuts : Fin n → Cut) (first : ∀ i, First (flatten (inner i.val)) (cuts i))
    (bodies : ∀ i, Body (cuts i).size (Residual (cuts i) (q i.val))) :
    (evaluate (n := n) (P := fun i => Universal (inner i) (q i))
      (fun i => decideRange (inner i.val) (q i.val) (cuts i) (first i) (bodies i))).answer = true ↔
      ∀ i j, i < n ∧ (inner i).holds j → q i j := by
  rw [computes]
  exact ⟨fun h i j pair => h i pair.1 j pair.2,
    fun h i lt j arg => h i j ⟨lt,arg⟩⟩

/-- The selected outer bound is independent of the later variable.
The residual premise may vary with both variables. -/
-- spec: logic.decide.range
theorem telescope (n : Nat) (outer : Nat → Conjunction) (plan : Nat → Cut)
    (firstOuter : ∀ j, First (flatten (outer j)) (plan j))
    (start : (plan 0).size = n)
    (invariant : ∀ j, (flatten (outer j)).map limit = (flatten (outer 0)).map limit)
    (inner : Nat → Conjunction) (residual : ∀ i j, (inner i).holds j ↔ rest (plan j) i)
    (q : Nat → Nat → Prop) (cuts : Fin n → Cut)
    (first : ∀ i, First (flatten (inner i.val)) (cuts i))
    (bodies : ∀ i, Body (cuts i).size (Residual (cuts i) (q i.val))) :
    (evaluate (n := n) (P := fun i => Universal (inner i) (q i))
      (fun i => decideRange (inner i.val) (q i.val) (cuts i) (first i) (bodies i))).answer = true ↔
      ∀ i j, (outer j).holds i → q i j := by
  rw [nested n inner q cuts first bodies]
  have fixed (j : Nat) : (plan j).size = n := by
    have eq := stable _ _ (invariant j)
    rw [(selected ..).mpr (firstOuter j),(selected ..).mpr (firstOuter 0)] at eq
    exact (congrArg Prod.snd (Option.some.inj eq)).trans start
  have exactPremise (i j : Nat) : (outer j).holds i ↔ i < n ∧ (inner i).holds j := by
    rw [remove _ _ (firstOuter j),fixed,residual]
  exact ⟨fun h i j p => h i j ((exactPremise i j).mp p),
    fun h i j p => h i j ((exactPremise i j).mpr p)⟩

-- spec: logic.decide.range
theorem no_retry (a b : Nat) (q : Nat → Prop) (e : Evidence q)
    (missing : e ⟨[],.upper .lt (.outer a),[.upper .lt (.outer b)],a⟩ = none) :
    run (.both (.atom (.upper .lt (.outer a))) (.atom (.upper .lt (.outer b)))) q e =
      .error (.noBody ⟨[],.upper .lt (.outer a),[.upper .lt (.outer b)],a⟩) :=
  (errors ..).mpr ⟨(selected ..).mp rfl,missing⟩

-- spec: logic.decide.range
theorem independent (j bound : Nat) :
    let later := Part.upper .lt (.later (fun _ => j))
    let self := Part.upper .le (.current (fun i => i + 1))
    let ok := Part.upper .ge (.outer bound)
    select (.nat (.both (.atom later) (.both (.atom self) (.atom ok)))) =
      .ok ⟨[later,self],ok,[],bound+1⟩ := rfl

-- spec: logic.decide.range
theorem earliest (a b : Nat) :
    let l := Part.upper .le (.outer a)
    let r := Part.upper .lt (.outer b)
    select (.nat (.both (.atom l) (.atom r))) = .ok ⟨[],l,[r],a+1⟩ := rfl

-- spec: logic.decide.range
theorem unbounded (n : Nat) :
    select (.nat (.atom (.other (fun i => n ≤ i)))) = .error .noUpper := rfl

-- spec: logic.decide.range
theorem below_first (xs : List Nat) :
    let prior := Part.other (fun _ => 0 < xs.length)
    let upper := Part.upper .lt (.dependent (fun _ => xs.headD 0))
    select (.nat (.both (.atom prior) (.atom upper))) = .error .noUpper := rfl

-- spec: logic.decide.range
def bound (n : Nat) : Part := .upper .lt (.outer n)

-- spec: logic.decide.range
def small (xs : List Nat) (i : Nat) := ∀ h : i < xs.length, xs[i] < 10

-- spec: logic.decide.range logic.decide.fn
def atIndex (xs : List Nat) (i : Nat) (h : i < xs.length) : Decision (small xs i) :=
  ⟨decide (xs[i] < 10),decide_eq_true_iff.trans ⟨fun lt _ => lt,fun all => all h⟩⟩

-- spec: logic.decide.range logic.decide.fn
def underBound (xs : List Nat) : Evidence (small xs)
  | ⟨[],p,[],n⟩ =>
    if hn : n = xs.length then
      some fun i =>
        let d := atIndex xs i.val (hn ▸ i.isLt)
        ⟨d.result,d.correct.trans ⟨fun ok _ => ok,fun h => h (by simp [rest,Premise])⟩⟩
    else none
  | _ => none

-- spec: logic.decide.range logic.decide.fn
theorem application (xs : List Nat) :
    let c := Conjunction.atom (bound xs.length)
    ∃ r, run c (small xs) (underBound xs) = .ok r ∧
      r.visits.map Prod.fst = List.range xs.length ∧
      (r.answer = true ↔ ∀ i (h : i < xs.length), xs[i] < 10) := by
  intro c
  let cut := Cut.mk [] (bound xs.length) [] xs.length
  have first : First (flatten c) cut := (selected ..).mp rfl
  have supplied : (underBound xs cut).isSome = true := by simp [underBound,cut]
  obtain ⟨body,ok⟩ := Option.isSome_iff_exists.mp supplied
  refine ⟨evaluate body,(executed ..).mpr ⟨cut,first,body,ok,rfl,correct c _ cut first body⟩,
    indices body,?_⟩
  rw [correct c _ cut first body]
  exact ⟨fun h i lt => h i lt lt, fun all i _ => all i⟩

-- spec: logic.decide.range
def zero (xs : List Nat) (i : Nat) := ∀ h : i < xs.length, xs[i] = 0

-- spec: logic.decide.range
def suffix (xs : List Nat) (a : Nat) :
    Body xs.length (Residual ⟨[.other (fun i => a ≤ i)],bound xs.length,[],xs.length⟩ (zero xs)) :=
  fun i => ⟨decide (a ≤ i.val → xs[i.val] = 0),by
    rw [decide_eq_true_iff]
    have rem : rest ⟨[.other (fun i => a ≤ i)],bound xs.length,[],xs.length⟩ i.val ↔ a ≤ i.val :=
      by simp [rest,Premise,Part.holds]
    exact ⟨fun h prior _ => h (rem.mp prior),fun h prior => h (rem.mpr prior) i.isLt⟩⟩

-- spec: logic.decide.range
theorem from_index (xs : List Nat) (a : Nat) :
    (evaluate (suffix xs a)).answer = true ↔ ∀ i (h : i < xs.length), a ≤ i → xs[i] = 0 := by
  let c := Conjunction.chain (fun i => a ≤ i) (bound xs.length)
  let cut := Cut.mk [.other (fun i => a ≤ i)] (bound xs.length) [] xs.length
  have first : First (flatten c) cut := (selected ..).mp rfl
  rw [correct c (zero xs) cut first (suffix xs a)]
  exact ⟨fun h i lt lo => h i ⟨lo,lt⟩ lt,fun all i pair lt => all i lt pair.1⟩

end Reference.Validity.RangeCases
