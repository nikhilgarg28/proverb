import Reference.Validity.SimplifyChoice

/-! A path charges one equation for all its occurrences. The bound
counts even the last equation of a cycle. A successful result has
a path and cannot stop short while any rewrite is possible. -/
namespace Reference.Validity.RewriteBudget
open StrategyTerm StrategySwap StrategyFind StrategyOpen

-- spec: logic.strategy.steps logic.eq.replace
inductive Path (f : Lookup) : Source → List Equation → Source → Prop where
  | done : Path f t [] t
  | step : First f (order t) (some e) → Every e t u → Path f u es v →
      Path f t (e :: es) v

-- spec: logic.strategy.steps
structure Result where
  out : Source
  trace : List Equation

-- spec: logic.strategy.steps logic.eq.replace
def Valid (f : Lookup) (fuel : Nat) (t : Source) (r : Result) :=
  Path f t r.trace r.out ∧ r.trace.length ≤ fuel ∧
  (r.trace.length = fuel ∨ ∀ a ∈ order r.out, f a = none)

-- spec: logic.strategy.steps logic.eq.replace
def run (f : Lookup) : Nat → Source → Result
  | 0,t => ⟨t,[]⟩
  | n+1,t =>
    match seek f t with
    | none => ⟨t,[]⟩
    | some e =>
      let r := run f n (replace e t)
      ⟨r.out,e :: r.trace⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem valid (f : Lookup) (fuel : Nat) (t : Source) : Valid f fuel t (run f fuel t) := by
  induction fuel generalizing t with
  | zero => exact ⟨.done,Nat.le_refl _,.inl rfl⟩
  | succ n ih =>
    rw [run]
    cases h : seek f t with
    | none => exact ⟨.done,Nat.zero_le _,.inr ((none_iff ..).mp h)⟩
    | some e =>
      obtain ⟨path,le,stop⟩ := ih (replace e t)
      exact ⟨.step ((found ..).mp h) ((replaced ..).mp rfl) path,
        Nat.succ_le_succ le,stop.imp_left (congrArg Nat.succ)⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem forced (f : Lookup) (t u : Source) (es : List Equation)
    (path : Path f t es u) (fuel : Nat) (bound : es.length ≤ fuel)
    (stop : es.length = fuel ∨ ∀ a ∈ order u, f a = none) :
    run f fuel t = ⟨u,es⟩ := by
  induction path generalizing fuel with
  | done =>
    cases fuel with
    | zero => rfl
    | succ n =>
      have none := (none_iff ..).mpr (stop.resolve_left (Nat.succ_ne_zero n).symm)
      rw [run,none]
  | step first changed _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ n =>
      rw [run,(found ..).mpr first]
      dsimp only
      rw [(replaced ..).mpr changed,ih n (Nat.le_of_succ_le_succ bound)
        (stop.imp_left Nat.succ.inj)]

-- spec: logic.strategy.steps logic.eq.replace
theorem exact_run (f : Lookup) (fuel : Nat) (t : Source) (r : Result) :
    run f fuel t = r ↔ Valid f fuel t r :=
  ⟨fun h => h ▸ valid f fuel t,fun h => forced _ _ _ _ h.1 _ h.2.1 h.2.2⟩

-- spec: logic.strategy.steps logic.eq.replace
def stage (f : Lookup) (fuel : Nat) : Stage Source Result Empty :=
  ⟨Valid f fuel,fun _ _ => False,fun t => .ok (run f fuel t),
    fun t r => by simp only [Except.ok.injEq,exact_run],fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem truth (m : Meaning) (f : Lookup) (law : Lawful m f)
    (t u : Source) (es : List Equation) (path : Path f t es u) :
    m.holds t ↔ m.holds u := by
  induction path with
  | done => exact Iff.rfl
  | step first changed _ ih =>
    exact (preserves m f law _ _ (.rewrite first changed)).trans ih

-- spec: logic.strategy.steps
theorem idle (f : Lookup) (n : Nat) (t : Source) :
    run f (n+1) t = ⟨t,[]⟩ ↔ ∀ a ∈ order t, f a = none := by
  rw [exact_run]
  exact ⟨fun h => h.2.2.resolve_left (Nat.succ_ne_zero n).symm,
    fun h => ⟨.done,Nat.zero_le _,.inr h⟩⟩

-- spec: logic.strategy.steps
theorem exhausted (f : Lookup) (fuel : Nat) (t a : Source)
    (mem : a ∈ order (run f fuel t).out) (more : f a ≠ none) :
    (run f fuel t).trace.length = fuel :=
  (valid f fuel t).2.2.resolve_right fun all => more (all a mem)

end Reference.Validity.RewriteBudget
