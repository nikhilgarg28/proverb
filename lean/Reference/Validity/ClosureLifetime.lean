import Reference.Validity.ClosureBlame

/-! The loan component of a receiving function's activation. Ordinary
state changes are allowed between invocations. The events refer to
resolved closure parameters. Calls supply no new permission operands.
Only the return of the receiving function releases the original loans. -/
namespace Reference.Validity.ClosureLifetime
open ClosureParameter ClosureBlame ModeInvocation BorrowPaths BorrowSearch

-- spec: fn.closure.needs.lent
inductive State where
  | live (saved : Activation)
  | returned

-- spec: fn.closure.needs.lent
inductive Event where
  | internal
  | invoke (argument : Nat) (extra : List Header)
  | finish

-- spec: fn.closure.needs.lent
inductive Step : State × Event → State → Prop where
  | internal : Step (.live f,.internal) (.live f)
  | invoke : Step (.live f,.invoke a []) (.live f)
  | finish : Step (.live f,.finish) .returned

-- spec: fn.closure.needs.lent
def step : State × Event → Except Unit State
  | (.live f,.internal) | (.live f,.invoke _ []) => .ok (.live f)
  | (.live _,.finish) => .ok .returned
  | _ => .error ()

-- spec: fn.closure.needs.lent
theorem stepped (x : State × Event) (y : State) : step x = .ok y ↔ Step x y := by
  constructor
  · rcases x with ⟨s,e⟩
    cases s with
    | returned => cases e <;> intro h <;> cases h
    | live f =>
      cases e with
      | invoke a xs => cases xs <;> intro h <;> cases h; exact .invoke
      | internal => intro h; cases h; exact .internal
      | finish => intro h; cases h; exact .finish
  · intro h; cases h <;> rfl

-- spec: fn.closure.needs.lent
def stage := Stage.ofDecision step Step stepped

-- spec: fn.closure.needs.lent
def run (s : State) : List Event → Except Unit State
  | [] => .ok s
  | a :: as =>
    match step (s,a) with
    | .error _ => .error ()
    | .ok t => run t as

-- spec: fn.closure.needs.lent
inductive Trace : State → List Event → State → Prop where
  | nil : Trace s [] s
  | next : Step (s,a) t → Trace t as u → Trace s (a :: as) u

-- spec: fn.closure.needs.lent
theorem executed (s : State) (as : List Event) (u : State) :
    run s as = .ok u ↔ Trace s as u := by
  constructor
  · induction as generalizing s with
    | nil => intro h; cases h; exact .nil
    | cons a as ih =>
      rw [run]
      cases h : step (s,a) with
      | error => intro x; cases x
      | ok t => exact fun yes => .next ((stepped ..).mp h) ((ih t) yes)
  · intro h
    induction h with
    | nil => rfl
    | next h _ ih => rw [run,(stepped ..).mpr h]; exact ih

-- spec: fn.closure.needs.lent
def schedule (s : State) := Stage.ofDecision (run s) (Trace s) (executed s)

-- spec: fn.closure.needs.lent gen.trait.perm.modes
theorem retained (ok : Trace (.live f) as t) :
    (Event.finish ∈ as ∧ t = .returned) ∨ (Event.finish ∉ as ∧ t = .live f) := by
  induction as with
  | nil => cases ok; simp
  | cons a as ih =>
    cases ok with
    | next h tail =>
      cases h with
      | internal | invoke => simpa using ih tail
      | finish =>
        cases tail with
        | nil => exact .inl ⟨List.mem_cons_self,rfl⟩
        | next bad => cases bad

-- spec: fn.closure.needs.lent
theorem repeated (f : Activation) (args : List Nat) :
    run (.live f) (args.map (fun i => .invoke i [])) = .ok (.live f) := by
  induction args with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,run,step]; exact ih

-- spec: fn.closure.needs.lent gen.trait.perm.modes fn.contract.sugar fn.contract.find.choice
theorem through_return (ok : (pipeline c hs).check xs = .ok f)
    (events : run (.live f) as = .ok (.live g)) :
    g = f ∧ ∃ lent direct, g.bindings = lent ++ direct ∧
      lent.map Binding.need = block 0 (g.loans.map Loan.header) ∧
      direct.map Binding.need = block (g.loans.map Loan.header).length hs ∧
      ∀ x ∈ lent, ∀ y ∈ direct, x.need.kind = .exclusive ∨ y.need.kind = .exclusive →
        x.place ≠ y.place := by
  rcases retained ((executed ..).mp events) with ⟨_,bad⟩ | ⟨_,eq⟩
  · cases bad
  · cases eq
    exact ⟨rfl,split_at ((applied ..).mp ok).2⟩

-- spec: fn.closure.needs.lent
theorem ends (f : Activation) (args : List Nat) :
    run (.live f) (args.map (fun i => .invoke i []) ++ [.finish]) = .ok .returned := by
  induction args with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.cons_append,run,step]; exact ih

end Reference.Validity.ClosureLifetime
