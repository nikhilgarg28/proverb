import Proverb.PropCases

open Proverb.PropCases

private def direct (n : Nat) : Arm := .condition (n = 0)
private def via (n : Nat) : Arm := .witness Nat fun i =>
  .witness (Fin (i + 1)) fun j => .condition (n = i + j.val)

private def choices (n : Nat) : List Arm := [direct n, via n]

-- The alternatives can overlap. Each constructor still needs its own evidence.
example : holds (choices 0) := introduce .here rfl
example : holds (choices 0) := introduce (.there .here) ⟨0, ⟨0, by decide⟩, rfl⟩
example : holds (choices 2) := introduce (.there .here) ⟨1, ⟨1, by decide⟩, rfl⟩
example : holds (choices 2) := by
  fail_if_success exact introduce (.there .here) ⟨1, ⟨0, by decide⟩, rfl⟩
  exact introduce (.there .here) ⟨1, ⟨1, by decide⟩, rfl⟩

-- Both handlers prove the same proposition. Each witness and the exact arm
-- evidence are in scope, including the dependency of j's type on i.
example (n : Nat) (h : holds (choices n)) : n = 0 ∨ ∃ i j : Nat, n = i+j :=
  eliminate (choices n) h ⟨Or.inl, (fun i j eq => Or.inr ⟨i, j.val, eq⟩), True.intro⟩

example (n : Nat) (h : holds (choices n)) : True := by
  fail_if_success exact eliminate (choices n) h ⟨(fun _ => True.intro), True.intro⟩
  exact eliminate (choices n) h ⟨(fun _ => True.intro), (fun _ _ _ => True.intro), True.intro⟩

example (n : Nat) (_h : holds (choices n)) : Nat := by
  fail_if_success exact eliminate (choices n) _h (goal := Nat) ⟨(fun _ => 0), (fun i _ _ => i), True.intro⟩
  fail_if_success exact match _h with
    | .inl _ => 0
    | .inr (.inl ⟨i, _, _⟩) => i
    | .inr (.inr impossible) => False.elim impossible
  exact 0

example (h : holds []) : False := eliminate [] h True.intro

example (n : Nat) (h : encoded (choices n)) : holds (choices n) :=
  (encoded_iff (choices n)).1 h

private def zeroVia (n : Nat) : List Arm := [
  .witness Nat fun i => .evidence (n = i) fun _ => .condition (i = 0)]

example : encoded (zeroVia 0) := (encoded_iff _).2 (introduce .here ⟨0, rfl, rfl⟩)
example (n : Nat) (h : encoded (zeroVia n)) : n = 0 :=
  h (n = 0) (fun _i link zero => link.trans zero)

-- An opaque interface preserves the declaration even if two packages have
-- identical witnesses and arms. Clients need each declaration's own evidence.
private structure OrderedInterface (A : Type) where
  relation : A → A → Prop
  predicate : A → A → Prop
  pack : ∀ {x y}, relation x y → predicate x y
  inspect : ∀ {x y}, predicate x y → relation x y

private def orderInterface {A : Type} (relation : A → A → Prop) : OrderedInterface A := {
  relation, predicate := fun x y => encoded [.condition (relation x y)]
  pack := fun h _goal caseOrdered => caseOrdered h
  inspect := fun h => h _ id
}

private opaque firstOrder : OrderedInterface Nat := orderInterface (· ≤ ·)
private opaque secondOrder : OrderedInterface Nat := orderInterface (· ≤ ·)
example (x y : Nat) (h : firstOrder.predicate x y) : firstOrder.relation x y := firstOrder.inspect h
example (x y : Nat) (_h : firstOrder.predicate x y) : True := by
  fail_if_success have bad : secondOrder.predicate x y := _h
  exact True.intro

-- Positivity of a recursive premise is a separate admission problem. The
-- source arm with A ∧ Reachable(middle, finish) can give its conjunction as
-- two constructor arguments for kernel admission and form it again in cases.
private inductive Reachable : Nat → Nat → Prop where
  | same (start finish : Nat) (h : start = finish) : Reachable start finish
  | via (start middle finish : Nat) (step : start < middle)
      (rest : Reachable middle finish) : Reachable start finish

private theorem viaCondition {start middle finish : Nat}
    (h : start < middle ∧ Reachable middle finish) : Reachable start finish :=
  Reachable.via start middle finish h.1 h.2

private theorem matchReachable {start finish : Nat} {goal : Prop}
    (h : Reachable start finish) (same : start = finish → goal)
    (via : ∀ middle, start < middle ∧ Reachable middle finish → goal) : goal :=
  match h with
  | .same _ _ eq => same eq
  | .via _ middle _ step rest => via middle ⟨step, rest⟩

example : Reachable 0 1 := viaCondition (middle := 1) ⟨by decide, .same 1 1 rfl⟩

example {start finish : Nat} (h : Reachable start finish) :
    start = finish ∨ ∃ middle, start < middle ∧ Reachable middle finish :=
  matchReachable h Or.inl (fun middle condition => Or.inr ⟨middle, condition⟩)


open Lean in
/-- Check that the kernel accepts a positive recursive field and rejects the
same reference moved into an implication hypothesis. -/
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let name := `ProverbPropAdmission
  let self := Expr.const name []
  let arrow (p q : Expr) := Expr.forallE `arg p q .default
  let admit (premise : Expr) := env.addDeclCore 0 0 (.inductDecl [] 0 [{
    name, type := .sort .zero, ctors := [{name := name ++ `intro, type := arrow premise self}]}] false) none
  unless (admit self).isOk do throw (IO.userError "a positive recursive field was rejected")
  if (admit (arrow self (.const `False []))).isOk then
    throw (IO.userError "a negative recursive field was accepted")
  IO.println "proposition witnesses, proof-only elimination, and recursive polarity controls passed"
