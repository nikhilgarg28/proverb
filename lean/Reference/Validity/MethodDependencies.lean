import Reference.Validity.MethodCases

/-! The declaration is checked even when dispatch will always use an
override. A known call through an alias has its resolved destination.
The treatment of a value that is only stored is left parametric. -/
namespace Reference.Validity.MethodDependencies
open MethodDefault MethodSchedule MethodCases SignatureSchedule
open LawCases (pair ordinary relay fixed arg simple job)
open CheckedRecursion (Problem)

-- spec: gen.trait.default core.check.generic-logic
def two : Library
  | 1 => some {template with declared.key := 1}
  | 0 => some template
  | _ => none

-- spec: gen.trait.default core.check.generic-logic
def both := result (run body two) (start two [0,1])

-- spec: gen.trait.default core.check.generic-logic
theorem mutual_calls :
    MethodReuse.review two ordinary both (pair false false) = .ok false ∧
    MethodReuse.review two ordinary both (pair false true) = .ok false ∧
    CycleCases.diagnose (pair false true) = .ok [0] :=
  ⟨rfl,rfl,CycleCases.alias_call.1⟩

-- spec: gen.trait.default core.check.generic-logic
theorem unused_reference (count : Bool) :
    MethodReuse.review two ordinary both (CycleCases.unusedPair count) =
      .ok (!count) := by
  cases count <;> rfl

-- spec: gen.trait.default core.check.generic-logic
theorem distinct :
    let q := relay (fixed 1) 1
    let direct := {q with refs := fun d => if d = 0 then [.member (fixed 1) 7] else []}
    MethodReuse.review library ordinary completed.saved q = .ok true ∧
    MethodReuse.review library ordinary completed.saved direct = .ok true ∧
    MethodReuse.review library ordinary completed.saved (relay arg 0) = .ok false :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.default core.check.generic-logic
theorem components :
    LawReview.review ordinary CycleCases.groups = .ok false ∧
    CycleCases.diagnose CycleCases.groups = .ok [0,4] := CycleCases.twice

-- spec: gen.trait.default core.check.generic-logic
theorem inherited :
    let q := simple (fun _ _ => .implementation none (some (job 7 0)))
      [job 7 0] (fun _ => [.member arg 0])
    let file := fun d => if d = 7 then "library/trait.prvb" else "library/main.prvb"
    LawReview.review ordinary q = .ok false ∧
    (CycleCases.diagnose q).map (fun ids => ids.filterMap fun i =>
      q.keys[i]?.map fun k => file k.decl) = .ok ["library/trait.prvb"] :=
  ⟨rfl,CycleCases.original⟩

-- spec: gen.trait.default core.check.generic-logic logic.fn.total
def natural (change : Bool) : Problem Nat Nat 1 :=
  ⟨fun x _ => x,fun _ x y => y = if change then x + 1 else x,
    ⟨true,fun _ => .other⟩,⟨0,fun i => if change then .computed else .matched i []⟩,[],.inferred⟩

-- spec: gen.trait.default core.check.generic-logic logic.fn.total
def measured : Problem Nat Nat 1 :=
  {natural false with
    method := .declared ⟨[0],.natural (fun xs => xs.headD 0)⟩
      ⟨fun _ => .missing,fun _ => .missing⟩}

-- spec: gen.trait.default core.check.generic-logic logic.fn.total
def nullary : Problem Unit Nat 0 :=
  ⟨fun _ i => Fin.elim0 i,fun _ _ _ => True,⟨true,Fin.elim0⟩,
    ⟨0,Fin.elim0⟩,[],.inferred⟩

-- spec: gen.trait.default core.check.generic-logic logic.fn.total
def recursion {X : Type} {n : Nat} (problem : Problem X Nat n) :=
  let d : Library := fun k => if k = 7 then some {template with declared.key := 7} else none
  MethodReuse.review d ⟨ordinary.kernel,LawRecursion.stage fun _ => problem⟩
    (result (run body d) (start d [7])) LawRecursion.single

-- spec: gen.trait.default core.check.generic-logic logic.fn.total
theorem descent :
    recursion (natural false) = .ok false ∧ recursion (natural true) = .ok false ∧
    recursion measured = .ok false ∧ recursion nullary = .ok false :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.MethodDependencies
