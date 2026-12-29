import Reference.Validity.AliasAccess
import Reference.Validity.BundleReaders

/-! Typed projections for shared contracts, payloads, comparisons, guarded matches and re-assignment through a parent. A different projection can give a concrete counterexample to a proposed postcondition without invalidating the loan. -/
namespace Reference.Validity.AliasFields
open AliasFocus AliasStep
open SepCases (solve)
open YieldExamples (a b)

-- spec: values.alias
abbrev Pair (V : Type) := Option V × Option V

-- spec: values.alias
def fields (V : Type) : Layout (Pair V) V
  | [.field 0] => first _ _
  | _ => second _ _

-- spec: values.alias
def read (x y : V) := AliasStep.stage solve [] 0 .shared (fields V) (some x,some y)

-- spec: values.alias
theorem selected (y : Nat) :
    (read 42 y).check (.through a.path (.look .argument)) =
      .ok ⟨(some 42,some y),some 42⟩ := rfl

-- spec: values.alias
theorem projection (x y : V) :
    (read x y).check (.through a.path (.value true)) =
      .ok ⟨(some x,some y),some x⟩ := rfl

-- spec: values.alias
theorem wrong_field (different : x ≠ y) :
    (read x y).check (.through b.path (.value true)) ≠
      .ok ⟨(some x,some y),some x⟩ := by
  intro eq
  have e : (read x y).check (.through b.path (.value true)) =
    .ok ⟨(some x,some y),some y⟩ := rfl
  exact different (Option.some.inj (congrArg Result.observed (Except.ok.inj (eq.symm.trans e))))

-- spec: values.alias
theorem ignored :
    (read 42 0).check (.through b.path (.look .argument)) =
      .ok ⟨(some 42,some 0),some 0⟩ ∧ (0 : Nat) ≠ 42 := ⟨rfl,by decide⟩

-- spec: values.alias
theorem payload :
    (read 7 42).check (.through a.path (.look .matchArm)) =
      .ok ⟨(some 7,some 42),some 7⟩ ∧ (7 : Nat) ≠ 42 := ⟨rfl,by decide⟩

-- spec: values.alias values.alias.fixed
theorem compare (n : Nat) :
    let test := AliasStep.stage solve [⟨a,.write⟩] 0 .exclusive (fields Nat) (some 1,some n)
    test.check (.through b.path (.look .comparison)) =
      .ok ⟨(some 1,some n),some n⟩ ∧
    test.check (.through a.path (.look .matchArm)) = .error () ∧
    (AliasStep.stage solve [] 0 .exclusive (fields Nat) (some 1,some n)).check
      (.through a.path (.assign (if n = 7 then 42 else 12))) =
      .ok ⟨(some (if n = 7 then 42 else 12),some n),none⟩ := ⟨rfl,rfl,rfl⟩

-- spec: values.alias values.alias.fixed
theorem write_through (x y z : V) :
    (AliasStep.stage solve [] 0 .exclusive (fields V) (some x,some y)).check
      (.through a.path (.mutate .argument (fun _ => z))) =
        .ok ⟨(some z,some y),some x⟩ := rfl

-- spec: values.alias values.alias.exclusive
theorem readers (x : Nat) :
    (BundleCall.stage (BundleReaders.second x) (.block 2)).check [.usePart 0,.endOf (.block 2)] =
      .ok (.ended [(RestChecks.addr 0,x)] (RestAccess.live (BundleReaders.first x).parent) []) ∧
    (AliasGuard.stage solve (RestAccess.live (BundleReaders.first x).parent)).check
      (.current .runtime ⟨a,.write⟩) = .error () :=
  ⟨(BundleReaders.two x).1,rfl⟩

end Reference.Validity.AliasFields
