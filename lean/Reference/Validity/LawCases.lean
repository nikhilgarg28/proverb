import Reference.Validity.LawRecursion

/-! Symbolic jobs for the generic-core, gen-trait and logic-fn
dependency judgments. Declaration keys stand for resolved identities
across files. The ordinary stages succeed except where varied explicitly.
Job 0 is the original logical member, 1 is a helper or second member.
Evidence 0 belongs to Self, 1 to a different resolved receiver. -/
namespace Reference.Validity.LawCases
open WitnessRoute LawTarget LawReference LawGraph LawAdmission LawReview

-- spec: core.check.generic-logic
def ordinary : Checks :=
  ⟨CheckedCases.gate fun _ => true,CheckedCases.gate fun _ => true⟩

-- spec: core.check.generic-logic
def arg : Route := ⟨.argument 0,[]⟩

-- spec: core.check.generic-logic
def fixed (i : Nat) : Route := ⟨.supplied i,[]⟩

-- spec: core.check.generic-logic
def job (d i : Nat) : Key := ⟨d,[i]⟩

-- spec: core.check.generic-logic
def simple (members : Nat → Nat → Slot) (ks : List Key) (refs : Nat → List Ref) : Plan :=
  ⟨⟨fun _ _ => none,members⟩,ks,refs⟩

-- spec: core.check.generic-logic
def relay (actual : Route) (receiver : Nat) : Plan :=
  simple (fun d _ => if d = 0 then .template (some (job 0 0))
                      else .implementation (some (job 2 d)) (some (job 0 d)))
    [job 0 0,job 1 receiver,job 2 1] fun
      | 0 => [.helper 1 [actual]]
      | 1 => [.member arg 7]
      | _ => []

-- spec: core.check.generic-logic
theorem wrapper :
    review ordinary (relay (fixed 1) 1) = .ok true ∧
    review ordinary (relay arg 0) = .ok false ∧
    review ordinary (relay arg 1) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
theorem distinct :
    let p := relay (fixed 1) 1
    let direct := {p with refs := fun d => if d = 0 then [.member (fixed 1) 7] else []}
    review ordinary p = .ok true ∧ review ordinary direct = .ok true := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
def pair (required overrideBoth : Bool) : Plan :=
  simple (fun d m =>
      if d = 0 then .template (if m = 1 && required then none else some (job m 0))
      else .implementation (some (job (m+2) 1)) (if required then none else some (job m 1)))
    ([job 0 0] ++ (if required then [] else [job 1 0]) ++
      (if overrideBoth then [job 2 1,job 3 1] else [job 3 1])) fun
      | 0 => [.member arg 1]
      | 1 => [.member arg 0]
      | _ => []

-- spec: core.check.generic-logic gen.trait.default
theorem required :
    review ordinary (pair true false) = .ok true ∧
    review ordinary (pair false false) = .ok false ∧
    review ordinary (pair false true) = .ok false := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
theorem unused :
    let p := pair false false
    review ordinary {p with keys := [job 0 0,job 1 0]} = .ok false := rfl

-- spec: core.check.generic-logic
theorem inherited :
    let p := simple (fun _ _ => .implementation none (some (job 0 0)))
      [job 0 0] (fun _ => [.member arg 0])
    review ordinary p = .ok false ∧
    build p = .ok [⟨0,0,.opening⟩] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem helper :
    review ordinary (relay arg 0) = .ok false ∧
    build (relay arg 0) = .ok [⟨0,1,.call⟩,⟨1,0,.opening⟩] := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem declarations :
    let p := simple (fun _ _ => .parameter) [job 0 0,job 1 0]
      (fun d => if d = 0 then [.earlier (job 1 0)] else [])
    review ordinary p = .ok true ∧
    review ordinary {p with keys := p.keys.reverse} = .ok true ∧
    review {ordinary with kernel := CheckedCases.gate (· != 1)} p = .ok false := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
def law : Plan :=
  simple (fun d m =>
      if d = 0 then .template (if m = 1 then some (job 0 0) else none)
      else if m = 1 then .implementation none (some (job 0 1))
      else .implementation (some (job 2 1)) none)
    [job 0 0,job 0 1,job 1 1,job 2 1] fun
      | 0 => [.member arg 0]
      | 1 => [.member arg 1]
      | _ => []

-- spec: core.check.generic-logic
theorem again :
    review ordinary law = .ok true ∧
    build law = .ok [⟨1,3,.opening⟩,⟨2,1,.opening⟩] ∧
    review ordinary {law with refs := fun d =>
      if d = 2 then [.helper 1 [arg]] else law.refs d} = .ok false := ⟨rfl,rfl,rfl⟩

-- spec: core.check.generic-logic
theorem dependent :
    let p := {law with keys := job 3 1 :: law.keys, refs := fun d =>
      if d = 2 then [.earlier (job 3 1)] else law.refs d}
    review ordinary p = .ok true ∧
    review ordinary {p with keys := p.keys.reverse} = .ok true := ⟨rfl,rfl⟩

end Reference.Validity.LawCases
