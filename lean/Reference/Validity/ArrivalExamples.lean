import Reference.Validity.ArrivalStack

/-! Ownership projections of the join programs. An absent predecessor
has already returned. A moved predecessor still reaches the join.
The by-value enum projection starts after arm selection. -/
namespace Reference.Validity.ArrivalExamples
open ArrivalShape ArrivalMerge ArrivalPlan ArrivalAccess

-- spec: values.open.join
def free : Policy := ⟨.freeLocal,.plain⟩
-- spec: values.open.join
def tracked : Policy := ⟨.freeLocal,.own⟩
-- spec: values.open.join
def ticket : Policy := ⟨.freeLocal,.linear⟩
-- spec: values.open.join
def two : Edges := [some .moved,some .whole]
-- spec: values.open.join
def first : Shape := .opened [.moved,.whole]
-- spec: values.open.join
def noValue : Plan := ⟨some .moved,[.skip,.skip]⟩

-- spec: values.open.join
theorem reinitialized :
    check free two = .ok noValue ∧ run false [.initialize,.read] = .ok true := ⟨rfl,rfl⟩
-- spec: values.open.join
theorem unused :
    check free two = .ok noValue ∧ run false [.finish] = .ok false := ⟨rfl,rfl⟩
-- spec: values.open.join
theorem read :
    check free two = .ok noValue ∧ run false [.read] = .error () ∧
    run false [.borrow] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: values.open.join elab.join
theorem by_tag :
    check ticket [none,some .whole,some .whole] =
      .ok ⟨some .whole,[.skip,.skip,.skip]⟩ ∧
    check ticket [some .moved,some .moved] = .ok noValue := ⟨rfl,rfl⟩
-- spec: values.open.join elab.join
theorem returning :
    check ticket [none,some .whole] = .ok ⟨some .whole,[.skip,.skip]⟩ ∧
    check ticket [some .whole,some .whole] = .ok ⟨some .whole,[.skip,.skip]⟩ ∧
    check ticket [none,none] = .ok ⟨none,[.skip,.skip]⟩ := ⟨rfl,rfl,rfl⟩
-- spec: values.open.join ops.using.deed
theorem gone : check ticket two = .error .linear := rfl
-- spec: values.open.join elab.join
theorem arm : check ticket [none,some .whole,some .moved] = .error .linear := rfl
-- spec: values.open.join elab.join
theorem reaches : check ticket [some .moved,some .whole] = .error .linear := rfl
-- spec: values.open.join elab.join
theorem short_circuit :
    check ticket [some .whole,some .moved] = .error .linear ∧
    check ticket [some .whole,some .whole] = .ok ⟨some .whole,[.skip,.skip]⟩ := ⟨rfl,rfl⟩

-- spec: values.open.join
theorem matching :
    check tracked [some first,some first] = .ok ⟨some first,[.skip,.skip]⟩ := rfl
-- spec: values.open.join
theorem before_jump :
    check tracked two = .ok ⟨some .moved,[.skip,.own]⟩ ∧
    check ⟨.freeLocal,.supplied⟩ two = .ok ⟨some .moved,[.skip,.supplied]⟩ := ⟨rfl,rfl⟩
-- spec: values.open.join
theorem after_jump :
    check tracked [some .whole,some .moved] = .ok ⟨some .moved,[.own,.skip]⟩ ∧
    run false [.byValue] = .error () := ⟨rfl,rfl⟩
-- spec: values.open.join
theorem partial_record :
    check tracked [some first,some .whole] = .error .disagreement ∧
    check free [some first,some (.opened [.whole,.moved])] = .error .disagreement ∧
    check ⟨.field,.plain⟩ two = .error .disagreement ∧
    check ⟨.borrowed,.own⟩ two = .error .disagreement ∧
    check ⟨.heldLocal,.plain⟩ two = .error .disagreement := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: values.open.join
theorem stack_full :
    ArrivalStack.label false [⟨true,true⟩,⟨true,true⟩] = .ok true ∧
    ArrivalStack.read (fun _ => false)
      [fun _ => ⟨true,true⟩,fun _ => ⟨true,true⟩] [1,2] = .ok () := ⟨rfl,rfl⟩
-- spec: values.open.join
theorem stack_missing :
    ArrivalStack.label false [⟨false,false⟩,⟨true,true⟩] = .ok false ∧
    ArrivalStack.read (fun _ => false)
      [fun k => ⟨k == 1,true⟩,fun _ => ⟨true,true⟩] [1,2] = .error () ∧
    ArrivalStack.label true [⟨true,false⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: values.open.join
theorem generic_enum :
    check ⟨.freeLocal,.supplied⟩ [some .moved,some .moved] = .ok noValue ∧
    run false [.byValue] = .error () := ⟨rfl,rfl⟩

end Reference.Validity.ArrivalExamples
