import Reference.Validity.ClosureCallers
import Reference.Validity.ClosureHeader

/-! Scope projections of the closure-needs and generic Job cases.
The same index can identify a local, a method generic and a using key.
Only the free using key is retained in the closure. -/
namespace Reference.Validity.ClosureScopeCases
open ClosureBinders ClosureMentions ClosureEscape ClosureCallers
open EquationPattern (Expr)

-- spec: fn.closure.needs.about
def here : Scope := ⟨[1],[2],[3]⟩

-- spec: fn.closure.needs.about
def alive : Node := .both (.ref (.typeName 1)) (.ref (.key 3))

-- spec: fn.closure.needs.about
def seat (ref : Name) : Node := .both (.ref (.typeName 1)) (.both .closed (.ref ref))

-- spec: fn.closure.needs.about ops.using.key
theorem handle :
    (pipeline here [3] [3]).check [alive] = .ok [3,3] := rfl

-- spec: fn.closure.needs.about
theorem captured :
    includeKeys here [3] [seat (.localVar 3)] = .error () := rfl

-- spec: fn.closure.needs.about
theorem parameter :
    includeKeys here [] [seat (.parameter 2)] = .error () := rfl

-- spec: fn.closure.needs.about ops.using.key
theorem leaves :
    (pipeline here [] []).check [alive] = .error (.inr ()) := rfl

-- spec: fn.closure.needs.about
theorem absent :
    scan here (.ref (.key 4)) = .error () ∧
    scan here (.ref (.typeName 2)) = .error () ∧
    scan here (.ref (.generic 1)) = .error () ∧
    scan here (seat (.generic 2)) = .ok [] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.closure.generics
def thread : Formal := ⟨.leaf (.typeName 7),[.leaf (.name 4)]⟩

-- spec: fn.closure.generics
def lifetime : Formal := ⟨.leaf (.typeName 8),[.leaf (.name 5)]⟩

-- spec: fn.closure.generics
def job := ClosureHeader.pipeline (fun _ => none) (.trait [thread])

-- spec: fn.closure.generics fn.closure.needs.about
theorem any_loan :
    (ClosureHeader.pipeline (fun _ => none) (.trait [lifetime])).check
      ⟨.brackets [1],.complete [3] [8],true⟩ = .ok (.generic [1] [(3,lifetime)] [8]) ∧
    includeKeys (extend here [(3,lifetime)] .needType) [] [seat (.generic 3)] = .ok [] ∧
    invoke (fun _ _ => true) [(3,lifetime)] [] [.leaf (.name 30)] =
      .ok ⟨[],[(3,.leaf (.name 30))]⟩ ∧
    invoke (fun _ _ => true) [(3,lifetime)] [] [.leaf (.name 31)] =
      .ok ⟨[],[(3,.leaf (.name 31))]⟩ := ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.closure.generics thread.start
theorem current :
    job.check ⟨.brackets [5],.complete [3] [],false⟩ = .ok (.generic [5] [(3,thread)] []) ∧
    (extend here [(3,thread)] .body).generics = [3,2] ∧
    invoke (fun _ _ => true) [(3,thread)] [] [.leaf (.name 9)] =
      .ok ⟨[],[(3,.leaf (.name 9))]⟩ := ⟨rfl,rfl,rfl⟩

-- spec: fn.closure.generics
theorem missing_list :
    job.check ⟨.angle,.complete [3] [],false⟩ = .ok .qualified ∧
    job.check ⟨.brackets [],.complete [3] [],false⟩ = .ok (.generic [] [(3,thread)] []) :=
  ⟨rfl,rfl⟩

-- spec: fn.closure.generics
theorem too_many :
    job.check ⟨.brackets [5],.complete [3,4] [],true⟩ = .error (.inr ()) := rfl

-- spec: fn.closure.generics
theorem bad_context :
    ClosureBinders.bind .closureType [⟨1,none⟩] = .error () ∧
    ClosureBinders.bind .unknown [⟨1,none⟩] = .error () ∧
    ClosureBinders.bind (.trait [thread]) [⟨1,some lifetime.bounds⟩] = .error () ∧
    ClosureBinders.bind (.trait [thread]) [⟨1,some thread.bounds⟩] = .ok [(1,thread)] ∧
    invoke (fun _ _ => false) [(3,thread)] [] [.leaf (.name 9)] = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.ClosureScopeCases
