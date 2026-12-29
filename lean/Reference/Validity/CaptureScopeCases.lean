import Reference.Validity.CaptureContext
import Reference.Validity.CaptureFactCases

/-! Local identity 1 is the permission Abort, 2 is limit and
3 and 4 are the two callback parameters. In the proof example
7 and 9 correspond to the index and the array in CaptureFactCases. -/
namespace Reference.Validity.CaptureScopeCases
open CaptureScope CaptureAccess CaptureContext

-- spec: fn.capture.all
def emptyWorld : World := ⟨[],[]⟩

-- spec: fn.capture.all
def caller : World := ⟨[.runtime 2,.permission 1],[]⟩

-- spec: fn.capture.all
def limit : Import := .direct (.runtime 2)

-- spec: fn.capture.all
def abort : Import := .typed [.permission 1] 1

-- spec: fn.capture.all
def outer : Layer := ⟨some [limit,abort],[.runtime 3],[],[],emptyWorld⟩

-- spec: fn.capture.all
def without : Layer := { outer with captures := some [limit] }

-- spec: fn.capture.all
def inner : Layer := ⟨some [limit,.direct (.runtime 3),abort],[.runtime 4],[],[],emptyWorld⟩

-- spec: fn.capture.all
def requests : List Use := [.direct (.runtime 3),.direct (.runtime 2),.permission [1]]

-- spec: fn.capture.all
theorem nested :
    (pipeline [outer,inner] requests).check caller =
      .ok ⟨[.runtime 2,.runtime 3,.permission 1,.runtime 4],[]⟩ := by cbv

-- spec: fn.capture.all
theorem skipped :
    (pipeline [without,inner] requests).check caller = .error (.inl ()) := by cbv

-- spec: fn.capture.all
theorem missing_permission :
    (pipeline [without] [.permission [1]]).check caller = .error (.inr ()) := by cbv

-- spec: fn.capture.all
theorem missing_fact :
    let layer : Layer := ⟨some [.direct (.runtime 9),.direct (.runtime 7)],
      [.runtime 3],[],[],emptyWorld⟩
    (pipeline [layer] [.hole [8]]).check ⟨[.runtime 9,.runtime 7,.fact 8],[]⟩ =
      .error (.inr ()) := by cbv

-- spec: fn.capture.all
theorem logical :
    let l := { outer with captures := none }
    let s : World := ⟨[.logical 0],[.generic 3,.key 4,.item 5]⟩
    (pipeline [l,l] [.global (.generic 3),.global (.key 4),.global (.item 5)]).check s =
      .ok ⟨[.runtime 3],s.globals⟩ ∧
    (pipeline [l] [.direct (.logical 0)]).check s = .error (.inr ()) := by cbv

-- spec: fn.capture.all fn.capture.fact
theorem proved_here :
    let l := withFacts (fun _ => 11) (fun _ => [.fact 8])
      [CaptureFactCases.known] { outer with captures := some [.direct (.runtime 7)] }
    let s : World := ⟨[.runtime 7,.fact 8],[]⟩
    (pipeline [l] [.hole [11]]).check s = .ok ⟨[.runtime 7,.fact 11,.runtime 3],[]⟩ ∧
    (pipeline [l] [.hole [8]]).check s = .error (.inr ()) ∧
    (pipeline [l] [.hole [11]]).check ⟨[.runtime 7],[]⟩ = .error (.inl ()) := by cbv

-- spec: fn.capture.all fn.closure.needs fn.closure.needs.method
theorem amended :
    let q : UnitOperand.Need := ⟨.atom (.permission 1),.read⟩
    let c := ClosureOwn.inheritAll [3] [.fact 8]
    let l := method (fun _ => 1) c [⟨none,q⟩]
      { without with parameters := [], introduced := ⟨[.logical 6],[]⟩ }
    (pipeline [l] [.permission [1],.hole [8],.direct (.logical 6)]).check ⟨[.runtime 2],[]⟩ =
      .ok ⟨[.runtime 2,.runtime 3,.fact 8,.permission 1,.logical 6],[]⟩ ∧
    (pipeline [l,inner] requests).check ⟨[.runtime 2],[]⟩ =
      .ok ⟨[.runtime 2,.runtime 3,.permission 1,.runtime 4],[]⟩ := by cbv

end Reference.Validity.CaptureScopeCases
