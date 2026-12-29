import Reference.Validity.JoinCoupling
import Reference.Validity.ArrivalAccess

/-! Resolved Core sites of the three plain-local fixtures. The nominal
type and access tokens are already checked in the source context.
The explicit test judgment accepts an argument only at its recorded
type. No equality proof search is built into the jump rule. -/
namespace Reference.Validity.JoinCases
open JoinFrame JoinState JoinHead JoinJump JoinChecked JoinResume VersionPath

-- spec: core.check.join core.check.loop
def check (ty value : Term) : Stage Unit Unit Unit :=
  Stage.ofDecision (fun _ => if ty = value then Except.ok (ε := Unit) () else .error ())
    (fun _ _ => ty = value)
    (by rintro _ ⟨⟩; rw [guard_success]; simp)

-- spec: core.check.join core.check.loop
def root : Place := ⟨0,[]⟩
-- spec: core.check.join core.check.loop
def x : Place := ⟨0,[0]⟩
-- spec: core.check.join core.check.loop
def y : Place := ⟨0,[1]⟩

-- spec: core.check.join core.check.loop
def point (a b : Nat) : Store :=
  ⟨fun p => some (if p = x then .rigid a else if p = y then .rigid b else
    .app (.rigid a) (.rigid b)),fun _ => 8,fun _ => 2⟩

-- spec: core.check.join core.check.loop
def layout : Layout := ⟨fun p => if p.path = [] then some 8 else some 2,[]⟩

-- spec: core.check.join core.check.loop
def decl (ws : List Place) : Decl :=
  ⟨layout,⟨point 0 1,[root,x,y]⟩,[⟨0,⟨.freeLocal,.plain⟩⟩],⟨ws,[]⟩⟩

-- spec: core.check.join core.check.loop
def edge (store : Store) (args : List Term := []) : Edge Unit :=
  ⟨⟨store,args,()⟩,fun _ => none⟩

-- spec: core.check.join core.check.loop
def start := edge (point 0 1)
-- spec: core.check.join core.check.loop
def gone := edge {(point 0 1) with contents := fun _ => none}
-- spec: core.check.join core.check.loop
def partialEdge : Edge Unit := {gone with opened := fun _ => some [.whole,.moved]}

-- spec: core.check.join
def use (us : List ArrivalAccess.Use) : Stage Interface Bool Unit :=
  let free := fun i : Interface =>
    match i.read root with
    | .available (.original none) => false
    | .available _ => true
    | _ => false
  Stage.ofDecision (fun i => ArrivalAccess.run (free i) us)
    (fun i => ArrivalAccess.History (free i) us) (fun i => ArrivalAccess.ran (free i) us)

-- spec: core.check.join
def after (us : List ArrivalAccess.Use) :=
  (atJoin check (decl []) (use us)).check [gone,start]

-- spec: core.check.join values.open.join
theorem reinitialize : after [.initialize,.read] = .ok true := rfl

-- spec: core.check.join values.open.join
theorem unused : after [.finish] = .ok false := rfl

-- spec: core.check.join values.open.join
theorem read_missing : after [.read] = .error (.inr ()) ∧
    after [.borrow] = .error (.inr ()) ∧ after [.byValue] = .error (.inr ()) :=
  ⟨rfl,rfl,rfl⟩

-- spec: core.check.join core.check.loop
def readAt (site : Site) (es : List (Edge Unit)) (p : Place) : Except Unit Observation := do
  let o ← run check site (decl []) es
  return (view (decl []) o).read p

-- spec: core.check.join core.check.loop
theorem parts :
    readAt .ordinary [partialEdge,partialEdge] x = .ok (.component (some ⟨x,2⟩)) ∧
    readAt .ordinary [partialEdge,partialEdge] y = .ok (.component none) ∧
    readAt .ordinary [partialEdge,start] root = .error () ∧
    readAt .exit [partialEdge,partialEdge] root = .error () ∧
    readAt .top [start,gone] root = .error () ∧
    readAt .exit [start,gone] root = .ok .unavailable ∧
    readAt .exit [] root = .ok .unreachable := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.join core.check.loop
theorem no_variable :
    run check .ordinary (decl [root]) [start,gone] = .error () ∧
    run check .exit (decl [root]) [gone] = .error () ∧
    run check .ordinary (decl [x]) [partialEdge] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: core.check.join core.check.loop
theorem restricted :
    run check .ordinary {(decl []) with locals := [⟨0,⟨.freeLocal,.linear⟩⟩]}
      [gone,start] = .error () ∧
    run check .ordinary {(decl []) with locals := [⟨0,⟨.freeLocal,.own⟩⟩]}
      [gone,start] = .error () := ⟨rfl,rfl⟩

end Reference.Validity.JoinCases
