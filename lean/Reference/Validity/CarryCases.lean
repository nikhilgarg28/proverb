import Reference.Validity.CarrySchedule
import Reference.Validity.CarryPermission
import Reference.Validity.LoopExitIterations
import Reference.Validity.KeptDeedExamples

/-! The kept-proof-of-an-element pair exercises a header, distinct
incoming proof terms, a preserved proof and two stale back edges.
The permission control advances a chain to a different cursor. -/
namespace Reference.Validity.CarryCases
open CarryParameter CarryLayout LoopExitBindings JoinFactFresh JoinFactExamples
open LoopExitEarlier (zero)
open LoopExitIterations (element inside)
open VersionRead VersionPath

-- spec: elab.kept
def header : CarryParameter.Top :=
  ⟨zero,fun a => if a = place 1 then some 8 else if a = place 3 then some 9 else none⟩

-- spec: elab.kept
def family (k : Nat) := if k = 0 then inside else element

-- spec: elab.kept
def here (ws later : List Nat) (id : Nat) : Site Nat Nat :=
  let saved := VersionPath.run zero (ws.map place)
  ⟨VersionPath.run saved (later.map place),fun k => ⟨id+k,read saved (family k)⟩⟩

-- spec: elab.kept
def enter := here [] [] 10

-- spec: elab.kept
def update : Arm Nat (Site Nat Nat) :=
  ⟨.back,here [1,3] [4] 20,fun k => decide (k < 2)⟩

-- spec: elab.kept
def same : Arm Nat (Site Nat Nat) :=
  ⟨.back,here [] [4] 10,fun _ => false⟩

-- spec: elab.kept
def leave : Arm Nat (Site Nat Nat) :=
  ⟨.broken,here [1,3] [1] 30,fun k => decide (k < 2)⟩

-- spec: elab.kept
def good : Input Nat Nat := ⟨enter,[update,same,leave],[0,1,2]⟩

-- spec: elab.kept
def layout : List (Column Nat Nat) :=
  [⟨0,read (version header) inside,10,[some 20,some 10,none]⟩,
   ⟨1,read (version header) element,11,[some 21,some 11,none]⟩]

-- spec: elab.kept
theorem indexed :
    emit family header good = .ok layout ∧
    emit family header {good with edges := [leave]} = .ok
      [⟨0,read (version header) inside,10,[none]⟩,
       ⟨1,read (version header) element,11,[none]⟩] ∧
    emit family header {good with edges := [same]} = .ok [] := ⟨rfl,rfl,rfl⟩

-- spec: elab.kept logic.version
theorem types :
    (issue family header good 1).parameter =
      .app (.app (.rigid 53) (.ref (place 3,9)))
        (.app (.app (.rigid 54) (.ref (place 2,0))) (.ref (place 1,8))) := rfl

-- spec: elab.kept
def stale : Input Nat Nat :=
  ⟨enter,[{update with site := here [3,1] [4,1] 20},
          {same with site := here [] [4,1] 10}],[1]⟩

-- spec: elab.kept logic.kept.loop
theorem missed :
    emit family header stale = .error .notReestablished ∧
    emit family header {good with edges := [update,{same with site := here [] [4,1] 10}]} =
      .error .notReestablished ∧
    emit family header {good with entry := here [] [1] 10} = .error .entryMismatch :=
  ⟨rfl,rfl,rfl⟩

-- spec: elab.kept
def schedule : CarrySchedule.Visits good :=
  ⟨[leave,same,update,same],by intro a; simp [good,or_comm,or_left_comm]⟩

-- spec: elab.kept
theorem permuted :
    CarrySchedule.inspect family header good schedule = .ok layout := rfl

open KeptDeedExamples (start chain after kept)
open CarryPermission (slot template)

-- spec: elab.kept logic.kept.deed
def chainLoop (v : Versions) : Input Unit Nat :=
  ⟨slot start (kept 21 start),
   [⟨.back,slot after (kept 22 v),fun _ => true⟩],[()]⟩

-- spec: elab.kept logic.kept.deed
theorem cursor :
    emit (template chain) header (chainLoop after) =
      .ok [⟨(),read (version header) (template chain ()),21,[some 22]⟩] ∧
    emit (template chain) header (chainLoop start) = .error .notReestablished :=
  ⟨rfl,rfl⟩

end Reference.Validity.CarryCases
