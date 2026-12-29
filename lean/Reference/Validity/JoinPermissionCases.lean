import Reference.Validity.JoinHistoryCases
import Reference.Validity.RootPower

/-! Compare a consumed whole permission on a branch, on a continue,
and on a break. The fixture whose helper calls abort without a root
has an independent earlier error. Keep both checks visible. -/
namespace Reference.Validity.JoinPermissionCases
open JoinCases (start gone check decl)
open JoinLoop
open JoinHistoryCases (setup arm)
open JoinState

-- spec: elab.join core.check.loop
def owner := {decl [] with locals := [⟨0,⟨.freeLocal,.linear⟩⟩]}

-- spec: elab.join core.check.loop
def run (xs : List (Transfer Unit)) :=
  (JoinLoop.loop check ⟨1,owner,owner⟩ ⟨start,xs⟩).map fun r =>
    (r.top.rows,r.after.rows)

-- spec: elab.join core.check.loop
theorem borrows :
    run [⟨1,.again,start⟩,⟨1,.leave,start⟩,⟨1,.leave,start⟩] =
      .ok ([(0,some .whole)],[(0,some .whole)]) ∧
    run [⟨1,.leave,start⟩] = .ok ([(0,some .whole)],[(0,some .whole)]) := ⟨rfl,rfl⟩

-- spec: elab.join core.check.loop
theorem replaced :
    run [⟨1,.again,gone⟩,⟨1,.leave,start⟩] = .error () := rfl

-- spec: elab.join core.check.loop perm.root
theorem missing_root :
    RootPower.stage.check ⟨.stop .abort,[],[]⟩ = .error () ∧
    RootPower.stage.check ⟨.stop .abort,[.abort],[]⟩ = .ok (.stop .abort) ∧
    run [⟨1,.leave,start⟩,⟨1,.leave,gone⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: elab.join values.open.join
def transfer (xs : List (JoinOrigin.Arm (JoinSend.Site Unit))) :=
  (JoinSource.prepare {setup with locals := owner.locals} (fun _ => []) xs).map
    fun o => o.rows

-- spec: elab.join values.open.join core.check.loop
theorem drained :
    transfer [JoinHistoryCases.gone,JoinHistoryCases.gone] = .ok [(0,some .moved)] ∧
    run [⟨1,.leave,gone⟩] = .ok ([(0,some .whole)],[(0,some .moved)]) ∧
    transfer [arm 1 0 0 [] .returned,arm 2 0 0 []] = .ok [(0,some .whole)] :=
  ⟨rfl,rfl,rfl⟩

-- spec: elab.join values.open.join
theorem one_arm :
    transfer [JoinHistoryCases.gone,arm 2 0 0 []] = .error () := rfl

-- spec: elab.join core.check.loop
theorem no_second_pass :
    run [⟨1,.again,gone⟩] = .error () := rfl

end Reference.Validity.JoinPermissionCases
