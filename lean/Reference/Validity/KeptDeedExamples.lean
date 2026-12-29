import Reference.Validity.KeptDeedLoop

/-! The equality context below contains just the written evidence.
The Chain case updates the cursor first. The rest of the chain has
the new index. Neither an omitted permission nor a share at an old
index is evidence for it. -/
namespace Reference.Validity.KeptDeedExamples
open KeptDeedCheck KeptDeedBind KeptDeedTerms KeptDeedIndex
open VersionPath VersionRead JoinFactFresh FieldIndices

-- spec: logic.kept.deed
def solve (facts : List Pair) (p : Pair) : Except Unit Unit :=
  if facts.any (fun x => decide (x = p)) then .ok () else .error ()

-- spec: logic.kept.deed
theorem solved (facts : List Pair) (p : Pair) (u : Unit) :
    solve facts p = .ok u ↔ p ∈ facts := by
  cases u
  rw [solve,guard_success,and_iff_left rfl]
  simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right]

-- spec: logic.kept.deed
def context (facts : List Pair) : Solver :=
  Stage.ofDecision (solve facts) (fun p _ => p ∈ facts) (solved facts)

-- spec: logic.kept.deed
def start : Versions := fun _ => 0
-- spec: logic.kept.deed
def cursor : Place := ⟨1,[]⟩
-- spec: logic.kept.deed
def after := write cursor start
-- spec: logic.kept.deed
def chain : Template := ⟨1,[.ref cursor]⟩

-- spec: logic.kept.deed
def kept (id : Nat) (v : Versions) := update chain v id
-- spec: logic.kept.deed
def plain (v : Versions) (a : Operand) : Input := ⟨v,a,fun _ => context []⟩

-- spec: logic.kept.deed logic.kept logic.version
theorem advance :
    KeptDeedCheck.run chain (plain after (.present (kept 22 after))) =
      .ok ⟨none,kept 22 after⟩ ∧
    KeptDeedCheck.run chain (plain after (.present (kept 21 start))) =
      .error .incompatible := ⟨rfl,rfl⟩

-- spec: logic.kept.deed
theorem explicit :
    KeptDeedCheck.run chain (plain after .omitted) = .error .missing ∧
    KeptDeedCheck.run chain (plain after .moved) = .error .unavailable := ⟨rfl,rfl⟩

-- spec: logic.kept.deed
def share : Template := ⟨2,[.rigid 8,.rigid 9]⟩
-- spec: logic.kept.deed
def source : Value := ⟨17,2,[.rigid 7,.rigid 9]⟩

/-- The local table has the identities [a, value, b, value].
Only a and b differ. -/
-- spec: logic.kept.deed perm.index-eq
def change (facts : List Pair) :=
  KeptDeedCheck.run share ⟨start,.present source,fun _ => context facts⟩

-- spec: logic.kept.deed perm.index-eq perm.value
theorem forward :
    change [(0,2)] = .ok ⟨none,⟨17,2,[.rigid 8,.rigid 9]⟩⟩ := rfl

-- spec: logic.kept.deed perm.index-eq
theorem missing : change [] = .error .incompatible := rfl

-- spec: logic.kept.deed perm.index-eq
theorem both :
    let src := {source with indices := [.rigid 7,.rigid 10]}
    let give := fun ps => KeptDeedCheck.run share ⟨start,.present src,fun _ => context ps⟩
    give [(0,2)] = .error .incompatible ∧
    give [(1,3)] = .error .incompatible ∧
    give [(1,3),(0,2)] = .ok ⟨none,update share start 17⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.deed perm.index-eq
theorem shape :
    let give := fun a => KeptDeedCheck.run share ⟨start,.present a,fun _ => context [(0,2)]⟩
    give {source with head := 3} = .error .incompatible ∧
    give {source with indices := [.rigid 7]} = .error .incompatible := ⟨rfl,rfl⟩

-- spec: logic.kept.deed logic.kept.loop
def pass (back : Operand) : LoopExitBindings.Loop Nat KeptDeedLoop.Row :=
  ⟨fun _ => plain start (.present (kept 21 start)),
    [⟨.back,fun _ => plain after back,fun n => decide (n = 1)⟩,
     ⟨.broken,fun _ => plain after .omitted,fun _ => false⟩],[0,1]⟩

-- spec: logic.kept.deed logic.kept.loop
theorem loop :
    let stage := KeptDeedLoop.stage (fun _ => chain)
    stage.check (pass (.present (kept 22 after))) = .ok [1] ∧
    stage.check (pass (.present (kept 21 start))) = .error () ∧
    stage.check (pass .omitted) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.KeptDeedExamples
