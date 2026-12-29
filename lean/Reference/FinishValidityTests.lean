import Reference.FinishCore
import Reference.FinishLogic
import Reference.FinishStraightValidity

namespace Reference.Shared.Sample
open Proverb.CoreSpec
set_option maxHeartbeats 1200000

private def bodyOf (input : Input) : Body Term SortOf :=
  match (program logic search input).result with
  | .accept body => body
  | _ => .absurd (.var "$no-body")

private def localInput : Input :=
  ⟨{}, {params := [], result := .int 32 false}, .bind "x" (.num 7 32 false) (.ret (.localVar "x"))⟩

private def renameSingleReturn (name : String) : Body Term SortOf → Body Term SortOf
  | .var x ty (.assign (.loc y) rhs (.ret (.copy (.loc z)) [])) =>
    if x == y && x == z then
      .var name ty (.assign (.loc name) rhs (.ret (.copy (.loc name)) []))
    else .absurd (.var "$bad-rename")
  | _ => .absurd (.var "$bad-rename")

example : renameSingleReturn "answer" (bodyOf localInput) =
    .var "answer" (.int 32 false false)
      (.assign (.loc "answer") (.use (.const (.int 7 32 false false)))
        (.ret (.copy (.loc "answer")) [])) := rfl

example : CoreStage.Valid logic localInput.world localInput.header
    (renameSingleReturn "answer" (bodyOf localInput)) := by
  unfold CoreStage.Valid
  coreSteps

private def renamedTree : Tree :=
  .bind "answer" (.num 7 32 false) (.ret (.localVar "answer"))

private def renamedPlan : Plan Term SortOf :=
  .bind "answer" (.int 32 false false) (.const (.int 7 32 false false))
    (.ret (.copy (.loc "answer")) [])

example : TypingStage.Valid localInput renamedTree := by
  apply TypingStage.BodyValid.bind (.fixedInt (by decide))
  · emptyMem
  · exact .ret (.localName rfl)

example : SourceStage.Valid logic localInput renamedPlan := by
  apply SourceStage.BodyValid.bind
  · rfl
  · opProof
  · freshId
  · apply SourceStage.BodyValid.ret
    · exact ⟨_,_,rfl,rfl,rfl⟩
    · opProof
    · apply SourceStage.CleanupValid.skip
      · rintro ⟨_,_,same,_⟩
        cases same
      · exact .finish

example : LoweringStage.Valid localInput.header renamedPlan
    (renameSingleReturn "answer" (bodyOf localInput)) :=
  .bind (by decide) .direct

private def swapHeader : Header :=
  {params := [("a",.mut,.int 32 false),("b",.mut,.int 32 false)],
   finalEquals := [("a","b"),("b","a")]}

private def swapping : Input :=
  ⟨{functions := [("swap",swapHeader)]},
   {params := [("xs",.mut,.array (.int 32 false) 4),("i",.val,Ty.word),("j",.val,Ty.word)],
    needs := [.bound "i" 4,.bound "j" 4,.apart "i" "j"]},
   .elements "swap" "xs" "i" "j" .implicitReturn⟩

private def replaceSeparationProof : Body Term SortOf → Body Term SortOf
  | .var x ty (.assign dest (.call f args largs posts [proof]) rest) =>
    .var x ty (.assign dest (.call f args largs posts [.symmetry (.symmetry proof)]) rest)
  | _ => .absurd (.var "$bad-proof-replacement")

private def separationProof : Body Term SortOf → Option Term
  | .var _ _ (.assign _ (.call _ _ _ _ [proof]) _) => some proof
  | _ => none

example : separationProof (bodyOf swapping) = some (.var "$h2") := rfl

example : separationProof (replaceSeparationProof (bodyOf swapping)) =
    some (.symmetry (.symmetry (.var "$h2"))) := rfl

example : CoreStage.Valid logic swapping.world swapping.header
    (replaceSeparationProof (bodyOf swapping)) := by
  unfold CoreStage.Valid
  coreSteps

private def withDrop : Input :=
  ⟨{records := [("R",{fields := [], drop := true})]},
   {params := [("r",.val,.record "R")]}, .ret .unit⟩

example : CoreStage.Valid logic withDrop.world withDrop.header (bodyOf withDrop) := by
  unfold CoreStage.Valid
  coreSteps

example : ¬ CoreStage.Valid logic withDrop.world withDrop.header (.ret (.const .unit) []) := by
  intro checked
  cases checked.2 with
  | ret _ _ _ _ operand _ _ discarded _ _ _ _ _ =>
    cases operand with
    | const valid =>
      have bad := discarded _ (List.mem_cons_self ..) rfl
      cases bad with
      | plain h =>
        have impossible : true = false := h
        cases impossible

example : ¬ SourceStage.Valid logic withDrop (.ret (.const .unit) []) := by
  intro accepted
  cases accepted with
  | ret _ op cleanup =>
    cases op
    cases cleanup with
    | skip skip _ =>
      exact skip ⟨"R",.var "r",rfl,rfl⟩

-- A general checked Core result for closed constant returns, using the
-- fragment's concrete kernel conversion rather than a new logic law.
theorem constantReturnValid (w : World) (result : Ty) (constant : Const)
    (ok : ConstOk constant (result.core : CTy Term SortOf)) :
    CoreStage.Valid logic w {params := [], result} (.ret (.const constant) []) := by
  refine ⟨(fun h => nomatch h), ?_⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · emptyMem
  · exact OperandOk.const ok
  · rfl
  · exact ListedWhole.nil
  · emptyMem
  · emptyMem
  · exact fun h => nomatch h
  · rfl
  · exact JumpArgsOk.nil
  · emptyMem

-- Agreement for every represented closed integer return, across all
-- four independent judgments.
theorem closedIntegerAgreement (w : World) (n : Int) (bits : Nat) (signed : Bool)
    (width : 0 < bits) (range : fits n bits signed = true) :
    let h : Header := {params := [], result := .int bits signed}
    let p : Input := ⟨w,h,.ret (.num n bits signed)⟩
    let c := Const.int n bits signed false
    let plan : Plan Term SortOf := .ret (.const c) []
    let body : Body Term SortOf := .ret (.const c) []
    TypingStage.Valid p p.body ∧ SourceStage.Valid logic p plan ∧
      LoweringStage.Valid h plan body ∧ CoreStage.Valid logic w h body := by
  have ok : ConstOk (.int n bits signed false) (.int bits signed false : CTy Term SortOf) := by
    cases signed
    · have bounds : 0 ≤ n ∧ n < 2 ^ bits := by simpa [fits] using range
      exact .unsigned bounds.1 bounds.2
    · have bounds : -(2 ^ (bits - 1)) ≤ n ∧ n < 2 ^ (bits - 1) := by simpa [fits] using range
      exact .signed width bounds.1 bounds.2
  refine ⟨.ret (.fixedInt range), ?_, .direct, constantReturnValid w (.int bits signed) _ ok⟩
  apply SourceStage.BodyValid.ret
  · rfl
  · exact OperandOk.const ok
  · exact .finish

-- The construction stages currently carry no proof of a type
-- conversion. The generic interface admits a logic that refuses it.
private def nonreflexive : Logic Term SortOf :=
  {logic with convTy := fun _ _ _ _ => False}

private def unitInput : Input := ⟨{}, {params := []}, .ret .unit⟩

private def beforeCore : Build (Body Term SortOf) := do
  let typed ← typing unitInput
  let plan ← source nonreflexive (sourceRules nonreflexive) typed
  let ret := Stmt.ret (.const .unit) []
  lower nonreflexive search typed.header (fun _ _ => pure ret) "body" ret plan

theorem preCoreAcceptsWithoutConversion :
    (beforeCore.run allRules Work.done).result = .accept (.ret (.const .unit) []) := by
  rfl

theorem coreNeedsConversion :
    ¬ CoreStage.Valid nonreflexive unitInput.world unitInput.header (.ret (.const .unit) []) := by
  intro h
  cases h.2
  assumption

end Reference.Shared.Sample
