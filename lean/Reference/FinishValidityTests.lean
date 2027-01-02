import Reference.FinishCore
import Reference.FinishLogic
import Reference.FinishAgreement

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
    (.ret (.copy (.loc "answer")) [] ((initial logic localInput.header).addLocal "answer"
      {ty := .int 32 false false, content := .whole (.value (.int 7 32 false false))}) (.value (.int 7 32 false false)))

example : TypingStage.Valid localInput renamedTree := ⟨rfl,rfl⟩

private def candidateStatus (p : Input) (out : Tree) : Status :=
  status ((TypingCandidate.check p out).run allRules Work.done).result

example : candidateStatus localInput (.ret (.num 7 32 false)) =
    some (.invalidCandidate "body" "candidate changed the syntax") := rfl

private def inferred : Input := ⟨{}, {params := [], result := .int 8 false},
  .ret (.integer 7 false none)⟩

example : candidateStatus inferred (.ret (.num 7 32 true)) =
    some (.invalidCandidate "body" "inconsistent integer type") := rfl

example : candidateStatus {inferred with header := {params := []}} (.ret (.num 7 32 true)) =
    some (.gap "integer inference") := rfl

private def unsupportedGives : Input :=
  ⟨{}, {params := [("x",.mut,.bool)],finalEquals := [("x","x")]}, .ret .unit⟩

example : checkedStatus unsupportedGives = some (.gap "function gives outside fragment") := rfl

private def missingDropReceiver : Input :=
  ⟨{}, {params := [], dropDef := true}, .ret .unit⟩

example : checkedStatus missingDropReceiver = some (.gap "Drop receiver outside fragment") := rfl

private def byValueGives : Input :=
  let callee : Header := {params := [("v",.val,.unit)], finalEquals := [("v","v")]}
  ⟨{functions := [("f",callee)]}, {params := [("x",.val,.unit)]},
    .call "f" "x" .implicitReturn⟩

example : checkedStatus byValueGives = some (.gap "by-value call gives outside fragment") := rfl

example : checkedStatus {byValueGives with body := .ret (.applied "f" "x")} =
    some (.gap "by-value call gives outside fragment") := rfl

private def pickedSeven : Selected Term SortOf :=
  ⟨.int 32 false false,.const (.int 7 32 false false),.value (.int 7 32 false false),
    initial logic localInput.header,none⟩

private def afterBind : Flow Term SortOf :=
  pickedSeven.after.addLocal "answer" {ty := pickedSeven.ty, content := .whole pickedSeven.value}

private def pickedAnswer : Selected Term SortOf :=
  ⟨pickedSeven.ty,.copy (.loc "answer"),pickedSeven.value,afterBind,none⟩

example : SourceStage.Valid logic localInput renamedPlan :=
  SourceStage.BodyValid.bind (v := pickedSeven) rfl rfl
    (SourceStage.BodyValid.ret (v := pickedAnswer) rfl rfl rfl)

private def recursive : Input :=
  ⟨{records := [("R",{fields := [("r",.record "R")]})]},
   {params := [("r",.val,.record "R")]}, .ret .unit⟩

example : checkedStatus recursive = some (.reject "types.decl.finite") := rfl

example : ¬ TypingStage.Valid recursive recursive.body := by
  intro accepted
  have verdict := accepted.1
  contradiction

private def contraryLiteral : Rule (SourceInput Term SortOf) (SourceAnswer Term SortOf) where
  id := "test.contradict-literal"
  applies i := match i.node with | .literal .unit => true | _ => false
  says _ := {answers := [("Core literal",.literal .bool (.bool true))]}

example : LoweringStage.Valid logic localInput.header renamedPlan
    (renameSingleReturn "answer" (bodyOf localInput)) :=
  .bind rfl (by decide) (.direct (search := search) ⟨rfl, by trivial⟩ rfl)

private def swapHeader : Header :=
  {params := [("a",.mut,.int 32 false),("b",.mut,.int 32 false)],
   finalEquals := [("a","b"),("b","a")]}

private def swapping : Input :=
  ⟨{functions := [("swap",swapHeader)]},
   {params := [("xs",.mut,.array (.int 32 false) 4),("i",.val,Ty.word),("j",.val,Ty.word)],
    needs := [.bound "i" 4,.bound "j" 4,.apart "i" "j"]},
   .elements "swap" "xs" "i" "j" .implicitReturn⟩

private def planOf (input : Input) : Plan Term SortOf :=
  match ((source logic (sourceRules logic) input).run allRules Work.done).result with
  | .accept plan => plan
  | _ => .done

private def temporaryCollision : Input :=
  ⟨{functions := [("f",{params := [("v",.val,.unit)]})]},
   {params := [("x",.val,.unit)]},
   .bind "$tmp" .unit (.call "f" "x" .implicitReturn)⟩

#guard checkedStatus temporaryCollision == none

private def postCollision : Input :=
  {swapping with body := .bind "$post.abody.next" .unit swapping.body}

#guard checkedStatus postCollision == none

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

example : LoweringStage.Valid logic swapping.header (planOf swapping)
    (replaceSeparationProof (bodyOf swapping)) :=
  .elements rfl rfl rfl ⟨true,rfl,rfl⟩ ⟨true,rfl,rfl⟩ ⟨false,rfl,rfl⟩
    (by decide) (.direct (search := search) ⟨rfl, by trivial⟩ rfl)

private def renameUnitCall (name : String) : Body Term SortOf → Body Term SortOf
  | .var _ ty (.assign _ rhs (.endE _ rest)) =>
    .var name ty (.assign (.loc name) rhs (.endE name rest))
  | body => body

example : ¬ LoweringStage.Valid logic swapping.header (planOf swapping)
    (renameUnitCall "$post.abody" (bodyOf swapping)) := by
  intro valid
  cases valid with
  | elements _ _ _ _ _ _ fresh _ =>
    exact fresh (by decide)

example : ¬ LoweringStage.Valid logic swapping.header (planOf swapping)
    (renameUnitCall "$leftbody" (bodyOf swapping)) := by
  intro valid
  cases valid with
  | elements _ _ _ _ _ _ fresh _ =>
    exact fresh (by decide)

private def bindThenCall : Input :=
  ⟨{functions := [("f",{params := [("arg",.val,.unit)]})]},
   {params := [("arg",.val,.unit)]},
   .bind "x" (.applied "f" "arg") (.call "f" "x" .implicitReturn)⟩

private def renameNextCall (name : String) : Body Term SortOf → Body Term SortOf
  | .var x ty (.assign dest rhs rest) => .var x ty (.assign dest rhs (renameUnitCall name rest))
  | body => body

example : ¬ LoweringStage.Valid logic bindThenCall.header (planOf bindThenCall)
    (renameNextCall "$init.body" (bodyOf bindThenCall)) := by
  intro valid
  cases valid with
  | bindCall _ _ _ continued =>
    cases continued with
    | call _ fresh _ => exact fresh (by decide)

private def withDrop : Input :=
  ⟨{records := [("R",{fields := [], drop := true})]},
   {params := [("r",.val,.record "R")]}, .ret .unit⟩

example : checkedStatus {withDrop with
    world := {withDrop.world with functions := [(glue "R",{params := []})]}} =
    some (.gap "generated drop name already declared") := rfl

example : CoreStage.Valid logic withDrop.world withDrop.header (bodyOf withDrop) := by
  unfold CoreStage.Valid
  coreSteps

example : CoreStage.Valid logic withDrop.world withDrop.header (bodyOf withDrop) := by
  let start := initial logic withDrop.header
  let next := take start "r"
  let cs : List (Cleanup Term SortOf) :=
    [.drop (path "r") {target := glue "R",before := start,after := next}]
  have plan : LoweringStage.ExitRun logic withDrop.world start cs next :=
    .drop "r" "R" rfl rfl rfl .nil
  let ret : Stmt Term SortOf := .ret (.const .unit) []
  have lowered : LoweringStage.CleanupValid logic "body" ["r"] cs ret (bodyOf withDrop) :=
    .drop rfl (by decide) .done
  apply (coreAtEntry logic withDrop.world withDrop.header _ rfl rfl).mpr
  refine LoweringStage.cleanup_agrees logic fragmentLogicLaws withDrop.world lowered plan
    (relatedEntry logic withDrop.header) rfl rfl rfl ?_ ?_
  · intro name inBody _
    change name ∈ ["$tmp"] at inBody
    have equal := List.mem_singleton.mp inBody
    cases equal
    change "$tmp" ∉ start.names
    decide
  · intro s related
    exact related.returnStep logic fragmentLogicLaws withDrop.world withDrop.header ⟨rfl,rfl⟩ (.const .unit)
      (by intro _ impossible; cases impossible)
      (by
        intro e mem _
        change e ∈ [("r",⟨.named "R" [] [] [],.owned,.moved⟩)] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact .moved)
      (by
        intro e mem
        change e ∈ [("r",⟨.named "R" [] [] [],.owned,.moved⟩)] at mem
        obtain rfl := List.mem_singleton.mp mem
        simp [Content.hasAnyOpen])
      (fun never => nomatch never) rfl

example : ¬ CoreStage.Valid logic withDrop.world withDrop.header (.ret (.const .unit) []) := by
  intro checked
  cases checked.2.2.2.2 with
  | ret _ _ _ _ operand _ _ discarded _ _ _ _ _ =>
    cases operand with
    | const valid =>
      have bad := discarded _ (List.mem_cons_self ..) rfl rfl
      cases bad with
      | plain h =>
        have impossible : true = false := h
        cases impossible

private def linearTuple : Input :=
  ⟨{records := [("L",{fields := []})], linearNames := ["L"]},
   {params := [("p",.val,.tuple [.record "L", .int 32 false])]}, .ret .unit⟩

example : linearTuple.world.nonPlain (T := Term) (L := SortOf)
    (Ty.array (.record "L") 2).core = true := rfl

example : ¬ CoreStage.Valid logic linearTuple.world linearTuple.header (.ret (.const .unit) []) := by
  intro checked
  cases checked.2.2.2.2 with
  | ret _ _ _ _ operand _ _ discarded _ _ _ _ _ =>
    cases operand with
    | const valid =>
      have bad := discarded _ (List.mem_cons_self ..) rfl rfl
      cases bad with
      | plain h =>
        have impossible : true = false := h
        cases impossible

private def pickedUnit : Selected Term SortOf :=
  ⟨.tuple [],.const .unit,.value .unit,initial logic withDrop.header,none⟩

example : ¬ SourceStage.Valid logic withDrop (.ret (.const .unit) [] (initial logic withDrop.header) (.value .unit)) := by
  intro accepted
  cases accepted with
  | ret picked cleanup shape =>
    change Work.Outcome.accept pickedUnit = _ at picked
    cases picked
    cases shape
    change Work.Outcome.accept (_ :: _) = Work.Outcome.accept [] at cleanup
    injection cleanup with bad
    cases bad

example : ¬ SourceStage.ValidWith logic (contraryLiteral :: sourceRules logic)
    withDrop (.ret (.const .unit) [] (initial logic withDrop.header) (.value .unit)) := by
  intro accepted
  cases accepted with
  | ret picked _ _ => contradiction

example : CoreStage.Valid logic {} {params := [], result := .int 8 true}
    (.ret (.const (.int (-128) 8 true false)) []) :=
  CoreStage.integerReturn logic fragmentLogicLaws {} (-128) 8 true rfl

private def unsignedLiteral : Input :=
  ⟨{}, {params := [], result := .int 8 false}, .ret (.integer 255 false none)⟩

private def typedLiteral : Input :=
  {unsignedLiteral with body := .ret (.num 255 8 false)}

example : CoreStage.Valid logic unsignedLiteral.world unsignedLiteral.header (bodyOf unsignedLiteral) := by
  apply literalAgreement logic fragmentLogicLaws {} unsignedLiteral.body
    (.int : PrimitiveLiteral (.num 255 8 false) (.int 8 false) (.int 255 8 false false))
  · exact TypingStage.typing_valid (typed := typedLiteral) rfl
  · exact SourceStage.source_valid (indexed := false) logic (sourceRules logic) typedLiteral (.ret trivial) rfl
  · exact LoweringStage.lower_valid logic search typedLiteral.header
      (fun _ _ => .blocked (coreAt "" "core.check.loop") "outside loop")
      .ret ⟨rfl,trivial⟩

private def literalChain : Input :=
  ⟨{functions := [("f",{params := [("arg",.val,.bool)]})]}, {params := [],result := .int 32 false},
    .bind "first" (.bool true)
      (.call "f" "first" (.bind "second" (.num 8 32 false) (.ret (.localVar "second"))))⟩

example : CoreStage.Valid logic literalChain.world literalChain.header (bodyOf literalChain) := by
  apply literalBindingsAgreement (typedTree := literalChain.body) logic fragmentLogicLaws
    literalChain.world literalChain.body (.bind .bool (.call rfl (.bind .int .retLocal)))
  · exact ⟨rfl,rfl⟩
  · exact SourceStage.source_valid (indexed := false) logic (sourceRules logic) literalChain
      (.bind trivial (.call (.bind trivial (.ret trivial)))) rfl
  · exact LoweringStage.lower_valid logic search literalChain.header
      (fun _ _ => .blocked (coreAt "" "core.check.loop") "outside loop")
      (.bind (.call (.bind .ret))) ⟨rfl,trivial⟩

example : LoweringStage.Valid logic swapping.header (planOf swapping) (bodyOf swapping) :=
  LoweringStage.lower_valid logic search swapping.header
    (fun _ _ => .blocked (coreAt "" "core.check.loop") "outside loop")
    (.elements .ret) ⟨rfl,⟨rfl,rfl,rfl,trivial⟩⟩

example : ¬ SourceStage.Straight false .done := by intro h; cases h

example : ¬ SourceStage.Straight false swapping.body := by intro h; cases h with | elements no _ => cases no

example : fits 0 0 true = false := rfl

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
  cases h.2.2.2.2
  assumption

end Reference.Shared.Sample
