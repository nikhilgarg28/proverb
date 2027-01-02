import Lean
import Reference.FinishLower
/-! Constructor search. The tactic produces ordinary proof terms for the
relations, including the existing chapter 13 judgment. No fallback verdict. -/
namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T] {K : Logic T L} {D : Decls T L}
  {S : State T L} {h : FnSig T L} {J : Joins T L}

theorem everyCons {α : Type} {P : α → Prop} {x : α} {xs}
    (a : P x) (b : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  simp only [List.forall_mem_cons]; exact ⟨a,b⟩

-- Keep source choices as explicit arguments during search. Checks.join
-- erases them, so the tactic cannot supply a more convenient join.
def JoinSummary.shaped (j : JoinSummary T L) : List (String × Content T L) :=
  j.entry.locals.filterMap fun (x,l) => if isPartial l.content then some (x,l.content) else none

theorem checkSplit {out edges tail site arms k} {j : JoinSummary T L}
    (entry : Enters K D S j.listed j.params j.unavailable j.moved [] (enterFlow K D S j.listed j.unavailable j.params))
    (body : Checks K D h J (enterFlow K D S j.listed j.unavailable j.params) k tail)
    (rest : Checks K D h (("$join" ++ site,{listed := j.listed, params := j.params, base := S, unavailable := j.unavailable, moved := j.moved})::J) S arms edges)
    (emit : out = edges.filter (·.1 != ("$join" ++ site)) ++ tail) :
    Checks K D h J S (split site j arms k) out := .join entry body rest (by intro e he; cases he) emit

-- Lowering may introduce extra logical names, including the result
-- of a discarded call. Enter the source shape in the actual Core context.
private def shapedEntry (K : Logic T L) (D : Decls T L) (s : Flow T L) (j : JoinSummary T L) : Flow T L :=
  {j.entry with logic := s.logic ++ listedTypes K D s j.listed ++ shapedTypes K s j.shaped ++ j.params}

theorem checkSplitShaped {out edges tail site arms k} {j : JoinSummary T L}
    (entry : Enters K D S j.listed j.params j.unavailable j.moved j.shaped (shapedEntry K D S j))
    (body : Checks K D h J (shapedEntry K D S j) k tail)
    (rest : Checks K D h (("$join" ++ site,
      { listed := j.listed
        params := j.params
        base := S
        unavailable := j.unavailable
        moved := j.moved
        shaped := j.shaped })::J) S arms edges)
    (keep : Retains K D S ("$join" ++ site) edges j.shaped)
    (emit : out = edges.filter (·.1 != ("$join" ++ site)) ++ tail) :
    Checks K D h J S (split site j arms k) out := .join entry body rest keep emit

-- spec: core.check.loop
theorem checkCycle {out edges tail site b k} {top exit : JoinSummary T L}
    (first : Arrives K D S {listed := top.listed, params := top.params, base := S, unavailable := []} (top.argsFor "entry"))
    (entered : Enters K D S top.listed top.params [] [] [] (enterFlow K D S top.listed [] top.params))
    (leaving : Enters K D S exit.listed exit.params exit.unavailable exit.moved []
      (enterFlow K D S exit.listed exit.unavailable exit.params))
    (body : Checks K D h
      (("$loop" ++ site,{listed := top.listed, params := top.params, base := S, unavailable := []}) ::
       ("$loop" ++ site ++ ".exit",{listed := exit.listed, params := exit.params, base := S, unavailable := exit.unavailable,moved := exit.moved}) :: J)
      (enterFlow K D S top.listed [] top.params) b edges)
    (rest : Checks K D h J (enterFlow K D S exit.listed exit.unavailable exit.params) k tail)
    (emit : out = edges.filter (fun e => e.1 != ("$loop" ++ site) && e.1 != ("$loop" ++ site ++ ".exit")) ++ tail) :
    Checks K D h J S (cycle site top exit b k) out := .loop first entered leaving body rest (by intro e he; cases he) emit

-- spec: core.check.loop
theorem checkCycleShaped {out edges tail site b k} {top exit : JoinSummary T L}
    (first : Arrives K D S {listed := top.listed, params := top.params, base := S, unavailable := []} (top.argsFor "entry"))
    (entered : Enters K D S top.listed top.params [] [] [] (enterFlow K D S top.listed [] top.params))
    (leaving : Enters K D S exit.listed exit.params exit.unavailable exit.moved exit.shaped
      (shapedEntry K D S exit))
    (body : Checks K D h
      (("$loop" ++ site,{listed := top.listed, params := top.params, base := S, unavailable := []}) ::
       ("$loop" ++ site ++ ".exit",{listed := exit.listed, params := exit.params, base := S, unavailable := exit.unavailable,moved := exit.moved, shaped := exit.shaped}) :: J)
      (enterFlow K D S top.listed [] top.params) b edges)
    (rest : Checks K D h J (shapedEntry K D S exit) k tail)
    (keep : Retains K D S ("$loop" ++ site ++ ".exit") edges exit.shaped)
    (emit : out = edges.filter (fun e => e.1 != ("$loop" ++ site) && e.1 != ("$loop" ++ site ++ ".exit")) ++ tail) :
    Checks K D h J S (cycle site top exit b k) out := .loop first entered leaving body rest keep emit

theorem checkCycleNoExit {out edges site b} {top : JoinSummary T L}
    (first : Arrives K D S {listed := top.listed, params := top.params, base := S, unavailable := []} (top.argsFor "entry"))
    (entered : Enters K D S top.listed top.params [] [] [] (enterFlow K D S top.listed [] top.params))
    (leaving : Enters K D S [] (falseExit K site) [] [] [] (S.addLogic (falseExit K site)))
    (proof : K.hasType (S.addLogic (falseExit K site)).logic (K.var (falseExitName site)) K.falseProp)
    (body : Checks K D h
      (("$loop" ++ site,{listed := top.listed, params := top.params, base := S, unavailable := []}) ::
       ("$loop" ++ site ++ ".exit",{listed := [], params := falseExit K site, base := S, unavailable := []}) :: J)
      (enterFlow K D S top.listed [] top.params) b edges)
    (emit : out = edges.filter (fun e => e.1 != ("$loop" ++ site) && e.1 != ("$loop" ++ site ++ ".exit")) ++ []) :
    Checks K D h J S (cycleNoExit K site top b) out :=
  .loop first entered leaving body (.absurd proof) (by intro e he; cases he) emit

omit [DecidableEq T] in
theorem arrayThrough {ty n i} : Through K D (.array ty n) [.elem i] :=
  .elem (t := K.var "") rfl .nil

theorem boolArms {out l r c y yes no tag}
    (hc : OperandOk K D S (.copy (.loc c)) .bool y S)
    (tags : D.variants .bool = some [("true",[]),("false",[])])
    (fresh : S.fresh tag)
    (left : Checks K D h J (armState K S S .bool y tag "true" none []) yes l)
    (right : Checks K D h J (armState K S S .bool y tag "false" none []) no r)
    (emit : out = [l,r].flatten) :
    Checks K D h J S (.case (.copy (.loc c)) tag [("true",none,yes),("false",none,no)]) out := by
  apply Checks.case (rows := [l,r]) hc tags rfl fresh
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> simp
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp
  · intro a ha Us h
    simp at ha
    rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us <;> simp [payloadNames]
  · rfl
  · intro a ha Us h
    simp [List.zip] at ha
    rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us
    · exact left
    · exact right
  · exact emit

macro "emptyMem" : tactic => `(tactic| exact fun _ h => False.elim (List.not_mem_nil h))
open Lean Meta Elab Tactic in
elab "decideCore" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasExprMVar || target.hasFVar then
    throwError "Core decision requires a closed goal"
  evalTactic (← `(tactic| decide +kernel))

macro "freshId" : tactic => `(tactic| (unfold State.fresh; decideCore))
open Lean Meta Elab Tactic in
private def memberList : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← whnf (← g.getType))
  let .forallE x ty (.forallE h member body hm) xm := target
    | throwError "expected a list membership premise"
  let args := member.getAppArgs
  let i ← match member.getAppFn.constName? with
    | some ``Membership.mem => pure (args.size - 2)
    | some ``List.Mem => pure (args.size - 1)
    | _ => throwError "expected a bounded quantifier over a list"
  let list ← whnf args[i]!
  let .ok list := Kernel.whnf (← getEnv) (← getLCtx) list
    | throwError "cannot reduce the list in the premise"
  let list ← whnf list
  let member := mkAppN member.getAppFn (args.set! i list)
  let target := .forallE x ty (.forallE h member body hm) xm
  let g ← g.replaceTargetDefEq target
  replaceMainGoal [g]
  if list.isAppOf ``List.nil then return false
  if list.isAppOf ``List.cons then return true
  throwError "the membership premise did not reduce to a list"

open Lean Elab Tactic in
private partial def proveMembers (tactic : TSyntax ``Lean.Parser.Tactic.tacticSeq)
    (defer : Bool := false) : TacticM Unit := do
  if ← memberList then
    if defer then
      evalTactic (← `(tactic| apply everyCons))
      let head :: tail :: rest ← getGoals | throwError "expected list head and tail obligations"
      setGoals [head]
      evalTactic tactic
      let heads ← getGoals
      setGoals (tail :: rest)
      proveMembers tactic defer
      setGoals (heads ++ (← getGoals))
    else
      evalTactic (← `(tactic| (apply everyCons; · $tactic)))
      proveMembers tactic defer
  else
    evalTactic (← `(tactic| emptyMem))

open Lean Elab Tactic in
elab "eachMember" tactic:tacticSeq : tactic => withoutRecover (proveMembers tactic)

open Lean Elab Tactic in
elab "eachMemberGoal" tactic:tacticSeq : tactic => withoutRecover (proveMembers tactic true)

macro "plainWrite" : tactic => `(tactic| (
  apply unmergedWrite
  · intros; rfl
  · rfl))

macro "ownedPlace" : tactic => `(tactic| first
  | exact PlaceOk.loc rfl
  | exact PlaceOk.openField (PlaceOk.loc rfl) rfl
  | exact PlaceOk.openField (PlaceOk.openField (PlaceOk.loc rfl) rfl) rfl)

macro "ownedWrite" : tactic => `(tactic| (
  plainWrite
  first
  | exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩
  | exact ⟨_,_,_,rfl,rfl,Replace.opened rfl Replace.here,rfl⟩
  | exact ⟨_,_,_,rfl,rfl,Replace.opened rfl (Replace.opened rfl Replace.here),rfl⟩))

macro "opProof" : tactic => `(tactic| first
  | exact OperandOk.const ConstOk.unit
  | exact OperandOk.const ConstOk.bool
  | exact OperandOk.const (ConstOk.unsigned (by decide) (by decide))
  | exact OperandOk.const (ConstOk.signed (by decide) (by decide) (by decide))
  | exact OperandOk.copy (PlaceOk.loc rfl) rfl rfl (fragmentValue _ _ _) (by emptyMem)
  | exact OperandOk.copy (PlaceOk.openField (PlaceOk.loc rfl) rfl) rfl rfl (fragmentValue _ _ _) (by emptyMem)
  | exact OperandOk.copy (PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl) rfl rfl (fragmentValue _ _ _) (by emptyMem)
  | exact OperandOk.move (PlaceOk.openField (PlaceOk.loc rfl) rfl) (fun h => nomatch h) rfl (fragmentValue _ _ _)
      rfl ⟨by emptyMem, rfl, by first | exact trivial | rfl⟩ (by plainWrite; exact ⟨_, _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩)
  | exact OperandOk.move (PlaceOk.openField (PlaceOk.openField (PlaceOk.loc rfl) rfl) rfl)
      (fun h => nomatch h) rfl (fragmentValue _ _ _) rfl ⟨by emptyMem,rfl,by first | exact trivial | rfl⟩ (by ownedWrite)
  | exact OperandOk.move (PlaceOk.loc rfl) (fun h => nomatch h) rfl (fragmentValue _ _ _)
      rfl ⟨by emptyMem, rfl, by first | exact trivial | rfl⟩ (by plainWrite; exact ⟨_, _, _, rfl, rfl, Replace.here, rfl⟩))

omit [DecidableEq T] in
theorem wholeClosed (y : T) : (Content.whole y : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]
omit [DecidableEq T] in
theorem movedClosed : (Content.moved : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]

omit [DecidableEq T] in
theorem fieldClosed (x : String) (t : CTy T L) :
    (Content.opened [(x,t,.moved)] false).hasAnyOpen = false := by
  simp [Content.hasAnyOpen]

-- Discarding a local tests cleanup or Drop in the source world. Let the
-- kernel check that closed Boolean test instead of unfolding the source
-- program in the elaborator for every temporary and every return.
open Lean Meta Elab Tactic in
elab "plainProof" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let .ok test := Kernel.whnf (← getEnv) (← getLCtx) target
    | throwError "cannot reduce plain test"
  let some (_,left,right) := test.eq? | throwError "expected Boolean test"
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) left right do
    throwError "not plain"
  g.assign (← mkEqRefl right)
  replaceMainGoal []

-- Recurse on each field of an opened aggregate, including fields that
-- were themselves partially moved. The kernel checks every leaf.
syntax "discardProof" : tactic
macro_rules
  | `(tactic| discardProof) => `(tactic| first
    | exact Discardable.moved
    | exact Discardable.plain (by plainProof)
    | exact Discardable.opened (by plainProof) (by eachMember discardProof))

macro "checkReturn" : tactic => `(tactic| (
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · emptyMem
  · opProof
  · rfl
  · repeat' first | exact ListedWhole.nil | (apply ListedWhole.cons; exact PlaceOk.loc rfl; exact True.intro)
  · eachMember (first
      | exact fun _ _ => by discardProof
      | (intro owned drops; first | (cases owned; done) | (cases drops; done)))
  · eachMember (first | exact movedClosed | exact wholeClosed _ | exact fieldClosed _ _ | decideCore)
  · intro drops
    first
    | exact ⟨_, _, _, _, rfl, rfl, Or.inl rfl⟩
    | exact ⟨_, _, _, _, rfl, rfl, Or.inr (Or.inl ⟨rfl, _, rfl⟩)⟩
    | cases drops
  · rfl
  · repeat' first | exact JumpArgsOk.nil | (apply JumpArgsOk.term; · rfl)
  · exact fun _ _ h => nomatch h))

-- The executable checker reserves the result after all mutable
-- arguments. Count backwards from it to name each argument witness.
private def outputName (result : Nat) (rest : List (Arg T L)) :=
  let later := rest.countP fun | .mut _ => true | _ => false
  s!"%{result - later - 1}"

theorem freshElement (result : Nat) {S2 p rp ty x P t args ps σ σ2 ws used held l}
    (hp : PlaceOk K D S p rp ty (.whole t)) (hw : S.canWrite K rp)
    (conv : K.convTy S.logic [] ty (K.substTy σ P)) (ok : LentOk K D S p rp ty l)
    (fresh : S.fresh (outputName result args))
    (more : let name := outputName result args
            ArgsOk K D (S.addLogic [(name,K.snap l.ty)]) args ps
              ((σ.bind x t).bind (finalName x) (l.final (K.var name))) S2 σ2 ws used held) :
    ArgsOk K D S (.mut p::args) ((x,.mut,P)::ps) σ S2 σ2
      ((l.place,K.var (outputName result args))::ws)
      (Proverb.CoreSpec.Use.plain (rp,.mut)::used) ((rp,.mut)::held) := .mut hp hw conv ok fresh more

macro "oneElement " n:num : tactic => `(tactic| (
  apply freshElement $n
  · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
    · opProof
    · rfl
  · exact ⟨by emptyMem, rfl, rfl⟩
  · rfl
  · exact .part fun _ _ _ h => nomatch h
  · freshId))

-- Reserve a different result name at each call. Core still checks freshness.
theorem freshCall (result : Nat) {S2 S3 S3' S4 f args largs us fs σ σ1 σ' ws used R} {binds : List String}
    (pass : Passes K D S f args largs us fs σ S2 ws used)
    (a : D.scopeEnter f.callee = false) (b : D.scopeExit f.callee = false) (ret : fs.ret = .owned R)
    (written : WritesAll K D S2 ws S3)
    (results : GivesOk K S3 σ (binds.take fs.results) (fs.gives.take fs.results) S3' σ1)
    (fresh : S3'.fresh ("%" ++ toString result))
    (post : let r := "%" ++ toString result
            GivesOk K (S3'.addLogic [(r, K.resultTy fs σ1 R)]) (σ1.bind fs.result (K.var r))
              (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ') :
    RValOk K D S (.call f args largs binds us) (K.substTy σ1 R) (K.var ("%" ++ toString result))
      (S4.close (closedBinds fs.closed binds fs.gives)) :=
  .call pass a b ret written results fresh post

macro "borrowPlace" : tactic => `(tactic| first
  | (apply PlaceOk.elem (PlaceOk.loc rfl) rfl
     · opProof
     · rfl)
  | exact PlaceOk.loc rfl
  | exact PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl
  | exact PlaceOk.openField (PlaceOk.loc rfl) rfl)

macro "borrowArg " n:num : tactic => `(tactic| first
  | (apply freshElement $n
     · borrowPlace
     · exact ⟨by emptyMem,rfl,by first | exact trivial | rfl⟩
     · rfl
     · exact .part fun _ _ _ h => nomatch h
     · freshId)
  | (apply ArgsOk.shr
     · borrowPlace
     · emptyMem
     · rfl)
  | (apply ArgsOk.val
     · opProof
     · first | exact OperandUses.const | exact OperandUses.copy (PlaceOk.loc rfl) | exact OperandUses.move (PlaceOk.loc rfl)
     · rfl))

macro "callProof " n:num : tactic => `(tactic| (
  apply freshCall $n
  · apply Passes.intro
    · rfl
    · exact monomorphicCall _ trivial trivial
    · exact ⟨by emptyMem, by emptyMem, by emptyMem⟩
    · exact fun _ _ h => nomatch h
    · intro h; cases h
    · simp [Arg.instructionOnly]
    · first
      | (apply ArgsOk.val
         · opProof
         · first
           | exact OperandUses.move (PlaceOk.loc rfl)
           | exact OperandUses.move (PlaceOk.openField (PlaceOk.loc rfl) rfl)
           | exact OperandUses.move (PlaceOk.openField (PlaceOk.openField (PlaceOk.loc rfl) rfl) rfl)
           | exact OperandUses.copy (PlaceOk.loc rfl)
           | exact OperandUses.copy (PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl)
         · rfl
         · exact ArgsOk.nil)
      | (oneElement $n; oneElement $n; exact ArgsOk.nil)
      | (repeat' first | exact ArgsOk.nil | borrowArg $n)
    · repeat' first | exact LArgsOk.nil | (apply LArgsOk.term; · exact Or.inr rfl)
    · intro e h x w p
      rw [(plainEntries _ _ _ (List.of_mem_zip h).1).1] at p
      cases p
    · intro e h x p
      rw [(plainEntries _ _ _ (List.of_mem_zip h).1).2] at p
      cases p
    · first
      | exact ApartAll.cons ApartFrom.nil ApartAll.nil
      | exact ApartAll.nil
      | exact ApartAll.cons (ApartFrom.shared rfl rfl ApartFrom.nil) (ApartAll.cons ApartFrom.nil ApartAll.nil)
      | exact ApartAll.cons (ApartFrom.disjoint (.paths rfl (.fields (by decide) (by decide))) ApartFrom.nil)
          (ApartAll.cons ApartFrom.nil ApartAll.nil)
      | exact ApartAll.cons (ApartFrom.disjoint (.roots (by decide)) ApartFrom.nil)
          (ApartAll.cons ApartFrom.nil ApartAll.nil)
      | (repeat' first
         | exact ApartAll.nil
         | (apply ApartAll.cons
            · repeat' first
              | exact ApartFrom.nil
              | apply ApartFrom.shared rfl rfl
              | (apply ApartFrom.disjoint; · apply PlaceSep.roots; decide)
              | (apply ApartFrom.proved
                 · decideCore
                 · apply PlaceSep.paths
                   · rfl
                   apply PathSep.elems
                   decide
                 · rfl)))
  · rfl
  · rfl
  · rfl
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.part arrayThrough,rfl⟩)
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,
                      Replace.part (.field rfl rfl (fun h => nomatch h) .nil),rfl⟩)
                  | (apply WritesAll.cons; ownedWrite)
  · exact GivesOk.nil
  · freshId
  · repeat' first | exact GivesOk.nil | (apply GivesOk.cons; freshId)))

theorem enterAt {ls xs ms} {ps : List (String × L)} {after : Flow T L}
    (fresh : (ls.map Listed.var ++ ps.map Prod.fst).Nodup)
    (names : ∀ v ∈ ls.map Listed.var ++ ps.map Prod.fst, S.fresh v)
    (typed : Forall₂ (fun (xv : Listed T) (vA : String × L) =>
      vA.1 = xv.var ∧ ∃ rp ty c, PlaceOk K D S xv.at rp ty c ∧
        match xv.value with
        | none => vA.2 = K.snap ty
        | some t => K.hasType S.logic t (K.snap ty) ∧ vA.2 = K.defined (K.snap ty) t)
      ls (listedTypes K D S ls))
    (written : WritesAll K D S (ls.map fun v => (v.resolved,K.var v.var)) after)
    (logic : after.logic = S.logic)
    (ok : ∀ x ∈ xs, (Mergeable D S x ∨ x ∈ ms) ∧ x ∉ ls.map Listed.place)
    (eq : enterFlow K D S ls xs ps = {after with locals := unlisted [] xs after, logic := S.logic ++ listedTypes K D S ls ++ ps})
    (holds : after.holds = S.holds)
    (base : after = {S with locals := after.locals, logic := after.logic}) :
    Enters K D S ls ps xs ms [] (enterFlow K D S ls xs ps) := by
  refine ⟨listedTypes K D S ls,[],after,by simpa using fresh,by simpa using names,
    typed,written,logic,ok,by emptyMem,.nil,?_⟩
  rw [eq]
  have keep : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l := by
    intro α l; exact List.filter_eq_self.mpr (fun _ _ => rfl)
  have p := congrArg State.ptrs base
  have l := congrArg State.located base
  have o := congrArg State.opened base
  have a := congrArg State.openParams base
  have c := congrArg State.closedVars base
  have m := congrArg State.module base
  simp [unlisted,holds,keep]
  refine ⟨?_,?_,p,l,o,a,c,m⟩ <;> symm <;> apply List.filter_eq_self.mpr <;> intro e _ <;> cases e.1.root <;> rfl

macro "enterProof" : tactic => `(tactic| (
  apply enterAt
  · decide
  · eachMember freshId
  · repeat' first | exact Forall₂.nil
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl,rfl,rfl⟩)
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,
                      Replace.part (.field rfl rfl (fun h => nomatch h) .nil),rfl⟩)
  · rfl
  · eachMember (first
      | exact ⟨Or.inr (by decideCore), by decideCore⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decideCore⟩)
  all_goals rfl))

private theorem enterOwnedAt {ls xs ms shaped} {ps : List (String × L)} {after entry : Flow T L}
    (fresh : (ls.map Listed.var ++ (shapedTypes K S shaped).map Prod.fst ++ ps.map Prod.fst).Nodup)
    (names : ∀ v ∈ ls.map Listed.var ++ (shapedTypes K S shaped).map Prod.fst ++ ps.map Prod.fst, S.fresh v)
    (typed : Forall₂ (fun (xv : Listed T) (vA : String × L) =>
      vA.1 = xv.var ∧ ∃ rp ty c, PlaceOk K D S xv.at rp ty c ∧
        match xv.value with
        | none => vA.2 = K.snap ty
        | some t => K.hasType S.logic t (K.snap ty) ∧ vA.2 = K.defined (K.snap ty) t)
      ls (listedTypes K D S ls))
    (written : WritesAll K D S (ls.map fun v => (v.resolved,K.var v.var)) after)
    (logic : after.logic = S.logic)
    (ok : ∀ x ∈ xs, (Mergeable D S x ∨ x ∈ ms) ∧ x ∉ ls.map Listed.place)
    (partly : ∀ e ∈ shaped, e.2.partlyMoved = true ∧ e.1 ∉ ls.map Listed.place ∧
      e.1 ∉ xs ∧ (S.lookup e.1).isSome)
    (leaves : ShapeBindings K (shapeLeaves K D S shaped) (shapedTypes K S shaped))
    (entered : entry =
      {locals := after.locals.map (fun e =>
        match shaped.lookup e.1 with
        | some c => (e.1, {e.2 with content := c})
        | none => if e.1 ∈ xs then (e.1, {e.2 with content := .moved}) else e)
       holds := S.holds
       logic := S.logic ++ listedTypes K D S ls ++ shapedTypes K S shaped ++ ps
       ptrs := S.ptrs
       located := S.located
       known := after.known.filter fun e =>
        match e.1.root with | .loc x => x ∉ shaped.map Prod.fst | .stat _ => true
       payloads := after.payloads.filter fun e =>
        match e.1.root with | .loc x => x ∉ shaped.map Prod.fst | .stat _ => true
       opened := S.opened
       openParams := S.openParams
       closedVars := S.closedVars
       module := S.module}) :
    Enters K D S ls ps xs ms shaped entry := by
  exact ⟨_,_,after,by simpa using fresh,by simpa using names,
    typed,written,logic,ok,partly,leaves,entered⟩

open Lean Meta Elab Tactic in
elab "coreReflexivity" : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  let some (_,left,right) := goal.eq? | throwError "expected an equality of Core data"
  let left' ← withTransparency .all (reduce left)
  let right' ← withTransparency .all (reduce right)
  unless ← withTransparency .all (isDefEq left' right') do
    throwError "the two Core data values differ: {left'} and {right'}"
  g.assign (← mkEqRefl left)
  replaceMainGoal []

open Lean Meta Elab Tactic in
elab "normalizePairs" : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  unless goal.isAppOf ``ShapeBindings do throwError "expected shape bindings"
  let args := goal.getAppArgs
  let i := args.size - 2
  let left ← withTransparency .all (reduce args[i]!)
  let right ← withTransparency .all (reduce args[i + 1]!)
  let g ← g.replaceTargetDefEq (mkAppN goal.getAppFn ((args.set! i left).set! (i+1) right))
  replaceMainGoal [g]

macro "enterOwnedProof" : tactic => `(tactic| (
  apply enterOwnedAt
  · decideCore
  · eachMember freshId
  · repeat' first | exact Forall₂.nil
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl,rfl⟩)
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl,rfl,rfl⟩)
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,
                      Replace.part (.field rfl rfl (fun h => nomatch h) .nil),rfl⟩)
  · rfl
  · eachMember (first
      | exact ⟨Or.inr (by decideCore), by decideCore⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decideCore⟩)
  · eachMember (decideCore)
  · normalizePairs
    repeat' first | exact ShapeBindings.nil | apply ShapeBindings.keep | apply ShapeBindings.fresh
  · coreReflexivity))

-- The reference fragment uses declared field types. Supply the
-- instantiations at both records, including nested opened records.
-- Match the constructor to the goal before elaborating any children.
-- This fixes the record types and field lists before reducing substitutions.
macro "joinedContentProof" : tactic => `(tactic| (
  repeat' first
    | (apply JoinContent.fresh; freshId)
    | exact JoinContent.retained
    | (apply JoinContent.opened; · rfl)
    | exact JoinFields.nil
    | (apply JoinFields.moved; · exact Or.inl rfl)
    | (apply JoinFields.keep; · exact Or.inl ⟨rfl, rfl⟩)))

macro "arriveProof" : tactic => `(tactic| (
  apply Exists.intro
  apply And.intro
  · repeat' first
    | exact ListedWhole.nil
    | (apply ListedWhole.cons
       · borrowPlace
       · first | exact True.intro | rfl)
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl, rfl, (fun _ h => nomatch h)⟩
  · repeat' first | exact JumpArgsOk.nil | (apply JumpArgsOk.term; · rfl)
  · eachMember (first
      | exact ⟨_,_,rfl,rfl,rfl,rfl,AgreeBut.listed (by decide)⟩
      | exact ⟨_,_,rfl,rfl,rfl,rfl,AgreeBut.eq⟩
      | exact ⟨_,_,rfl,rfl,rfl,rfl,AgreeBut.fields rfl (by
          eachMember (first | exact AgreeBut.listed (by decide) | exact AgreeBut.eq))⟩)
  · eachMember (exact ⟨_,rfl,rfl⟩)
  · eachMember (exact ⟨_,rfl,by joinedContentProof⟩)))

macro "endProof" : tactic => `(tactic| (
  apply Checks.endE
  · rfl
  · rfl
  · discardProof
  · emptyMem))

macro "operandsProof" : tactic => `(tactic| (
  repeat' first | exact OperandsOk.nil | (apply OperandsOk.cons; · opProof)))

omit [DecidableEq T] in
private theorem fieldAgreement {fs : List (String × CTy T L)} {f : String} {ty : CTy T L}
    {ctx : List (String × L)} {σ : Inst T L}
    (found : fs.lookup f = some ty) (valid : K.convTy ctx [] ty (K.substTy σ ty)) :
    ∀ U, fs.lookup f = some U → K.convTy ctx [] ty (K.substTy σ U) := by
  intro U h
  cases Option.some.inj (found.symm.trans h)
  exact valid

open Lean Meta Elab Tactic in
elab "rhsProof " n:num : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let args := goal.getAppArgs
  let rhs ← whnf args[args.size - 4]!
  let tactic ← match rhs.getAppFn.constName? with
    | some ``RVal.use => `(tactic| (apply RValOk.use; opProof))
    | some ``RVal.struct => `(tactic| (
        apply RValOk.struct
        · rfl
        · exact fun h => h
        · exact fragmentValue _ _ _
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · rfl
        · rfl
        · operandsProof
        · rfl
        · eachMember (apply fieldAgreement <;> rfl)
        · emptyMem))
    | some ``RVal.variant => `(tactic| (
        apply RValOk.variant
        · exact Or.inl rfl
        · exact fun h => nomatch h
        · rfl
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · operandsProof
        · repeat' first | exact Forall₂.nil | (apply Forall₂.cons; · rfl)
        · exact Forall₂.nil))
    | some ``RVal.call => `(tactic| (callProof $n))
    | some ``RVal.replace => `(tactic| (
        apply RValOk.replace
        · opProof
        · ownedPlace
        · rfl
        · rfl
        · exact ⟨by emptyMem, rfl, by first | exact trivial | rfl⟩
        · rfl
        · ownedWrite))
    | head => throwError "no right-hand-side proof for {head}"
  withoutRecover (evalTactic tactic)

-- These are the choices retained by the rule proofs. The other join
-- fields record source arrivals and are absent from the Core statement.
private def proofJoin (listed : List (Listed T)) (params : List (String × L)) (unavailable moved : List String)
    (entry : Flow T L) : JoinSummary T L :=
  {incoming := [], unavailable, moved, listed, params, facts := [], entry}

-- Reduce closed constructor data without normalizing proof arguments or
-- unfolding the next statement. The kernel checks every resulting cast.
open Lean Meta in
private partial def normalizeCoreData (value : Expr) : MetaM Expr := do
  let rec visit (e : Expr) : MonadCacheT Expr Expr MetaM Expr :=
    checkCache e fun _ => Core.withIncRecDepth do
      if e.isLit || (← isProof e) then return e
      let .ok v := Kernel.whnf (← getEnv) (← getLCtx) e
        | throwError "cannot reduce Core data"
      let some name := v.getAppFn.constName? | return v
      let some (.ctorInfo ctor) := (← getEnv).find? name | return v
      let mut args := v.getAppArgs
      for i in [ctor.numParams:args.size] do
        args := args.set! i (← visit args[i]!)
      return mkAppN v.getAppFn args
  (visit value).run

open Lean Meta in
private def joinForProof (summary state : Expr) (hasExit hasShape : Bool) : MetaM Expr := do
  let field (name : Name) := do
    let value ← instantiateMVars (← mkAppM name #[summary])
    normalizeCoreData value
  let listed ← field ``JoinSummary.listed
  let params ← field ``JoinSummary.params
  let empty := mkApp (mkConst ``List.nil [.zero]) (mkConst ``String)
  let unavailable ← if hasExit then field ``JoinSummary.unavailable else pure empty
  let moved ← if hasExit then field ``JoinSummary.moved else pure empty
  let entry ← if hasShape then field ``JoinSummary.entry else pure state
  mkAppM ``proofJoin #[listed,params,unavailable,moved,entry]

open Lean Meta in
private def closedOperands (statement : Expr) (hasTail : Bool) : MetaM Expr := do
  let mut args := statement.getAppArgs
  -- The final argument of sequential statements is a continuation. Keep
  -- it suspended until its rule is selected.
  for i in [2:args.size - (if hasTail then 1 else 0)] do
    args := args.set! i (← normalizeCoreData args[i]!)
  return mkAppN statement.getAppFn args

-- Select the constructor before solving premises. In particular, keep the
-- join summary available until its ordinary or partial entry has been chosen.
-- Each branch supplies its own transfer list when its proof closes.
open Lean Meta Elab Tactic in
elab "armRows" : tactic => withMainContext do
  let some (_,lhs,rhs) := (← getMainTarget).eq? | throwError "expected arm count"
  let ty := lhs.getAppArgs[0]!
  let mut arms ← whnf rhs.getAppArgs.back!
  let mut rows ← mkListLit ty []
  while arms.isAppOf ``List.cons do
    rows ← mkAppM ``List.cons #[← mkFreshExprMVar ty,rows]
    arms ← whnf arms.getAppArgs.back!
  unless ← isDefEq lhs.getAppArgs.back! rows do throwError "expected fresh rows"
  evalTactic (← `(tactic| rfl))

open Lean Meta Elab Tactic in
private def coreBodyStep (next : Nat) : TacticM Nat := withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  if goal.isAppOf ``Eq then
    evalTactic (← `(tactic| rfl))
    return next
  if goal.isAppOf ``Retains then
    evalTactic (← `(tactic| (unfold Retains; eachMember (eachMember (first | exact True.intro | (intro _ _; rfl))))))
    return next
  unless goal.isAppOf ``Checks do throwError "expected a Core statement judgment"
  let raw := goal.getAppArgs[goal.getAppNumArgs - 2]!
  let preservesChoices := [``split, ``cycle, ``cycleNoExit]
  let body ←
    if raw.getAppFn.constName?.any preservesChoices.contains then
      pure raw
    else
      let .ok stmt := Kernel.whnf (← getEnv) (← getLCtx) raw
        | throwError "cannot reduce the Core statement"
      if stmt.isAppOf ``Stmt.join || stmt.isAppOf ``Stmt.loop then
        withCanUnfoldPred (fun _ i => pure (!preservesChoices.contains i.name)) (whnf raw)
      else pure stmt
  let args := goal.getAppArgs
  let i := args.size - 3
  let state ← normalizeCoreData args[i]!
  let joins ← normalizeCoreData args[i - 1]!
  let signature ← normalizeCoreData args[i - 2]!
  let head := body.getAppFn.constName?
  let bodyArgs := body.getAppArgs
  let body ←
    if head == some ``split then
      let j := bodyArgs.size - 3
      pure (mkAppN body.getAppFn (bodyArgs.set! j (← joinForProof bodyArgs[j]! state true true)))
    else if head == some ``cycle then
      let j := bodyArgs.size - 4
      let top ← joinForProof bodyArgs[j]! state false false
      let exit ← joinForProof bodyArgs[j+1]! state true true
      pure (mkAppN body.getAppFn ((bodyArgs.set! j top).set! (j+1) exit))
    else if head == some ``cycleNoExit then
      let j := bodyArgs.size - 2
      pure (mkAppN body.getAppFn (bodyArgs.set! j (← joinForProof bodyArgs[j]! state false false)))
    else
      match head with
      | some ``Stmt.ret | some ``Stmt.jump | some ``Stmt.break | some ``Stmt.continue =>
        closedOperands body false
      | some ``Stmt.assign | some ``Stmt.letE | some ``Stmt.var | some ``Stmt.endE | some ``Stmt.unpack | some ``Stmt.case | some ``Stmt.pack =>
        closedOperands body true
      | _ => pure body
  let args := ((((args.set! i state).set! (i-1) joins).set! (i-2) signature).set! (i+1) body)
  let g ← g.replaceTargetDefEq (mkAppN goal.getAppFn args)
  replaceMainGoal [g]
  -- Visit assignments in Exec.checkStmt order, including calls whose
  -- result is immediately ended. Only the shared fragment is admitted.
  let mut fresh := next
  if body.isAppOf ``Stmt.assign then
    let rhs := body.getAppArgs[3]!
    if rhs.isAppOf ``RVal.call then
      let mut pending := rhs.getAppArgs[3]!
      while pending.isAppOf ``List.cons do
        if pending.getAppArgs[1]!.isAppOf ``Arg.mut then fresh := fresh + 1
        pending := pending.getAppArgs[2]!
      unless pending.isAppOf ``List.nil do throwError "expected closed call arguments"
      fresh := fresh + 1
  let result := Syntax.mkNumLit (toString (fresh - 1))
  let tactic ← match body.getAppFn.constName? with
    | some ``Stmt.absurd => `(tactic| (apply Checks.absurd; rfl))
    | some ``Stmt.ret => `(tactic| (checkReturn))
    | some ``cycleNoExit => `(tactic| (
        apply checkCycleNoExit
        · arriveProof
        · enterProof
        · refine ⟨[],[],_,by decide,by eachMember freshId,.nil,.nil,rfl,by emptyMem,by emptyMem,.nil,rfl⟩
        · rfl))
    | some ``cycle =>
      let exit := body.getAppArgs[body.getAppNumArgs - 3]!
      let shaped ← mkAppM ``JoinSummary.shaped #[exit]
      let .ok shaped := Kernel.whnf (← getEnv) (← getLCtx) shaped
        | throwError "cannot reduce the loop exit shape"
      if shaped.isAppOf ``List.nil then
        `(tactic| (
           apply checkCycle
           · arriveProof
           · enterProof
           · enterProof))
      else if shaped.isAppOf ``List.cons then
        `(tactic| (
           apply checkCycleShaped
           · arriveProof
           · enterProof
           · enterOwnedProof))
      else throwError "the loop exit shape did not reduce to a list"
    | some ``Stmt.break => `(tactic| (apply Checks.break rfl; arriveProof))
    | some ``Stmt.continue => `(tactic| (apply Checks.continue rfl; arriveProof))
    | some ``split =>
      let summary := body.getAppArgs[body.getAppNumArgs - 3]!
      let shaped ← mkAppM ``JoinSummary.shaped #[summary]
      let .ok shaped := Kernel.whnf (← getEnv) (← getLCtx) shaped
        | throwError "cannot reduce the join shape"
      if shaped.isAppOf ``List.nil then
        `(tactic| (apply checkSplit; · enterProof))
      else if shaped.isAppOf ``List.cons then
        `(tactic| (apply checkSplitShaped; · enterOwnedProof))
      else throwError "the join shape did not reduce to a list"
    | some ``Stmt.case => `(tactic| (first
        | (apply boolArms
           · opProof
           · rfl
           · freshId)
        | (apply Checks.case
           · opProof
           · rfl
           · rfl
           · freshId
           · eachMember (intro used; first | exact Or.inl rfl | simp at used)
           · eachMember (intro tys same names bound
                         simp [List.lookup] at same
                         subst tys
                         simp at bound <;> (subst names; unfold State.fresh; decideCore))
           · eachMember (intro tys same
                         simp [List.lookup] at same
                         subst tys
                         eachMember (unfold State.fresh; decideCore))
           · armRows
           eachMemberGoal (intro tys same
                           simp [List.lookup] at same
                           subst tys))))
    | some ``Stmt.jump => `(tactic| (apply Checks.jump rfl; arriveProof))
    | some ``Stmt.unpack => `(tactic| (
        apply Checks.unpack
        · ownedPlace
        · rfl
        · exact fun h => h
        · exact fragmentValue _ _ _
        · exact ⟨by emptyMem,rfl,by first | exact trivial | rfl⟩
        · ownedWrite))
    | some ``Stmt.letE => `(tactic| (
        apply Checks.letE
        · freshId
        · rfl))
    | some ``Stmt.var => `(tactic| (
        apply Checks.var
        · freshId
        · rfl
        · exact fragmentValue _ _ _))
    | some ``Stmt.assign => `(tactic| (
        apply Checks.assign
        · ownedPlace
        · exact ⟨by emptyMem, rfl, by first | exact trivial | rfl⟩
        · rfl
        · rhsProof $result:num
        · rfl
        · ownedWrite))
    | some ``Stmt.pack => `(tactic| (
        apply Checks.pack
        · ownedPlace
        · rfl
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · rfl
        · repeat' first | exact Forall₂.nil | (apply Forall₂.cons; · rfl)
        · eachMember (intro ty found; cases found; rfl)
        · exact ⟨by emptyMem, rfl, by first | exact trivial | rfl⟩
        · ownedWrite))
    | some ``Stmt.endE => `(tactic| (endProof))
    | head => throwError "no Core statement proof for {head}"
  withoutRecover (evalTactic tactic)
  if head == some ``split then
    -- Checks.join states the continuation first. Exec checks the arms first.
    let cont :: arms :: tail ← getGoals | throwError "expected both join obligations"
    setGoals (arms :: cont :: tail)
  return fresh

open Lean Elab Tactic in
partial def proveBody (next : Nat) : TacticM Unit := do
  unless (← getGoals).isEmpty do
    -- Do not retain reductions of earlier continuations across statements.
    Lean.Meta.resetCache
    proveBody (← coreBodyStep next)

open Lean Elab Tactic in
elab "coreSteps" : tactic => do
  evalTactic (← `(tactic| refine ⟨⟨sizedHeader _ _ _, (fun h => nomatch h)⟩, ?_⟩))
  -- no asm code, so no pointer entries and no forms
  evalTactic (← `(tactic| refine ⟨rfl, (fun _ m => ?pointers),
    (fun q m => (plainEntries _ _ q m).2), ?_⟩))
  evalTactic (← `(tactic| case pointers =>
    obtain ⟨q,named,placed⟩ := List.mem_filterMap.mp m
    rw [(plainEntries _ _ q named).1] at placed
    cases placed))
  proveBody 0

end Reference.Shared
