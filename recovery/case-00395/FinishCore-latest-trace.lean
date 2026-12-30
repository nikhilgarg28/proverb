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

theorem checkSplit {site arms k} {j : JoinSummary T L}
    (entry : Enters K D S j.listed [] j.unavailable j.moved [] (enterFlow K S j.listed j.unavailable))
    (body : Checks K D h J (enterFlow K S j.listed j.unavailable) k)
    (rest : Checks K D h (("$join" ++ site,{listed := j.listed, params := [], base := S, unavailable := j.unavailable, moved := j.moved})::J) S arms) :
    Checks K D h J S (split site j arms k) := .join entry body rest

theorem checkSplitShaped {site arms k} {j : JoinSummary T L}
    (entry : Enters K D S j.listed [] j.unavailable j.moved j.shaped j.entry)
    (body : Checks K D h J j.entry k)
    (rest : Checks K D h (("$join" ++ site,
      { listed := j.listed
        params := []
        base := S
        unavailable := j.unavailable
        moved := j.moved
        shaped := j.shaped })::J) S arms) :
    Checks K D h J S (split site j arms k) := .join entry body rest

-- spec: core.check.loop
theorem checkCycle {site b k} {top exit : JoinSummary T L}
    (first : Arrives K D S {listed := top.listed, params := [], base := S, unavailable := []} [])
    (entered : Enters K D S top.listed [] [] [] [] (enterFlow K S top.listed []))
    (leaving : Enters K D S exit.listed [] exit.unavailable exit.moved []
      (enterFlow K S exit.listed exit.unavailable))
    (body : Checks K D h
      (("$loop" ++ site,{listed := top.listed, params := [], base := S, unavailable := []}) ::
       ("$loop" ++ site ++ ".exit",{listed := exit.listed, params := [], base := S, unavailable := exit.unavailable,moved := exit.moved}) :: J)
      (enterFlow K S top.listed []) b)
    (rest : Checks K D h J (enterFlow K S exit.listed exit.unavailable) k) :
    Checks K D h J S (cycle site top exit b k) := .loop first entered leaving body rest

theorem checkCycleNoExit {site b} {top : JoinSummary T L}
    (first : Arrives K D S {listed := top.listed, params := [], base := S, unavailable := []} [])
    (entered : Enters K D S top.listed [] [] [] [] (enterFlow K S top.listed []))
    (leaving : Enters K D S [] (falseExit K site) [] [] [] (S.addLogic (falseExit K site)))
    (body : Checks K D h
      (("$loop" ++ site,{listed := top.listed, params := [], base := S, unavailable := []}) ::
       ("$loop" ++ site ++ ".exit",{listed := [], params := falseExit K site, base := S, unavailable := []}) :: J)
      (enterFlow K S top.listed []) b)
    (proof : K.hasType (S.addLogic (falseExit K site)).logic (K.var (falseExitName site)) K.falseProp) :
    Checks K D h J S (cycleNoExit K site top b) :=
  .loop first entered leaving body (.absurd proof)

omit [DecidableEq T] in
theorem arrayThrough {ty n i} : Through K D (.array ty n) [.elem i] :=
  .elem (t := K.var "") rfl .nil

theorem boolArms {c y yes no tag}
    (hc : OperandOk K D S (.copy (.loc c)) .bool y S)
    (tags : D.variants .bool = some [("true",[]),("false",[])])
    (fresh : S.fresh tag)
    (left : Checks K D h J (armState K S S .bool y tag "true" none []) yes)
    (right : Checks K D h J (armState K S S .bool y tag "false" none []) no) :
    Checks K D h J S (.case (.copy (.loc c)) tag [("true",none,yes),("false",none,no)]) := by
  apply Checks.case hc tags rfl fresh
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> simp
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> simp
  · intro a ha Us h
    simp at ha
    rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us <;> simp [payloadNames]
  intro a ha Us h
  simp at ha
  rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us
  · exact left
  · exact right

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

macro "opProof" : tactic => `(tactic| first
  | exact OperandOk.const ConstOk.unit
  | exact OperandOk.const ConstOk.bool
  | exact OperandOk.const (ConstOk.unsigned (by decide) (by decide))
  | exact OperandOk.const (ConstOk.signed (by decide) (by decide) (by decide))
  | exact OperandOk.copy (PlaceOk.loc rfl) rfl rfl (fragmentValue _ _ _) (by emptyMem)
  | exact OperandOk.copy (PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl) rfl rfl (fragmentValue _ _ _) (by emptyMem)
  | exact OperandOk.move (PlaceOk.openField (PlaceOk.loc rfl) rfl) (fun h => nomatch h) rfl (fragmentValue _ _ _)
      rfl ⟨by emptyMem, rfl, trivial⟩ (by plainWrite; exact ⟨_, _, _, rfl, rfl, Replace.opened rfl Replace.here, rfl⟩)
  | exact OperandOk.move (PlaceOk.loc rfl) (fun h => nomatch h) rfl (fragmentValue _ _ _)
      rfl ⟨by emptyMem, rfl, trivial⟩ (by plainWrite; exact ⟨_, _, _, rfl, rfl, Replace.here, rfl⟩))

omit [DecidableEq T] in
theorem wholeClosed (y : T) : (Content.whole y : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]
omit [DecidableEq T] in
theorem movedClosed : (Content.moved : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]

omit [DecidableEq T] in
theorem fieldClosed (x : String) (t : CTy T L) :
    (Content.opened [(x,t,.moved)] false).hasAnyOpen = false := by
  simp [Content.hasAnyOpen]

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
      | exact fun _ _ => Discardable.moved
      | exact fun _ _ => Discardable.plain rfl
      | exact fun _ _ => Discardable.opened rfl
          (by eachMember (first | exact Discardable.moved | exact Discardable.plain rfl))
      | (intro owned drops; first | (cases owned; done) | (cases drops; done)))
  · eachMember (first | exact movedClosed | exact wholeClosed _ | exact fieldClosed _ _ | decideCore)
  · intro drops
    first
    | exact ⟨_, _, _, _, rfl, rfl, Or.inl rfl⟩
    | exact ⟨_, _, _, _, rfl, rfl, Or.inr (Or.inl ⟨rfl, _, rfl⟩)⟩
    | cases drops
  · rfl
  · exact JumpArgsOk.nil
  · emptyMem))

theorem freshElement {S2 p rp ty x P t args ps σ σ2 ws used held l}
    (hp : PlaceOk K D S p rp ty (.whole t)) (hw : S.canWrite K rp)
    (conv : K.convTy S.logic [] ty (K.substTy σ P)) (ok : LentOk K D S p rp ty l)
    (fresh : S.fresh ("$elem" ++ toString S.logic.length))
    (more : let name := "$elem" ++ toString S.logic.length
            ArgsOk K D (S.addLogic [(name,K.snap l.ty)]) args ps
              ((σ.bind x t).bind (finalName x) (l.final (K.var name))) S2 σ2 ws used held) :
    ArgsOk K D S (.mut p::args) ((x,.mut,P)::ps) σ S2 σ2
      ((l.place,K.var ("$elem" ++ toString S.logic.length))::ws)
      (Proverb.CoreSpec.Use.plain (rp,.mut)::used) ((rp,.mut)::held) := .mut hp hw conv ok fresh more

macro "oneElement" : tactic => `(tactic| (
  apply freshElement
  · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
    · opProof
    · rfl
  · exact ⟨by emptyMem, rfl, rfl⟩
  · rfl
  · exact .part fun _ _ _ h => nomatch h
  · freshId))

-- Reserve a different result name at each call. Core still checks freshness.
theorem freshCall {S2 S3 S3' S4 f args largs us fs σ σ1 σ' ws used R} {binds : List String}
    (pass : Passes K D S f args largs us fs σ S2 ws used)
    (a : D.scopeEnter f.callee = false) (b : D.scopeExit f.callee = false) (ret : fs.ret = .owned R)
    (written : WritesAll K D S2 ws S3)
    (results : GivesOk K S3 σ (binds.take fs.results) (fs.gives.take fs.results) S3' σ1)
    (fresh : S3'.fresh ("$result" ++ toString S.logic.length))
    (post : let r := "$result" ++ toString S.logic.length
            GivesOk K (S3'.addLogic [(r, K.resultTy fs σ1 R)]) (σ1.bind fs.result (K.var r))
              (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ') :
    RValOk K D S (.call f args largs binds us) (K.substTy σ1 R) (K.var ("$result" ++ toString S.logic.length))
      (S4.close (closedBinds fs.closed binds fs.gives)) :=
  .call pass a b ret written results fresh post

macro "callProof" : tactic => `(tactic| (
  apply freshCall
  · apply Passes.intro
    · rfl
    · exact monomorphicCall _ trivial
    · exact ⟨by emptyMem, by emptyMem⟩
    · emptyMem
    · intro h; cases h
    · first
      | (apply ArgsOk.val
         · opProof
         · first
           | exact OperandUses.move (PlaceOk.loc rfl)
           | exact OperandUses.move (PlaceOk.openField (PlaceOk.loc rfl) rfl)
           | exact OperandUses.copy (PlaceOk.loc rfl)
           | exact OperandUses.copy (PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl)
         · rfl
         · exact ArgsOk.nil)
      | (oneElement; oneElement; exact ArgsOk.nil)
    · exact LArgsOk.nil
    · first
      | exact ApartAll.cons ApartFrom.nil ApartAll.nil
      | (apply ApartAll.cons
         · apply ApartFrom.proved
           · exact fun h => nomatch h.1
           · apply PlaceSep.paths
             · rfl
             apply PathSep.elems
             decide
           · rfl
           · exact ApartFrom.nil
         · exact ApartAll.cons ApartFrom.nil ApartAll.nil)
  · rfl
  · rfl
  · rfl
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.part arrayThrough,rfl⟩)
  · exact GivesOk.nil
  · freshId
  · repeat' first | exact GivesOk.nil | (apply GivesOk.cons; freshId)))

theorem enterAt {ls xs ms} {after : Flow T L}
    (fresh : (ls.map Listed.var).Nodup)
    (names : ∀ v ∈ ls.map Listed.var, S.fresh v)
    (typed : Forall₂ (fun (xv : Listed T) (vA : String × L) =>
      vA.1 = xv.var ∧ ∃ rp ty c, PlaceOk K D S xv.at rp ty c ∧
        match xv.value with
        | none => vA.2 = K.snap ty
        | some t => K.hasType S.logic t (K.snap ty) ∧ vA.2 = K.defined (K.snap ty) t)
      ls (listedTypes K S ls))
    (written : WritesAll K D S (ls.map fun v => (v.resolved,K.var v.var)) after)
    (logic : after.logic = S.logic)
    (ok : ∀ x ∈ xs, (Mergeable D S x ∨ x ∈ ms) ∧ x ∉ ls.map Listed.place)
    (eq : enterFlow K S ls xs = {after with locals := unlisted [] xs after, logic := S.logic ++ listedTypes K S ls})
    (holds : after.holds = S.holds)
    (base : after = {S with locals := after.locals, logic := after.logic}) :
    Enters K D S ls [] xs ms [] (enterFlow K S ls xs) := by
  refine ⟨listedTypes K S ls,[],after,by simpa using fresh,by simpa using names,
    typed,written,logic,ok,by emptyMem,.nil,?_⟩
  rw [eq]
  have keep : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l := by
    intro α l; exact List.filter_eq_self.mpr (fun _ _ => rfl)
  have o := congrArg State.opened base
  have a := congrArg State.openParams base
  have c := congrArg State.closedVars base
  have m := congrArg State.module base
  simp [unlisted,holds,keep]
  refine ⟨?_,?_,o,a,c,m⟩ <;> symm <;> apply List.filter_eq_self.mpr <;> intro e _ <;> cases e.1.root <;> rfl

open Lean Elab Tactic in
elab "certificateTrace " message:str : tactic => do
  if let some path ← IO.getEnv "PROVERB_TRACE_CERTIFICATE" then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn message.getString
    out.flush

macro "enterProof" : tactic => `(tactic| (
  certificateTrace "enter apply"
  apply enterAt
  certificateTrace "enter unique"
  · decide
  certificateTrace "enter fresh"
  · eachMember freshId
  certificateTrace "enter typed"
  · repeat' first | exact Forall₂.nil
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl⟩)
  certificateTrace "enter written"
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
  certificateTrace "enter logic"
  · rfl
  certificateTrace "enter merge"
  · eachMember (first
      | exact ⟨Or.inr (by decideCore), by decideCore⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decideCore⟩)
  certificateTrace "enter output"
  all_goals rfl))

private def shapedTypes (K : Logic T L) (shaped : List (String × Content T L)) :
    List (String × L) :=
  shaped.flatMap fun (x,c) =>
    (c.wholePaths .bool []).map fun (fields,ty) => (x ++ "." ++ ".".intercalate fields,K.snap ty)

private theorem enterOwnedAt {ls xs ms shaped} {after entry : Flow T L}
    (fresh : (ls.map Listed.var ++ (shapedTypes K shaped).map Prod.fst).Nodup)
    (names : ∀ v ∈ ls.map Listed.var ++ (shapedTypes K shaped).map Prod.fst, S.fresh v)
    (typed : Forall₂ (fun (xv : Listed T) (vA : String × L) =>
      vA.1 = xv.var ∧ ∃ rp ty c, PlaceOk K D S xv.at rp ty c ∧
        match xv.value with
        | none => vA.2 = K.snap ty
        | some t => K.hasType S.logic t (K.snap ty) ∧ vA.2 = K.defined (K.snap ty) t)
      ls (listedTypes K S ls))
    (written : WritesAll K D S (ls.map fun v => (v.resolved,K.var v.var)) after)
    (logic : after.logic = S.logic)
    (ok : ∀ x ∈ xs, (Mergeable D S x ∨ x ∈ ms) ∧ x ∉ ls.map Listed.place)
    (partly : ∀ e ∈ shaped, e.2.partlyMoved = true ∧ e.1 ∉ ls.map Listed.place ∧
      e.1 ∉ xs ∧ (S.lookup e.1).isSome)
    (leaves : Forall₂ (fun (tT : T × CTy T L) (vA : String × L) =>
      tT.1 = K.var vA.1 ∧ vA.2 = K.snap tT.2)
      (shaped.flatMap fun e => e.2.wholeLeaves .bool) (shapedTypes K shaped))
    (entered : entry =
      {locals := after.locals.map (fun e =>
        match shaped.lookup e.1 with
        | some c => (e.1, {e.2 with content := c})
        | none => if e.1 ∈ xs then (e.1, {e.2 with content := .moved}) else e)
       holds := S.holds
       logic := S.logic ++ listedTypes K S ls ++ shapedTypes K shaped ++ []
       known := after.known.filter fun e =>
        match e.1.root with | .loc x => x ∉ shaped.map Prod.fst | .stat _ => true
       payloads := after.payloads.filter fun e =>
        match e.1.root with | .loc x => x ∉ shaped.map Prod.fst | .stat _ => true
       opened := S.opened
       openParams := S.openParams
       closedVars := S.closedVars
       module := S.module}) :
    Enters K D S ls [] xs ms shaped entry := by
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
  unless goal.isAppOf ``Forall₂ do throwError "expected a pair of related lists"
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
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
  · rfl
  · eachMember (first
      | exact ⟨Or.inr (by decideCore), by decideCore⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decideCore⟩)
  · eachMember (decideCore)
  · normalizePairs
    repeat' first | exact Forall₂.nil | (apply Forall₂.cons; · exact ⟨rfl,rfl⟩)
  · coreReflexivity))

open Lean Meta Elab Tactic in
elab "listedLocalProof" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  unless target.isAppOf ``PlaceOk do throwError "expected a listed local"
  let args := target.getAppArgs
  let state := args[args.size - 5]!
  let .ok place := Kernel.whnf (← getEnv) (← getLCtx) args[args.size - 4]!
    | throwError "cannot reduce the listed place"
  unless place.isAppOf ``Place.loc do throwError "expected a listed local"
  let name := place.getAppArgs.back!
  let lookup ← mkAppM ``State.lookup #[state, name]
  let .ok found := Kernel.whnf (← getEnv) (← getLCtx) lookup
    | throwError "cannot reduce the local lookup"
  unless found.isAppOf ``Option.some do throwError "listed local is absent"
  let .ok localDecl := Kernel.whnf (← getEnv) (← getLCtx) found.getAppArgs.back!
    | throwError "cannot reduce the local declaration"
  let localArgs := localDecl.getAppArgs
  let lookupProof ← mkEqRefl lookup
  let proof := mkAppN (mkConst ``PlaceOk.loc)
    (args.extract 0 (args.size - 5) ++ #[state,name] ++ localArgs.extract 2 localArgs.size ++ #[lookupProof])
  let actual ← inferType proof
  unless ← isDefEq target actual do throwError "listed place is not whole"
  g.assign proof
  replaceMainGoal []

-- Select from the concrete list before applying the constructor. In
-- particular, don't try to unify the final substitution with an unchanged
-- one at each cons, only to backtrack and try the cons constructor.
open Lean Meta Elab Tactic in
elab "listedWholeProof" : tactic => do
  repeat
    let hasHead ← withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      unless target.isAppOf ``ListedWhole do throwError "expected a listed-place judgment"
      let args := target.getAppArgs
      let .ok list := Kernel.whnf (← getEnv) (← getLCtx) args[args.size - 3]!
        | throwError "cannot reduce the listed places"
      if list.isAppOf ``List.cons then return true
      if list.isAppOf ``List.nil then return false
      throwError "expected a concrete list of places"
    if !hasHead then
      evalTactic (← `(tactic| exact ListedWhole.nil))
      break
    evalTactic (← `(tactic| (
      certificateTrace "listed cons"
      apply ListedWhole.cons
      certificateTrace "listed place"
      · listedLocalProof
      certificateTrace "listed definition"
      · exact True.intro)))

open Lean Meta Elab Tactic in
elab "lookupRefl" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,left,right) := (← instantiateMVars (← g.getType)).eq?
    | throwError "expected a local lookup equality"
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) left right do
    throwError "the local lookup equality does not hold by reduction"
  g.assign (← mkEqRefl right)
  replaceMainGoal []

open Lean Meta Elab Tactic in
elab "listedAgreementProof" : tactic => withMainContext do
  evalTactic (← `(tactic| certificateTrace "agree begin"))
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let target ← whnf (← instantiateMVars (← g.getType))
  let .lam _ _ inner _ := target.getAppArgs.back!
    | throwError "expected a listed local"
  let .lam _ _ body _ := inner.getAppArgs.back!
    | throwError "expected the corresponding base local"
  let bodyArgs := body.getAppArgs
  let lookups := #[bodyArgs[0]!, bodyArgs[1]!.getAppArgs[0]!]
  let mut g := g
  for eq in lookups do
    let some (_,lookup,_) := eq.eq? | throwError "expected a local lookup equality"
    let .ok found := Kernel.whnf (← getEnv) (← getLCtx) lookup
      | throwError "cannot reduce a listed local lookup"
    unless found.isAppOf ``Option.some do throwError "listed local is absent"
    let goal ← whnf (← g.getType)
    let args := goal.getAppArgs
    let witness := found.getAppArgs.back!
    let premise ← mkFreshExprMVar (args.back!.beta #[witness])
    let ctor := mkConst ``Exists.intro goal.getAppFn.constLevels!
    g.assign (mkAppN ctor (args ++ #[witness,premise]))
    g := premise.mvarId!
  setGoals (g :: rest)
  evalTactic (← `(tactic| (
    certificateTrace "agree premises"
    refine ⟨?_,?_,?_,?_,?_⟩
    certificateTrace "agree left"
    · lookupRefl
    certificateTrace "agree right"
    · lookupRefl
    certificateTrace "agree type"
    · rfl
    certificateTrace "agree access"
    · rfl
    certificateTrace "agree membership"
    · apply AgreeBut.listed; decideCore)))

macro "arriveProof" : tactic => `(tactic| (
  certificateTrace "arrive exists"
  apply Exists.intro
  certificateTrace "arrive conjunction"
  apply And.intro
  certificateTrace "arrive listed"
  · listedWholeProof
  certificateTrace "arrive refine"
  refine ⟨JumpArgsOk.nil, ?_, rfl, ?_, ?_, rfl⟩
  certificateTrace "arrive agree"
  · eachMember listedAgreementProof
  certificateTrace "arrive moved"
  · eachMember (exact ⟨_,rfl,rfl⟩)
  certificateTrace "arrive shaped"
  · eachMember (exact ⟨_,rfl,by coreReflexivity⟩)))

macro "endProof" : tactic => `(tactic| (
  apply Checks.endE
  · rfl
  · rfl
  · first
    | exact Discardable.moved
    | exact Discardable.plain rfl
    | exact Discardable.opened rfl (by eachMember (first | exact Discardable.moved | exact Discardable.plain rfl))
  · emptyMem))

open Lean Meta Elab Tactic in
elab "rhsProof" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let args := goal.getAppArgs
  let rhs ← whnf args[args.size - 4]!
  let tactic ← match rhs.getAppFn.constName? with
    | some ``RVal.use => `(tactic| (apply RValOk.use; opProof))
    | some ``RVal.call => `(tactic| (callProof))
    | some ``RVal.replace => `(tactic| (
        apply RValOk.replace
        · opProof
        · exact PlaceOk.loc rfl
        · rfl
        · rfl
        · exact ⟨by emptyMem, rfl, trivial⟩
        · rfl
        · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩))
    | head => throwError "no right-hand-side proof for {head}"
  withoutRecover (evalTactic tactic)

-- These are the choices retained by the rule proofs. The other join
-- fields record source arrivals and are absent from the Core statement.
private def proofJoin (listed : List (Listed T)) (unavailable moved : List String)
    (entry : Flow T L) : JoinSummary T L :=
  {incoming := [], unavailable, moved, listed, facts := [], entry}

open Lean Meta in
private partial def joinList (value : Expr) : MetaM Expr := do
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) value
    | throwError "cannot reduce a join list"
  if value.isAppOf ``List.nil then return value
  unless value.isAppOf ``List.cons do
    throwError "a join list did not reduce to a constructor"
  let args := value.getAppArgs
  let .ok item := Kernel.whnf (← getEnv) (← getLCtx) args[1]!
    | throwError "cannot reduce a join entry"
  let rest ← joinList args[2]!
  return mkAppN value.getAppFn #[args[0]!, item, rest]

open Lean Meta in
private def joinForProof (summary state : Expr) (hasExit hasShape : Bool) : MetaM Expr := do
  let field (name : Name) := do
    let value ← instantiateMVars (← mkAppM name #[summary])
    if name != ``JoinSummary.entry then return ← joinList value
    let .ok value := Kernel.whnf (← getEnv) (← getLCtx) value
      | throwError "cannot reduce the join entry state"
    return value
  let listed ← field ``JoinSummary.listed
  let empty := mkApp (mkConst ``List.nil [.zero]) (mkConst ``String)
  let unavailable ← if hasExit then field ``JoinSummary.unavailable else pure empty
  let moved ← if hasExit then field ``JoinSummary.moved else pure empty
  let entry ← if hasShape then field ``JoinSummary.entry else pure state
  mkAppM ``proofJoin #[listed,unavailable,moved,entry]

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
private def closedOperands (statement : Expr) (hasTail : Bool) : MetaM Expr := do
  let mut args := statement.getAppArgs
  -- The final argument of sequential statements is a continuation. Keep
  -- it suspended until its rule is selected.
  for i in [2:args.size - (if hasTail then 1 else 0)] do
    args := args.set! i (← normalizeCoreData args[i]!)
  return mkAppN statement.getAppFn args

-- Select the constructor before solving premises. In particular, keep the
-- join summary available until its ordinary or partial entry has been chosen.
open Lean Meta Elab Tactic in
elab "coreBodyProof" : tactic => withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  unless goal.isAppOf ``Checks do throwError "expected a Core statement judgment"
  let trace ← IO.getEnv "PROVERB_TRACE_CERTIFICATE"
  let raw := goal.getAppArgs.back!
  if let some path := trace then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn s!"select: {raw.getAppFn.constName?}"
    out.flush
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
  if let some path := trace then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn s!"prepare: {body.getAppFn.constName?}"
    out.flush
  let args := goal.getAppArgs
  let i := args.size - 2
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
      let exit ← joinForProof bodyArgs[j+1]! state true false
      pure (mkAppN body.getAppFn ((bodyArgs.set! j top).set! (j+1) exit))
    else if head == some ``cycleNoExit then
      let j := bodyArgs.size - 2
      pure (mkAppN body.getAppFn (bodyArgs.set! j (← joinForProof bodyArgs[j]! state false false)))
    else
      match head with
      | some ``Stmt.ret | some ``Stmt.jump | some ``Stmt.break | some ``Stmt.continue =>
        closedOperands body false
      | some ``Stmt.assign | some ``Stmt.var | some ``Stmt.endE | some ``Stmt.unpack | some ``Stmt.case | some ``Stmt.pack =>
        closedOperands body true
      | _ => pure body
  let args := ((((args.set! i state).set! (i-1) joins).set! (i-2) signature).set! (i+1) body)
  if let some path := trace then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn s!"replace: {head}"
    out.flush
  let g ← g.replaceTargetDefEq (mkAppN goal.getAppFn args)
  replaceMainGoal [g]
  let tactic ← match body.getAppFn.constName? with
    | some ``Stmt.ret => `(tactic| (checkReturn))
    | some ``cycleNoExit => `(tactic| (
        apply checkCycleNoExit
        · arriveProof
        · enterProof
        · refine ⟨[],[],_,by decide,by eachMember freshId,.nil,.nil,rfl,by emptyMem,by emptyMem,.nil,rfl⟩
        rotate_left
        · rfl))
    | some ``cycle => `(tactic| (
        certificateTrace "cycle apply"
        apply checkCycle
        certificateTrace "cycle arrival"
        · arriveProof
        certificateTrace "cycle enter"
        · enterProof
        certificateTrace "cycle leave"
        · enterProof
        certificateTrace "cycle done"))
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
           eachMemberGoal (intro tys same
                           simp [List.lookup] at same
                           subst tys))))
    | some ``Stmt.jump => `(tactic| (apply Checks.jump rfl; arriveProof))
    | some ``Stmt.unpack => `(tactic| (
        apply Checks.unpack
        · exact PlaceOk.loc rfl
        · rfl
        · exact fun h => h
        · exact fragmentValue _ _ _
        · exact ⟨by emptyMem,rfl,trivial⟩
        · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩))
    | some ``Stmt.var => `(tactic| (
        apply Checks.var
        · freshId
        · rfl
        · exact fragmentValue _ _ _))
    | some ``Stmt.assign =>
      let place := body.getAppArgs[body.getAppNumArgs - 3]!
      if place.isAppOf ``Place.field then
        `(tactic| (
          apply Checks.assign
          · exact PlaceOk.openField (PlaceOk.loc rfl) rfl
          · exact ⟨by emptyMem, rfl, trivial⟩
          · rfl
          · rhsProof
          · rfl
          · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.opened rfl Replace.here,rfl⟩))
      else `(tactic| (
        apply Checks.assign
        · exact PlaceOk.loc rfl
        · exact ⟨by emptyMem, rfl, trivial⟩
        · rfl
        · rhsProof
        · rfl
        · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩))
    | some ``Stmt.pack => `(tactic| (
        apply Checks.pack
        · exact PlaceOk.loc rfl
        · rfl
        · rfl
        · repeat' first | exact Forall₂.nil | (apply Forall₂.cons; · rfl)
        · eachMember (intro ty found; cases found; rfl)
        · exact ⟨by emptyMem, rfl, trivial⟩
        · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩))
    | some ``Stmt.endE => `(tactic| (endProof))
    | head => throwError "no Core statement proof for {head}"
  if let some path := trace then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn s!"prove: {head}"
    out.flush
  withoutRecover (evalTactic tactic)
  if let some path := trace then
    let out ← IO.FS.Handle.mk path .append
    out.putStrLn s!"proved: {head}"
    out.flush

open Lean Elab Tactic in
partial def proveBody : TacticM Unit := do
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| coreBodyProof))
    proveBody

open Lean Elab Tactic in
elab "coreSteps" : tactic => do
  evalTactic (← `(tactic| refine ⟨(fun h => nomatch h), ?_⟩))
  proveBody

end Reference.Shared
