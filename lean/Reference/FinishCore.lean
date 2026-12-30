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
macro "freshId" : tactic => `(tactic| (unfold State.fresh; first | decide | decide +kernel))
macro "eachMember" tac:tacticSeq : tactic => `(tactic| (
  repeat first | emptyMem | (apply everyCons; (solve | $tac))))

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
      | (intro owned drops; solve | cases owned | cases drops))
  · eachMember (first | exact movedClosed | exact wholeClosed _ | exact fieldClosed _ _ | decide +kernel)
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
         · first | exact OperandUses.move (PlaceOk.loc rfl) | exact OperandUses.copy (PlaceOk.loc rfl)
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

macro "enterProof" : tactic => `(tactic| (
  apply enterAt
  · first | decide | decide +kernel
  · eachMember freshId
  · repeat' first | exact Forall₂.nil
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl⟩)
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
  · rfl
  · eachMember (first
      | exact ⟨Or.inr (by decide), by decide⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decide⟩)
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

macro "enterOwnedProof" : tactic => `(tactic| (
  apply enterOwnedAt
  · decide +kernel
  · eachMember freshId
  · repeat' first | exact Forall₂.nil
                  | (apply Forall₂.cons; exact ⟨rfl,_,_,_,PlaceOk.loc rfl,rfl⟩)
  · repeat' first | exact WritesAll.nil
                  | (apply WritesAll.cons; plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
  · rfl
  · eachMember (first
      | exact ⟨Or.inr (by decide +kernel), by decide +kernel⟩
      | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, by decide +kernel⟩)
  · eachMember (decide +kernel)
  · repeat' first | exact Forall₂.nil | (apply Forall₂.cons (And.intro rfl rfl))
  · rfl))

macro "arriveProof" : tactic => `(tactic| (
  apply Exists.intro
  apply And.intro
  · repeat' first | exact ListedWhole.nil | (apply ListedWhole.cons; exact PlaceOk.loc rfl; exact True.intro)
  refine ⟨JumpArgsOk.nil, ?_, rfl, ?_, ?_, rfl⟩
  · eachMember (exact ⟨_,_,rfl,rfl,rfl,rfl,AgreeBut.listed (by decide)⟩)
  · eachMember (exact ⟨_,rfl,rfl⟩)
  · eachMember (exact ⟨_,rfl,rfl⟩)))

macro "coreSteps" : tactic => `(tactic| (
  refine ⟨(fun h => nomatch h), ?_⟩
  repeat' first
    | checkReturn
    | (apply checkCycleNoExit
       · arriveProof
       · enterProof
       · refine ⟨[],[],_,by decide,by eachMember freshId,.nil,.nil,rfl,by emptyMem,by emptyMem,.nil,rfl⟩
       rotate_left
       · rfl)
    | (apply checkCycle
       · arriveProof
       · enterProof
       · enterProof)
    | (apply Checks.break rfl; arriveProof)
    | (apply Checks.continue rfl; arriveProof)
    | (apply checkSplit; · first | enterProof | enterOwnedProof)
    | (apply boolArms
       · opProof
       · rfl
       · freshId)
    | (apply Checks.jump rfl; arriveProof)
    | (apply Checks.unpack
       · exact PlaceOk.loc rfl
       · rfl
       · exact fun h => h
       · exact fragmentValue _ _ _
       · exact ⟨by emptyMem,rfl,trivial⟩
       · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
    | (apply Checks.var
       · freshId
       · rfl
       · exact fragmentValue _ _ _)
    | (apply Checks.assign
       · exact PlaceOk.loc rfl
       · exact ⟨by emptyMem, rfl, trivial⟩
       · rfl
       · first
         | (apply RValOk.use; opProof)
         | (apply RValOk.replace
            · opProof
            · exact PlaceOk.loc rfl
            · rfl
            · rfl
            · exact ⟨by emptyMem, rfl, trivial⟩
            · rfl
            · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
         | callProof
       · rfl
       · plainWrite; exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
    | (apply Checks.endE
       · rfl
       · rfl
       · first | exact Discardable.plain rfl | exact Discardable.moved
       · emptyMem)))

end Reference.Shared
