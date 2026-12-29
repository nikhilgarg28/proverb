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
theorem checkSplit {c us ms yes no k}
    (entry : Enters K D S [] [] us ms [] (merge S us))
    (body : Checks K D h J (merge S us) k)
    (rest : Checks K D h (("$join",{listed := [], params := [], base := S, unavailable := us, moved := ms})::J) S
      (.case (.copy (.loc c)) "$arm" [("true",none,yes),("false",none,no)])) :
    Checks K D h J S (split c us ms yes no k) := .join entry body rest

omit [DecidableEq T] in
theorem arrayThrough {ty n i} : Through K D (.array ty n) [.elem i] :=
  .elem (t := K.var "") rfl .nil

theorem boolArms {c y yes no}
    (hc : OperandOk K D S (.copy (.loc c)) .bool y S)
    (tags : D.variants .bool = some [("true",[]),("false",[])])
    (fresh : S.fresh "$arm")
    (left : Checks K D h J (armState K S S .bool y "$arm" "true" none []) yes)
    (right : Checks K D h J (armState K S S .bool y "$arm" "false" none []) no) :
    Checks K D h J S (.case (.copy (.loc c)) "$arm" [("true",none,yes),("false",none,no)]) := by
  apply Checks.case hc tags rfl fresh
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
macro "freshId" : tactic => `(tactic| (unfold State.fresh; decide))
macro "eachMember" tac:tacticSeq : tactic => `(tactic| (
  repeat first | emptyMem | (apply everyCons; (solve | $tac))))

macro "opProof" : tactic => `(tactic| first
  | exact OperandOk.const ConstOk.unit
  | exact OperandOk.const ConstOk.bool
  | exact OperandOk.const (ConstOk.unsigned (by decide) (by decide))
  | exact OperandOk.const (ConstOk.signed (by decide) (by decide) (by decide))
  | exact OperandOk.copy (PlaceOk.loc rfl) rfl rfl (by emptyMem)
  | exact OperandOk.copy (PlaceOk.wholeField (PlaceOk.loc rfl) rfl rfl) rfl rfl (by emptyMem)
  | exact OperandOk.move (PlaceOk.loc rfl) (fun h => nomatch h) rfl rfl
      ⟨by emptyMem, rfl, trivial⟩ ⟨_, _, _, rfl, rfl, Replace.here, rfl⟩)

omit [DecidableEq T] in
theorem wholeClosed (y : T) : (Content.whole y : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]
omit [DecidableEq T] in
theorem movedClosed : (Content.moved : Content T L).hasAnyOpen = false := by simp [Content.hasAnyOpen]

macro "checkReturn" : tactic => `(tactic| (
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · emptyMem
  · opProof
  · rfl
  · repeat' first | exact ListedWhole.nil | (apply ListedWhole.cons; exact PlaceOk.loc rfl; exact True.intro)
  · eachMember (first | exact fun _ => Discardable.moved | exact fun _ => Discardable.plain rfl
                      | exact fun q => nomatch q)
  · eachMember (first | exact movedClosed | exact wholeClosed _)
  · first | exact fun _ => ⟨_, _, _, _, rfl, rfl, Or.inl ⟨_, rfl⟩⟩ | exact fun q => nomatch q
  · rfl
  · exact JumpArgsOk.nil
  · emptyMem))

macro "oneElement" name:str : tactic => `(tactic| (
  apply ArgsOk.mut (v := $name)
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
    · exact ⟨True.intro, rfl, rfl, rfl, IndicesOk.nil, by emptyMem, by emptyMem, by emptyMem, by emptyMem⟩
    · exact ⟨by emptyMem, by emptyMem⟩
    · emptyMem
    · intro h; cases h
    · first
      | (apply ArgsOk.val
         · opProof
         · first | exact OperandUses.move (PlaceOk.loc rfl) | exact OperandUses.copy (PlaceOk.loc rfl)
         · rfl
         · exact ArgsOk.nil)
      | (oneElement "$left"; oneElement "$right"; exact ArgsOk.nil)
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
                  | (apply WritesAll.cons; exact ⟨_,_,_,rfl,rfl,Replace.part arrayThrough,rfl⟩)
  · exact GivesOk.nil
  · freshId
  · repeat' first | exact GivesOk.nil | (apply GivesOk.cons; freshId)))

macro "enterProof" : tactic => `(tactic| (
  refine ⟨[], [], _, by decide, by emptyMem, .nil, .nil, ?_, by emptyMem, .nil, rfl⟩
  eachMember (first
    | exact ⟨Or.inr (by decide), List.not_mem_nil⟩
    | exact ⟨Or.inl ⟨_,rfl,rfl,rfl,by emptyMem⟩, List.not_mem_nil⟩)))

macro "coreSteps" : tactic => `(tactic| (
  refine ⟨(fun h => nomatch h), ?_⟩
  repeat' first
    | checkReturn
    | (apply checkSplit; enterProof)
    | (apply boolArms
       · opProof
       · rfl
       · freshId)
    | (apply Checks.jump rfl
       refine ⟨_, ListedWhole.nil, JumpArgsOk.nil, by emptyMem, rfl, ?_, by emptyMem, rfl⟩
       eachMember (exact ⟨_,rfl,rfl⟩))
    | (apply Checks.var
       · freshId
       · rfl)
    | (apply Checks.assign
       · exact PlaceOk.loc rfl
       · exact ⟨by emptyMem, rfl, trivial⟩
       · rfl
       · first | (apply RValOk.use; opProof) | callProof
       · rfl
       · exact ⟨_,_,_,rfl,rfl,Replace.here,rfl⟩)
    | (apply Checks.endE
       · rfl
       · rfl
       · exact Discardable.plain rfl
       · emptyMem)))

macro "typeSteps" : tactic => `(tactic| (
  repeat' first
    | apply Each.nil
    | apply Each.later | apply Each.cons
    | (constructor)
    | apply Test.fail))

macro "sourceSteps" : tactic => `(tactic| (
  repeat' first
    | apply Source.badLet rfl | apply Source.badReturn rfl | apply Source.badCall rfl
    | apply Source.openField rfl rfl rfl rfl | apply Source.result rfl rfl
    | apply Read.copy rfl rfl | apply Read.move rfl rfl | apply Read.field rfl rfl rfl
    | apply Read.unit | apply Read.bool | apply Read.num
    | (apply Join.agree; rfl; rfl; rfl; rfl; rfl; rfl; enterProof)
    | apply Source.done | apply Source.ret | apply Source.bind | apply Source.call
    | apply Source.branch rfl | apply Source.elements rfl rfl rfl rfl))

macro "lowerSteps" : tactic => `(tactic| (
  repeat' first
    | apply Fill.fact rfl rfl | apply Fill.compute rfl rfl rfl | apply Fill.linear rfl rfl rfl rfl
    | apply Fill.refuted rfl rfl rfl rfl | apply Fill.deferred rfl rfl rfl rfl
    | apply Close.nil | apply Close.drop | apply Close.endLocal
    | apply Lower.done | apply Lower.fault | apply Lower.ret | apply Lower.bind
    | apply Lower.result | apply Lower.call | apply Lower.elements | apply Lower.branch rfl rfl))

macro "deriveSlice" : tactic => `(tactic| (
  first
    | exact Pipeline.disabled rfl
    | (apply Pipeline.typing rfl
       · typeSteps
       · rfl)
    | (apply Pipeline.run rfl
       · typeSteps
       · rfl
       · sourceSteps
       · lowerSteps
       · first | exact Core.stopped | (apply Core.checked; coreSteps))))

end Reference.Shared
