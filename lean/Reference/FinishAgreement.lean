import Reference.FinishStraightValidity

namespace Reference.Shared
open Proverb.CoreSpec

private theorem number_fits (accepted : Build.Yields (typeAtom w env p (.num n width signed)) ty) :
    fits n width signed = true := by
  cases h : fits n width signed with
  | true => rfl
  | false =>
    have failed : RuleSite.resolve ["expression type","literal fits"]
        (RuleSite.claims allRules {node := .atom (.num n width signed),world := w,locals := env}
          typingRules) = .error (.reject ["types.literal.range"]) := by
      simp [RuleSite.claims,allRules,typingRules,opsReachable,typesPrimitive,typesLiteralRange,
        opsIntNeg,valuesPlace,valuesModesCallSite,typesStructLiteral,valuesElementMove,typesArray,
        opsStatementValue,opsStatementResult,typesClassCopy,modNamesCollision,typesDeclFinite,atomType,h]
      rfl
    change ((RuleSite.run .typing p _ _ _).run allRules _).result = _ at accepted
    exact (RuleSite.run_failed failed _ accepted).elim

private theorem returnNumber_fits (accepted : TypingStage.Valid p (.ret (.num n width signed))) :
    fits n width signed = true := by
  unfold TypingStage.Valid at accepted
  obtain ⟨_,_,typed⟩ := Build.stage_accept accepted.2
  obtain ⟨_,_,ret⟩ := Build.stage_accept typed
  obtain ⟨_,literal,_⟩ := Build.stage_accept ret
  exact number_fits literal

private theorem savedLiteralReturn {T L : Type} [DecidableEq T] (K : Logic T L)
    (laws : LogicLaws K) (w : World) (primitive : Ty) (literal : Const) (x : String)
    (valid : ConstOk literal (primitive.core : CTy T L)) :
    CoreStage.Valid K w {params := [], result := primitive}
      (.var x primitive.core
        (.assign (.loc x) (.use (.const literal)) (.ret (.copy (.loc x)) []))) := by
  let value := K.const literal
  let ty : CTy T L := primitive.core
  have copyable : w.copies ty = true := by cases primitive <;> cases valid <;> rfl
  have plain : w.cleanup ty = false := by cases primitive <;> cases valid <;> rfl
  have sized : ty.unsized = false := by cases primitive <;> rfl
  have runtime : ty.isLogical = false := by cases primitive <;> rfl
  let moved : State T L := {locals := [(x,{ty,content := .moved})]}
  let whole : State T L := {locals := [(x,{ty,content := .whole value})]}
  have movedHere : moved.lookup x = some {ty,content := .moved} := by
    simp [moved,State.lookup]
  have wholeHere : whole.lookup x = some {ty,content := .whole value} := by
    simp [whole,State.lookup]
  refine ⟨(fun h => nomatch h), Checks.var ?_ sized ?_⟩
  · simp [State.fresh,State.names,Header.sig]
  · refine Checks.assign (S1 := moved) (S2 := whole) (rp := path x)
      (.loc movedHere) ⟨?_,?_⟩ runtime (.use (.const valid))
      (laws.conv_refl _ primitive) ?_ ?_
    · intro e mem
      cases mem
    · change moved.exclusive (path x)
      simp [State.exclusive,path,movedHere,Content.sharedOpenOn]
    · change WritesHere K (declarations K w) moved (path x) (.whole value) whole
      refine ⟨x,_,.whole value,rfl,movedHere,.here,?_⟩
      simp [moved,whole,State.setContent,State.forget]
    · apply Checks.ret
      · rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · intro _ h; cases h
      · exact .copy (.loc wholeHere) copyable sized (by intro _ h; cases h)
      · exact laws.conv_refl _ primitive
      · exact ListedWhole.nil
      · intro e mem _
        simp [whole] at mem
        subst e
        exact Discardable.plain plain
      · intro e mem
        simp [whole] at mem
        subst e
        simp [Content.hasAnyOpen]
      · exact fun h => nomatch h
      · rfl
      · exact JumpArgsOk.nil
      · intro _ h; cases h

inductive PrimitiveLiteral : Atom → Ty → Const → Prop
  | unit : PrimitiveLiteral .unit .unit .unit
  | bool : PrimitiveLiteral (.bool v) .bool (.bool v)
  | int : PrimitiveLiteral (.num n width signed) (.int width signed false) (.int n width signed false)

private theorem PrimitiveLiteral.correct {T L : Type}
    (literal : PrimitiveLiteral atom primitive constant) (typing : TypingStage.Valid p (.ret atom)) :
    ConstOk constant (primitive.core : CTy T L) := by
  cases literal with
  | unit => exact .unit
  | bool => exact .bool
  | int => exact CoreStage.literalRange _ _ _ (returnNumber_fits typing)

/-- Agreement for a function with no parameters that returns a primitive
literal. The lower candidate may use a temporary of its own choosing. -/
theorem literalAgreement {T L : Type} [DecidableEq T] [DecidableEq L] (K : Logic T L)
    (laws : LogicLaws K) (w : World) (raw : Tree) (literal : PrimitiveLiteral atom primitive constant)
    {plan : Plan T L} {body : Stmt T L}
    (typing : TypingStage.Valid ⟨w,{params := [], result := primitive},raw⟩ (.ret atom))
    (source : SourceStage.Valid K ⟨w,{params := [], result := primitive},.ret atom⟩ plan)
    (lowered : LoweringStage.Valid K {params := [], result := primitive} plan body) :
    CoreStage.Valid K w {params := [], result := primitive} body := by
  let h : Header := {params := [],result := primitive}
  let v : Selected T L := ⟨primitive.core,.const constant,K.const constant,initial K h,none⟩
  have ok := literal.correct (T := T) (L := L) typing
  unfold SourceStage.Valid SourceStage.ValidWith at source
  cases source with
  | ret picked cleanup shape =>
    have correct : Build.Yields
        (select K (sourceRules K) w {flow := initial K h} "body" atom) v := by
      cases literal <;> rfl
    have unchanged : atom.rename (TypingCandidate.name []) = atom := by
      cases literal <;> rfl
    change Build.Yields
      (select K (sourceRules K) w {flow := initial K h} "body" (atom.rename (TypingCandidate.name []))) _
      at picked
    rw [unchanged] at picked
    have chosen := Work.Outcome.accept.inj (picked.symm.trans correct)
    cases chosen
    have noCleanup : Build.Yields (exits (sourceRules K) w "body" v.after) [] := rfl
    have empty := Work.Outcome.accept.inj (cleanup.symm.trans noCleanup)
    cases empty
    cases shape
    unfold LoweringStage.Valid at lowered
    cases lowered with
    | direct _ => exact CoreStage.constantReturn K laws w primitive constant ok
    | ret cleanup =>
      cases cleanup
      exact CoreStage.constantReturn K laws w primitive constant ok
    | saved _ _ cleanup =>
      cases cleanup
      exact savedLiteralReturn K laws w primitive constant _ ok
  | result => cases literal

end Reference.Shared
