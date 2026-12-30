import Reference.FinishStraightValidity

namespace Reference.Shared
open Proverb.CoreSpec

/-- Core calls may name an ignored result in their logic context. That
name has no source binding or fact and is absent after projecting Core
back to the source-visible state. All other state components agree. -/
def hideFacts (hidden : List String) (s : State T L) : State T L :=
  {s with logic := s.logic.filter fun (name,_) => name ∉ hidden}

structure Related (names : Bindings) (source : Context T L) (core : State T L) : Prop where
  state : ∃ hidden, hideFacts hidden core = source.flow ∧
    ∀ x ∈ hidden, x ∈ core.logic.map Prod.fst ∧ x ∉ source.flow.names
  bindings : ∀ pair ∈ names, pair.2 ∈ source.flow.locals.map Prod.fst

theorem relatedEntry (K : Logic T L) (h : Header) :
    Related (h.params.map fun (x,_,_) => (x,x)) {flow := initial K h} (initial K h) := by
  refine ⟨⟨[],?_,by simp⟩,?_⟩
  · have all : (initial K h).logic.filter (fun _ => true) = (initial K h).logic :=
      List.filter_eq_self.mpr (by simp)
    simp [hideFacts,all]
  intro pair mem
  obtain ⟨⟨name,mode,ty⟩,param,rfl⟩ := List.mem_map.mp mem
  simp only [initial,Header.sig,List.map_map,List.mem_map,Function.comp_apply]
  exact ⟨(name,mode,ty),param,rfl⟩

theorem coreAtEntry [DecidableEq T] (K : Logic T L) (w : World) (h : Header) (body : Stmt T L) :
    CoreStage.Valid K w h body ↔ Checks K (declarations K w) (h.sig K) [] (initial K h) body := by
  constructor
  · intro valid
    exact valid.2
  · exact fun checked => ⟨(fun erased => nomatch erased),checked⟩

theorem Related.addLocal {source : Context T L} {core : State T L} (related : Related names source core) (fresh : core.fresh y)
    (x : String) (entry : Local T L) :
    Related ((x,y)::names) {source with flow := source.flow.addLocal y entry} (core.addLocal y entry) := by
  obtain ⟨hidden,same,visible⟩ := related.state
  refine ⟨⟨hidden,?_,?_⟩,?_⟩
  · change (hideFacts hidden core).addLocal y entry = source.flow.addLocal y entry
    rw [same]
  · intro z mem
    obtain ⟨declared,unused⟩ := visible z mem
    have distinct : z ≠ y := by
      intro eq
      subst z
      exact fresh (by simp [State.names,declared])
    exact ⟨declared, by simpa [State.names,State.addLocal,distinct] using unused⟩
  · intro pair mem
    rcases List.mem_cons.mp mem with rfl | previous
    · simp [State.addLocal]
    · simp [State.addLocal,related.bindings pair previous]

private theorem keep_names_take [DecidableEq T] (flow : Flow T L) (x : String) :
    (take flow x).locals.map Prod.fst = flow.locals.map Prod.fst := by
  simp only [take,State.setContent,State.forget,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  split <;> rfl

theorem Related.moveRoot [DecidableEq T] {source : Context T L} {core : State T L} (related : Related names source core) (x : String) :
    Related names {source with flow := take source.flow x} (take core x) := by
  obtain ⟨hidden,same,visible⟩ := related.state
  refine ⟨⟨hidden,?_,?_⟩,?_⟩
  · change take (hideFacts hidden core) x = take source.flow x
    rw [same]
  · intro z mem
    obtain ⟨declared,unused⟩ := visible z mem
    have namesUnchanged : (take source.flow x).names = source.flow.names := by
      unfold State.names
      rw [keep_names_take]
      rfl
    exact ⟨declared,by simpa only [namesUnchanged] using unused⟩
  · intro pair mem
    exact (keep_names_take source.flow x).symm ▸ related.bindings pair mem

theorem Related.visibleNames {source : Context T L} {core : State T L} (related : Related names source core) :
    source.flow.names ⊆ core.names := by
  obtain ⟨hidden,same,_⟩ := related.state
  intro name member
  rw [← same] at member
  simp only [State.names,hideFacts,List.mem_append,or_assoc] at member ⊢
  rcases member with inLocal | inHold | inLogic
  · exact .inl inLocal
  · exact .inr (.inl inHold)
  · obtain ⟨fact,member,found⟩ := List.mem_map.mp inLogic
    exact .inr (.inr (List.mem_map.mpr ⟨fact,(List.mem_filter.mp member).1,found⟩))

theorem Related.addHidden {source : Context T L} {core : State T L} (related : Related names source core)
    (fresh : core.fresh x) (fact : L) :
    Related names source (core.addLogic [(x,fact)]) := by
  obtain ⟨hidden,same,old⟩ := related.state
  have noSource : x ∉ source.flow.names := fun mem => fresh (related.visibleNames mem)
  have noCoreFact : x ∉ core.logic.map Prod.fst := by
    intro mem
    exact fresh (by simp [State.names,mem])
  have kept : hideFacts (x::hidden) (core.addLogic [(x,fact)]) = hideFacts hidden core := by
    have unchanged : (core.logic.filter fun (name,_) => name ∉ x::hidden) =
        core.logic.filter (fun (name,_) => name ∉ hidden) := by
      apply List.filter_congr
      intro entry member
      have different : entry.1 ≠ x := by
        intro equal
        exact noCoreFact (List.mem_map.mpr ⟨entry,member,equal⟩)
      simp [different]
    simp only [hideFacts,State.addLogic,List.filter_append,unchanged]
    simp
  refine ⟨⟨x::hidden,kept.trans same,?_⟩,related.bindings⟩
  intro y member
  rcases List.mem_cons.mp member with rfl | previous
  · exact ⟨by simp [State.addLogic],noSource⟩
  · obtain ⟨declared,unused⟩ := old y previous
    exact ⟨by simp [State.addLogic,declared],unused⟩

/-- Hole evidence remains usable at the same program point in Core, whose
context may contain fresh result names that the source cannot mention. -/
theorem Related.hasType (K : Logic T L) (laws : LogicLaws K)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (proved : K.hasType source.flow.logic proof ty) : K.hasType core.logic proof ty := by
  obtain ⟨hidden,same,_⟩ := related.state
  rw [← same] at proved
  exact laws.hasType_with_hidden hidden core.logic proof ty proved

/-- An accepted bare value use has the same effect in Core. In the move
case both states mark the same root unavailable. -/
theorem Related.selectLocal [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (p x : String) (ty : Ty)
    (localHere : source.flow.lookup x = some ⟨ty.core,m,.whole value⟩)
    (noHolds : source.flow.holds = [])
    (accepted : Build.Yields (select K (sourceRules K) w source p (.localVar x)) selected) :
    ∃ post, OperandOk K (declarations K w) core selected.op selected.ty selected.value post ∧
      Related names {source with flow := selected.after} post := by
  obtain ⟨hidden,same,_⟩ := related.state
  have coreLocal := (congrArg (fun s : State T L => s.lookup x) same).trans localHere
  have coreHolds := (congrArg State.holds same).trans noHolds
  rcases CoreStage.selectedLocal K w source p x ty localHere accepted with
    ⟨copyable,rfl⟩ | ⟨noncopy,rfl,rfl⟩
  · exact ⟨core,CoreStage.copyLocal K w core x ty coreLocal copyable coreHolds,related⟩
  · exact ⟨take core x,CoreStage.moveLocal K w core x ty coreLocal noncopy coreHolds,related.moveRoot x⟩

private theorem operandUse [DecidableEq T] {K : Logic T L} {D : Decls T L}
    {op : Operand T L} (ok : OperandOk K D state op ty value post) :
    ∃ uses, OperandUses K D state op uses ∧ ApartAll K state.logic uses [] := by
  cases ok with
  | copy located _ _ _ => exact ⟨_,.copy located,.cons .nil .nil⟩
  | move located _ _ _ _ _ => exact ⟨_,.move located,.cons .nil .nil⟩
  | const => exact ⟨[],.const,.nil⟩
  | param => exact ⟨[],.param,.nil⟩
  | fnAddr => exact ⟨[],.fnAddr,.nil⟩

/-- A one-argument by-value call with no logical arguments or results
adds only the fresh name for its runtime result. -/
theorem byValueCall [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (f param resultName : String) (argument result : Ty) {op : Operand T L}
    (declared : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)],result} : Header).sig K))
    (evaluated : OperandOk K (declarations K w) before op argument.core value after)
    (fresh : after.fresh resultName) :
    RValOk K (declarations K w) before (.call {callee := .fn f} [.val op] [] [] [])
      result.core (K.var resultName) (after.addLogic [(resultName,K.snap result.core)]) := by
  obtain ⟨uses,usage,apart⟩ := operandUse evaluated
  let header : Header := {params := [(param,.val,argument)],result}
  let σ : Inst T L := ({} : Inst T L).bind param value
  have pass : Passes K (declarations K w) before {callee := .fn f} [.val op] [] []
      (header.sig K) σ after [] [] := by
    apply Passes.intro
    · exact declared
    · exact ⟨True.intro,rfl,rfl,rfl,IndicesOk.nil,by simp,by simp,by simp,by simp⟩
    · exact ⟨by simp,by simp⟩
    · intro _ member; cases member
    · intro h; cases h
    · refine .val evaluated usage ?_ .nil
      rw [laws.subst_represented]
      exact laws.conv_refl _ argument
    · exact .nil
    · simpa using apart
  have call := RValOk.call (binds := []) (r := resultName) pass rfl rfl rfl WritesAll.nil GivesOk.nil fresh
    (GivesOk.nil (S := after.addLogic [(resultName,K.resultTy (header.sig K) σ result.core)])
      (σ := σ.bind (header.sig K).result (K.var resultName)))
  simpa [header,Header.sig,Logic.resultTy,closedBinds,laws.subst_represented] using call

theorem Related.ignoreCallResult [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (f param ghost : String) (argument result : Ty) {op : Operand T L}
    (declared : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)],result} : Header).sig K))
    (evaluated : OperandOk K (declarations K w) before op argument.core value core)
    (fresh : core.fresh ghost) :
    ∃ post, RValOk K (declarations K w) before (.call {callee := .fn f} [.val op] [] [] [])
      result.core (K.var ghost) post ∧ Related names source post :=
  ⟨_,byValueCall K laws w f param ghost argument result declared evaluated fresh,
    related.addHidden fresh (K.snap result.core)⟩

private theorem lookupAdded {s : State T L} {x : String} (entry : Local T L) (fresh : s.fresh x) :
    (s.addLocal x entry).lookup x = some entry := by
  have none : s.locals.lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    intro e mem
    apply bne_iff_ne.mpr
    intro eq
    exact fresh (by simp [State.names,List.mem_map.mpr ⟨e,mem,eq.symm⟩])
  simp [State.addLocal,State.lookup,List.lookup_append,none]

/-- A Core declaration starts with an uninitialized slot. Evaluating
the initializer and filling the slot establishes the relation at the
next source statement. -/
theorem Related.bindStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {before after : State T L} {rhs : RVal T L}
    (related : Related names source after) (x y : String) (ty : Ty) (value : T)
    (freshBefore : before.fresh y) (freshAfter : after.fresh y)
    (noHolds : before.holds = []) (noKnown : after.known = []) (noPayloads : after.payloads = [])
    (evaluated : RValOk K (declarations K w) (before.addLocal y {ty := ty.core,content := .moved})
      rhs ty.core value (after.addLocal y {ty := ty.core,content := .moved})) :
    let post := after.addLocal y {ty := ty.core,content := .whole value}
    Related ((x,y)::names) {source with flow := source.flow.addLocal y {ty := ty.core,content := .whole value}}
      post ∧
    ∀ sig joins tail, Checks K (declarations K w) sig joins post tail →
      Checks K (declarations K w) sig joins before (.var y ty.core (.assign (.loc y) rhs tail)) := by
  refine ⟨related.addLocal freshAfter x _,?_⟩
  intro sig joins tail rest
  let entry : Local T L := {ty := ty.core,content := .moved}
  let moved := after.addLocal y entry
  have lookupBefore := lookupAdded entry freshBefore
  have lookupAfter := lookupAdded entry freshAfter
  have sized : (ty.core : CTy T L).unsized = false := by cases ty <;> rfl
  have runtime : (ty.core : CTy T L).isLogical = false := by cases ty <;> rfl
  refine .var freshBefore sized
    (.assign (S2 := after.addLocal y {ty := ty.core,content := .whole value})
      (.loc lookupBefore) ⟨?_,?_⟩ runtime evaluated (laws.conv_refl _ ty) ?_ rest)
  · intro e mem
    simp [State.held,State.addLocal,noHolds] at mem
  · change (before.addLocal y entry).exclusive (path y)
    simp [State.exclusive,path,lookupBefore,entry,Content.sharedOpenOn]
  · change Writes K (declarations K w) moved (path y) (.whole value)
      (after.addLocal y {ty := ty.core,content := .whole value})
    unfold Writes
    have noPayload : moved.payloadUnder (path y) = none := by
      simp [State.payloadUnder,moved,State.addLocal,noPayloads]
    rw [noPayload]
    refine ⟨y,_,.whole value,rfl,lookupAfter,.here,?_⟩
    have unchanged : after.locals.map (fun e =>
        if e.1 = y then (e.1,{e.2 with content := .whole value}) else e) = after.locals := by
      calc
        _ = after.locals.map id := by
          apply List.map_congr_left
          intro e mem
          have different : e.1 ≠ y := by
            intro equal
            exact freshAfter (by simp [State.names,List.mem_map.mpr ⟨e,mem,equal⟩])
          simp [different]
        _ = after.locals := List.map_id _
    simp [moved,entry,State.setContent,State.addLocal,State.forget,unchanged,noKnown,noPayloads]

private theorem number_fits (accepted : Build.Yields (typeAtom w env p (.num n width signed)) ty) :
    fits n width signed = true := by
  simp only [typeAtom,typeAnswer] at accepted
  obtain ⟨_,found,_⟩ := Build.stage_accept accepted
  exact RuleSite.accepted_check (RuleSite.accepted_valid found) (rule := typesLiteralRange) (part := "literal fits")
    (by simp [typingRules]) rfl rfl (by simp [typesLiteralRange])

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
