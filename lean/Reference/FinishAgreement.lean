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

private theorem keep_names_set (flow : Flow T L) (x : String) (content : Content T L) :
    (flow.setContent x content).locals.map Prod.fst = flow.locals.map Prod.fst := by
  simp only [State.setContent,List.map_map]
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp_apply]
  split <;> rfl

private theorem keep_names_take [DecidableEq T] (flow : Flow T L) (x : String) :
    (take flow x).locals.map Prod.fst = flow.locals.map Prod.fst :=
  keep_names_set flow x .moved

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

theorem Related.removeLocal {source : Context T L} {core : State T L}
    (related : Related names source core) (x : String) :
    Related (names.filter fun pair => pair.2 != x)
      {source with flow := source.flow.removeLocal x} (core.removeLocal x) := by
  obtain ⟨hidden,same,visible⟩ := related.state
  have remains : ∀ n ∈ (source.flow.removeLocal x).names, n ∈ source.flow.names := by
    intro n mem
    simp only [State.names,State.removeLocal,List.mem_append,or_assoc] at mem ⊢
    rcases mem with localName | holdName | fact
    · obtain ⟨e,filtered,name⟩ := List.mem_map.mp localName
      exact .inl (List.mem_map.mpr ⟨e,(List.mem_filter.mp filtered).1,name⟩)
    · exact .inr (.inl holdName)
    · exact .inr (.inr fact)
  refine ⟨⟨hidden,?_,?_⟩,?_⟩
  · change (hideFacts hidden core).removeLocal x = source.flow.removeLocal x
    rw [same]
  · intro y mem
    obtain ⟨fact,disjoint⟩ := visible y mem
    exact ⟨fact,fun keep => disjoint (remains y keep)⟩
  · intro pair mem
    obtain ⟨bound,keep⟩ := List.mem_filter.mp mem
    obtain ⟨e,localName,sameName⟩ := List.mem_map.mp (related.bindings pair bound)
    apply List.mem_map.mpr
    exact ⟨e,List.mem_filter.mpr ⟨localName,by simpa [sameName] using keep⟩,sameName⟩

theorem Related.endStep [DecidableEq T] (K : Logic T L) (w : World) {source : Context T L}
    {core : State T L} (related : Related names source core) (x : String)
    (found : core.lookup x = some entry) (owns : entry.access = .owned)
    (discard : Discardable (declarations K w) entry.ty entry.content)
    (noHolds : core.holds = []) :
    Related (names.filter fun pair => pair.2 != x)
      {source with flow := source.flow.removeLocal x} (core.removeLocal x) ∧
    ∀ sig joins tail, Checks K (declarations K w) sig joins (core.removeLocal x) tail →
      Checks K (declarations K w) sig joins core (.endE x tail) := by
  refine ⟨related.removeLocal x,fun _ _ _ rest => .endE found owns discard ?_ rest⟩
  intro e mem
  simp [State.held,noHolds] at mem

/-- The typed tree's proposed expression type is the answer at the
registered type site. -/
theorem typeAnswer_accepted (accepted : Build.Yields (typeAnswer site input part checks) ty) :
    ∃ answers, RuleSite.Valid typingRules (part::checks) input answers ∧
      answers.lookup part = some ty := by
  unfold typeAnswer at accepted
  obtain ⟨answers,site,selected⟩ := Build.stage_accept accepted
  refine ⟨answers,RuleSite.accepted_valid site,?_⟩
  cases found : answers.lookup part with
  | none => rw [found] at selected; cases selected
  | some t =>
    rw [found] at selected
    change Work.Outcome.accept t = Work.Outcome.accept ty at selected
    cases selected
    rfl

theorem expectedType_accepted (accepted :
    Build.Yields (typeCheck p ⟨.expect actual expected,w,env,true⟩ ["type agreement"]) ()) :
    actual = expected := by
  change ((RuleSite.run .typing p _ _ _).run allRules _).result = _ at accepted
  obtain ⟨_,site,_⟩ := RuleSite.accepted_site accepted
  have agrees : decide (actual = expected) = true :=
    RuleSite.accepted_check site (rule := typesPrimitive) (part := "type agreement")
      (by simp [typingRules]) rfl rfl (by simp [typesPrimitive])
  exact of_decide_eq_true agrees

private theorem bareListed [DecidableEq T] {K : Logic T L} {D : Decls T L}
    {state : State T L} {places : List (Listed T)}
    (whole : ∀ p ∈ places, p.fields = [] ∧ p.value = none ∧
      ∃ ty mode value, state.lookup p.place = some ⟨ty,mode,.whole value⟩)
    (σ : Inst T L) :
    ∃ post, ListedWhole K D state places σ post := by
  induction places generalizing σ with
  | nil => exact ⟨σ,.nil⟩
  | cons p rest ih =>
    obtain ⟨fields,defined,ty,mode,value,found⟩ := whole p List.mem_cons_self
    have atPlace : PlaceOk K D state p.at (path p.place) ty (.whole value) := by
      simpa [Listed.at,fields,path] using (PlaceOk.loc (K := K) (D := D) found)
    have defines : Defines K state.logic p.value value := by simp [defined,Defines]
    obtain ⟨post,suffix⟩ := ih (fun q mem => whole q (List.mem_cons_of_mem _ mem)) (σ.bind p.var value)
    exact ⟨post,.cons atPlace defines suffix⟩

/-- The source exit has discharged its owned locals and left each mutable
parameter whole. The same facts justify returning from the related Core
state. The represented function has no gives block. -/
theorem Related.returnStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (h : Header) {source : Context T L} {core before : State T L} {op : Operand T L}
    (related : Related names source core) (noGives : h.finalEquals = [])
    (evaluated : OperandOk K (declarations K w) before op h.result.core value core)
    (whole : ∀ p ∈ mutParams (h.sig K),
      ∃ ty mode value, source.flow.lookup p.place = some ⟨ty,mode,.whole value⟩)
    (discarded : ∀ e ∈ source.flow.locals, e.2.access = .owned →
      Discardable (declarations K w) e.2.ty e.2.content)
    (closed : ∀ e ∈ source.flow.locals, e.2.content.hasAnyOpen = false)
    (dropSelf : DropSelf (declarations K w) (h.sig K) source.flow) (noHolds : source.flow.holds = []) :
    Checks K (declarations K w) (h.sig K) joins before (.ret op []) := by
  obtain ⟨hidden,same,_⟩ := related.state
  have locals := congrArg State.locals same
  change core.locals = source.flow.locals at locals
  have holds : core.holds = [] := (congrArg State.holds same).trans noHolds
  have lookup : ∀ x, core.lookup x = source.flow.lookup x := by
    intro x
    unfold State.lookup
    rw [locals]
  have params : ∀ p ∈ mutParams (h.sig K), p.fields = [] ∧ p.value = none ∧
      ∃ ty mode value, core.lookup p.place = some ⟨ty,mode,.whole value⟩ := by
    intro p member
    obtain ⟨ty,mode,value,found⟩ := whole p member
    have shape : p.fields = [] ∧ p.value = none := by
      obtain ⟨q,_,yes⟩ := List.mem_filterMap.mp member
      split at yes <;> cases yes
      exact ⟨rfl,rfl⟩
    exact ⟨shape.1,shape.2,ty,mode,value,(lookup p.place).trans found⟩
  obtain ⟨σ,allWhole⟩ := bareListed (K := K) (D := declarations K w) params {}
  refine Checks.ret rfl (Nat.zero_le _) (Nat.zero_le _) ?_
    evaluated (laws.conv_refl _ h.result) allWhole ?_ ?_ ?_ holds ?_ ?_
  · intro _ member
    cases member
  · rw [locals]
    exact discarded
  · rw [locals]
    exact closed
  · simpa [DropSelf,lookup] using dropSelf
  · simp [Header.sig,noGives]
    exact JumpArgsOk.nil
  · intro _ member
    cases member

/-- An element write uses the same array and index in both states.
Straight-line code has no variant or payload facts to invalidate. -/
theorem Related.writeElement [DecidableEq T] (K : Logic T L) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (x : String) (index replacement : T) (element : CTy T L) (len : Nat)
    (located : source.flow.lookup x = some ⟨.array element (.lit len),mode,.whole old⟩)
    (noKnown : source.flow.known = []) (noPayloads : source.flow.payloads = []) :
    let updated := withPath K (declarations K w) (.array element (.lit len)) old [.elem index] replacement
    ∃ post, Writes K (declarations K w) core ((path x).push (.elem index)) (.whole replacement) post ∧
      Related names {source with flow := source.flow.setContent x (.whole updated)} post := by
  let updated := withPath K (declarations K w) (.array element (.lit len)) old [.elem index] replacement
  let post := core.setContent x (.whole updated)
  obtain ⟨hidden,same,visible⟩ := related.state
  have coreLookup : core.lookup x = some ⟨.array element (.lit len),mode,.whole old⟩ :=
    (congrArg (fun s : State T L => s.lookup x) same).trans located
  have knownEmpty : core.known = [] := (congrArg State.known same).trans noKnown
  have payloadEmpty : core.payloads = [] := (congrArg State.payloads same).trans noPayloads
  refine ⟨post,?_,⟨⟨hidden,?_,?_⟩,?_⟩⟩
  · unfold Writes
    simp only [State.payloadUnder,payloadEmpty,List.find?_nil]
    refine ⟨x,_,.whole updated,rfl,coreLookup,Replace.part (.elem (t := old) rfl .nil),?_⟩
    simp [post,State.forget,State.setContent,knownEmpty,payloadEmpty]
  · change (hideFacts hidden core).setContent x (.whole updated) = source.flow.setContent x (.whole updated)
    rw [same]
  · intro name member
    obtain ⟨existed,notVisible⟩ := visible name member
    have noNameChange : (source.flow.setContent x (.whole updated)).names = source.flow.names := by
      unfold State.names
      rw [keep_names_set]
      rfl
    refine ⟨existed,?_⟩
    change name ∉ (source.flow.setContent x (.whole updated)).names
    rw [noNameChange]
    exact notVisible
  · intro pair member
    simpa only [keep_names_set] using related.bindings pair member

theorem typedReturnStep (accepted :
    Build.Yields (typeNode implicit w result site (.ret atom) env) ()) :
    Build.Yields (typeAtom w env site atom) result := by
  simp only [typeNode] at accepted
  obtain ⟨_,evaluated,agrees⟩ := Build.stage_accept accepted
  simpa only [Option.some.inj (expectedType_accepted agrees)] using evaluated

theorem typedBindStep (accepted :
    Build.Yields (typeNode implicit w result site (.bind x atom next) env) ()) :
    ∃ ty, Build.Yields (typeAtom w env site atom) ty ∧ Build.Yields (next ((x,ty)::env)) () := by
  simp only [typeNode] at accepted
  exact Build.stage_accept accepted

theorem header_accepted (accepted : TypingStage.Valid (⟨w,h,body⟩ : Input) typed) :
    h.finalEquals = [] := by
  obtain ⟨_,header,_⟩ := Build.stage_accept accepted.1
  by_cases empty : h.finalEquals = []
  · exact empty
  · simp [functionHeader,List.isEmpty_iff,empty,Build.Yields,Build.blocked,Work.result,Work.replay] at header

/-- A successful typing call exposes the signature, the checked argument
types and modes, and the rule's chosen type for its result. -/
theorem typeCall_accepted (accepted : Build.Yields (typeCall w site f args) ty) :
    ∃ h, w.functions.lookup f = some h ∧ h.needs = [] ∧
      args = h.params.map (fun (_,mode,t) => (mode,some t)) ∧ ty = h.result := by
  cases found : w.functions.lookup f with
  | none =>
    simp [typeCall,found,Build.Yields,Build.blocked,Work.result,Work.replay] at accepted
  | some h =>
    simp only [typeCall,found] at accepted
    obtain ⟨actual,checked,needs⟩ := Build.stage_accept accepted
    have noNeeds : h.needs = [] := by
      by_cases empty : h.needs = []
      · exact empty
      · simp [List.isEmpty_iff,empty,Build.Yields,Build.blocked,Work.result,Work.replay] at needs
    simp only [noNeeds,List.isEmpty_nil,↓reduceIte] at needs
    change Work.Outcome.accept actual = Work.Outcome.accept ty at needs
    cases needs
    obtain ⟨answers,resolved,chosen⟩ := typeAnswer_accepted checked
    have registered : valuesModesCallSite ∈ typingRules := by simp [typingRules]
    have applies : valuesModesCallSite.applies ⟨.call f args,w,[],true⟩ = true := rfl
    have correctArgs := RuleSite.accepted_check resolved registered rfl applies
      (part := "argument modes and types") (passed :=
        decide (h.params.map (fun (_,mode,t) => (mode,some t)) = args))
      (by simp [valuesModesCallSite,found])
    have correctRet : answers.lookup "call result type" = some h.result :=
      RuleSite.accepted_answer resolved registered rfl applies (by simp [valuesModesCallSite,found])
    exact ⟨h,rfl,noNeeds,(of_decide_eq_true correctArgs).symm,
      Option.some.inj (chosen.symm.trans correctRet)⟩

/-- The standalone call and its continuation use the same incoming
typing environment. The statement check requires a unit result. -/
theorem typedCallStep (accepted :
    Build.Yields (typeNode implicit w result site (.call f x next) env) ()) :
    ∃ h argName argType, w.functions.lookup f = some h ∧
      h.params = [(argName,.val,argType)] ∧ env.lookup x = some argType ∧
      h.needs = [] ∧ h.result = .unit ∧ Build.Yields (next env) () := by
  simp only [typeNode] at accepted
  obtain ⟨ty,call,rest⟩ := Build.stage_accept accepted
  obtain ⟨choose,ignored,rest⟩ := Build.stage_accept rest
  cases choose
  change ((RuleSite.run .typing site _ _ _).run allRules _).result = _ at ignored
  obtain ⟨_,siteAccepted,_⟩ := RuleSite.accepted_site ignored
  have unit : (ty == Ty.unit) = true :=
    RuleSite.accepted_check siteAccepted (rule := opsStatementValue) (part := "statement result")
      (by simp [typingRules]) rfl rfl (by simp [opsStatementValue])
  obtain ⟨h,decl,noNeeds,args,resultType⟩ := typeCall_accepted call
  have resultUnit : h.result = .unit := resultType ▸ of_decide_eq_true unit
  cases params : h.params with
  | nil =>
    rw [params] at args
    change [(Mode.val,env.lookup x)] = [] at args
    cases args
  | cons param tail =>
    obtain ⟨argName,mode,argType⟩ := param
    rw [params] at args
    change [(Mode.val,env.lookup x)] = (mode,some argType) ::
      tail.map (fun (_,m,t) => (m,some t)) at args
    have ⟨head,restArgs⟩ := List.cons.inj args
    have modeEq := congrArg Prod.fst head
    have lookup := congrArg Prod.snd head
    have empty := List.map_eq_nil_iff.mp restArgs.symm
    cases modeEq
    cases empty
    exact ⟨h,argName,argType,decl,params,lookup,noNeeds,resultUnit,rest⟩

private theorem removeAdded {s : State T L} {x : String} (fresh : s.fresh x) (entry : Local T L) :
    (s.addLocal x entry).removeLocal x = s := by
  have keep : s.locals.filter (fun e => e.1 ≠ x) = s.locals := by
    apply List.filter_eq_self.mpr
    intro e mem
    apply decide_eq_true
    intro equal
    exact fresh (by simp [State.names,List.mem_map.mpr ⟨e,mem,equal⟩])
  simp only [State.addLocal,State.removeLocal,List.filter_append,keep]
  simp

/-- A discarded unit call contributes only a hidden result fact at the
next boundary. The temporary slot used by its lowering ends before the
continuation runs. -/
theorem Related.ignoredCallStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {before after : State T L} {op : Operand T L}
    (related : Related names source after) (f param tmp ghost : String) (argument : Ty)
    (declared : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)]} : Header).sig K))
    (evaluated : OperandOk K (declarations K w)
      (before.addLocal tmp {ty := .tuple [],content := .moved}) op argument.core value
      (after.addLocal tmp {ty := .tuple [],content := .moved}))
    (freshBefore : before.fresh tmp) (freshAfter : after.fresh tmp)
    (freshGhost : after.fresh ghost) (distinct : tmp ≠ ghost)
    (noHoldsBefore : before.holds = []) (noHoldsAfter : after.holds = [])
    (noKnown : after.known = []) (noPayloads : after.payloads = []) :
    let post := after.addLogic [(ghost,K.snap (.tuple []))]
    Related names source post ∧
    ∀ sig joins tail, Checks K (declarations K w) sig joins post tail →
      Checks K (declarations K w) sig joins before (unitCall f tmp [.val op] [] [] tail) := by
  let post := after.addLogic [(ghost,K.snap (.tuple []))]
  have dist := Ne.symm distinct
  have prepared : (after.addLocal tmp {ty := (.tuple [] : CTy T L),content := .moved}).fresh ghost := by
    simpa [State.fresh,State.addLocal,State.names,dist,or_assoc] using freshGhost
  have postFresh : post.fresh tmp := by
    simpa [post,State.fresh,State.addLogic,State.names,distinct,or_assoc] using freshAfter
  have postRelated := related.addHidden freshGhost (K.snap (.tuple []))
  have call := byValueCall K laws w f param ghost argument .unit declared evaluated prepared
  have transition := postRelated.bindStep K laws w tmp tmp .unit (K.var ghost) freshBefore postFresh
    noHoldsBefore noKnown noPayloads call
  refine ⟨postRelated,?_⟩
  intro sig joins tail checked
  apply transition.2
  refine .endE (lookupAdded {ty := .tuple [],content := .whole (K.var ghost)} postFresh)
    rfl (.plain rfl) ?_ ?_
  · intro e mem
    simp [State.held,State.addLocal,State.addLogic,noHoldsAfter] at mem
  · rw [removeAdded postFresh]
    exact checked

/-- A bound proof certified by the lower candidate checks in the related
Core context, including after it gains an earlier argument's fresh name. -/
theorem Related.indexedPlace [DecidableEq T] (K : Logic T L) (laws : LogicLaws K)
    (w : World) {source : Context T L} {core : State T L} (related : Related names source core)
    (array : PlaceOk K (declarations K w) core base rp (.array element (.lit len)) (.whole value))
    (index : OperandOk K (declarations K w) core op (.int 64 false true) word core)
    (bound : LoweringStage.HoleValid K source.flow site (.bound (K.indexModel 64 word) len) proof) :
    PlaceOk K (declarations K w) core (.elem base op proof) (rp.push (.elem (K.indexModel 64 word)))
      element (.whole (K.elem (.array element (.lit len)) value (K.indexModel 64 word) proof)) := by
  obtain ⟨_,_,typed⟩ := bound
  exact .elem array rfl index (related.hasType K laws typed)

theorem distinctIndices [DecidableEq T] (K : Logic T L) {state : Flow T L}
    (indexed : (LowerInput.mk (.pair i j) state).indices K = some (left,right))
    (accepted : Build.Yields (indexPair K state site i j) (a,b)) : a ≠ b := by
  unfold indexPair RuleSite.one at accepted
  change ((RuleSite.run .lower _ _ _ _).run allRules _).result = _ at accepted
  obtain ⟨answers,checked,chosen⟩ := RuleSite.accepted_site accepted
  have registered : valuesExclusiveElements K ∈ lowerRules K := by simp [lowerRules]
  have applies : (valuesExclusiveElements K).applies ⟨.pair i j,state⟩ = true := by
    simp [valuesExclusiveElements,indexed]
  have distinct : decide (left ≠ right) = true :=
    RuleSite.accepted_check checked registered rfl applies (part := "indices can separate")
      (by simp [valuesExclusiveElements,indexed])
  have selected : answers.lookup "separation obligation" = some (.indices left right) :=
    RuleSite.accepted_answer checked registered rfl applies (by simp [valuesExclusiveElements,indexed])
  have eq : (left,right) = (a,b) := by
    simpa [selected,Pure.pure,Build.done,Work.result,Work.replay] using chosen
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact of_decide_eq_true distinct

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
  exact number_fits (typedReturnStep ret)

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
