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

theorem Related.addVisible {source : Context T L} {core : State T L} (related : Related names source core)
    (fresh : core.fresh x) (fact : L) :
    Related names {source with flow := source.flow.addLogic [(x,fact)]} (core.addLogic [(x,fact)]) := by
  obtain ⟨hidden,same,old⟩ := related.state
  have showFact : x ∉ hidden := fun mem => fresh (by simp [State.names,(old x mem).1])
  refine ⟨⟨hidden,?_,?_⟩,related.bindings⟩
  · simpa [hideFacts,State.addLogic,showFact] using congrArg
      (fun (s : State T L) => s.addLogic [(x,fact)]) same
  · intro y member
    obtain ⟨declared,unused⟩ := old y member
    have distinct : y ≠ x := fun eq => showFact (eq ▸ member)
    exact ⟨by simp [State.addLogic,declared],by simpa [State.names,State.addLogic,distinct] using unused⟩

/-- Extending both logic contexts by the same checked guarantees
preserves the relation even when the Core context has hidden results. -/
theorem Related.addGives {core after : State T L} (ok : GivesOk K core σ namesOut gives after σ')
    {source : Context T L} (related : Related names source core) :
    ∃ facts : List (String × L), facts.map Prod.fst = namesOut ∧
      after = core.addLogic facts ∧ Related names {source with flow := source.flow.addLogic facts} after := by
  induction ok generalizing source with
  | nil => exact ⟨[],rfl,by simp [State.addLogic],by simpa [State.addLogic] using related⟩
  | @cons start finish initial final x xs w A gs fresh rest ih =>
    let fact := (x,K.subst initial A)
    obtain ⟨facts,namesEq,stateEq,continued⟩ := ih (related.addVisible fresh fact.2)
    refine ⟨fact::facts,by simp [fact,namesEq],?_,?_⟩
    · simpa [fact,State.addLogic,List.append_assoc] using stateEq
    · simpa [fact,State.addLogic,List.append_assoc] using continued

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

private theorem lookupExtended {s : State T L} (entry : Local T L)
    (found : s.lookup x = some old) : (s.addLocal y entry).lookup x = some old := by
  simp only [State.lookup] at found
  simp [State.lookup,State.addLocal,List.lookup_append,found]

private theorem takeExtended [DecidableEq T] (s : State T L) (entry : Local T L)
    (distinct : y ≠ x) : take (s.addLocal y entry) x = (take s x).addLocal y entry := by
  simp [take,State.setContent,State.forget,State.addLocal,distinct]

/-- An operand is evaluated with the destination slot already in scope
in Core. Its selection and state edit agree with the unframed source. -/
theorem Related.framedLocal [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (p x tmp : String) (ty dest : Ty)
    (localHere : source.flow.lookup x = some ⟨ty.core,m,.whole value⟩)
    (noHolds : source.flow.holds = []) (fresh : core.fresh tmp)
    (accepted : Build.Yields (select K (sourceRules K) w source p (.localVar x)) selected) :
    let slot : Local T L := {ty := dest.core,content := .moved}
    ∃ post, selected.ty = ty.core ∧
      OperandOk K (declarations K w) (core.addLocal tmp slot)
        selected.op ty.core selected.value (post.addLocal tmp slot) ∧
      Related names {source with flow := selected.after} post ∧ post.fresh tmp ∧
      (post = core ∨ post = take core x) := by
  let slot : Local T L := {ty := dest.core,content := .moved}
  obtain ⟨_,same,_⟩ := related.state
  have coreLocal : core.lookup x = _ :=
    (congrArg (fun s : State T L => s.lookup x) same).trans localHere
  have here : (core.addLocal tmp slot).lookup x = _ :=
    lookupExtended (y := tmp) slot coreLocal
  have coreHolds : core.holds = [] := (congrArg State.holds same).trans noHolds
  rcases CoreStage.selectedLocal K w source p x ty localHere accepted with
    ⟨copyable,rfl⟩ | ⟨noncopy,rfl,rfl⟩
  · exact ⟨core,rfl,CoreStage.copyLocal K w _ x ty here copyable coreHolds,related,fresh,.inl rfl⟩
  · have distinct : tmp ≠ x := by
      intro eq
      subst tmp
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp coreLocal
      exact fresh (by simp [State.names,eq])
    have step := CoreStage.moveLocal K w _ x ty here noncopy coreHolds
    rw [takeExtended _ _ distinct] at step
    refine ⟨take core x,rfl,step,related.moveRoot x,?_,.inr rfl⟩
    unfold State.fresh State.names
    rw [keep_names_take]
    exact fresh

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

/-- A typed binding and its source-side rename refer to a local of the
same declared type, including when that local has been moved out. -/
def BindingTypes (types : Names) (names : Bindings) (flow : Flow T L) : Prop :=
  ∀ x ty, types.lookup x = some ty →
    ∃ entry, flow.lookup (TypingCandidate.name names x) = some entry ∧ entry.ty = ty.core

theorem BindingTypes.bind {flow : Flow T L} (typesOk : BindingTypes types names flow)
    (fresh : flow.fresh y) (entry : Local T L) (entryType : entry.ty = ty.core) :
    BindingTypes ((x,ty)::types) ((x,y)::names) (flow.addLocal y entry) := by
  intro z t found
  by_cases eq : z = x
  · subst z
    simp at found
    cases found
    exact ⟨entry,by simpa [TypingCandidate.name] using lookupAdded entry fresh,entryType⟩
  · have different : (z == x) = false := beq_eq_false_iff_ne.mpr eq
    have fromEarlier : types.lookup z = some t := by simpa [List.lookup_cons,different] using found
    obtain ⟨old,localHere,oldType⟩ := typesOk z t fromEarlier
    exact ⟨old,by simpa [TypingCandidate.name,List.lookup_cons,different]
      using lookupExtended (y := y) entry localHere,oldType⟩

theorem entryBindingTypes (K : Logic T L) (h : Header) :
    BindingTypes (h.params.map fun (x,_,ty) => (x,ty))
      (h.params.map fun (x,_,_) => (x,x)) (initial K h) := by
  intro x ty found
  have stays (ps : Params) : ((ps.map fun (x,_,_) => (x,x)).lookup x).getD x = x := by
    induction ps with
    | nil => rfl
    | cons pair rest ih =>
      obtain ⟨y,_,_⟩ := pair
      by_cases eq : x = y
      · subst y; simp
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih]
  simp only [TypingCandidate.name,State.lookup,initial,Header.sig,List.map_map,stays]
  generalize h.params = ps at found ⊢
  revert found
  induction ps with
  | nil => intro found; cases found
  | cons pair rest ih =>
    intro found
    obtain ⟨name,mode,declared⟩ := pair
    by_cases eq : x = name
    · subst name
      simp at found
      subst ty
      let access := match mode with
        | .val => Access.owned
        | .shr => .lent false
        | .mut => .lent true
      exact ⟨⟨declared.core,access,.whole (K.var x)⟩,by simp [access] <;> cases mode <;> rfl,rfl⟩
    · have different : (x == name) = false := beq_eq_false_iff_ne.mpr eq
      simpa [List.lookup_cons,different] using ih (by simpa [List.lookup_cons,different] using found)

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

theorem Related.bindCallStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {before after : State T L} {op : Operand T L}
    (related : Related names source after) (p f param x y : String) (argument result : Ty)
    (declared : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)],result} : Header).sig K))
    (evaluated : OperandOk K (declarations K w)
      (before.addLocal y {ty := result.core,content := .moved}) op argument.core value
      (after.addLocal y {ty := result.core,content := .moved}))
    (freshBefore : before.fresh y) (freshAfter : after.fresh y)
    (freshResult : (after.addLocal y {ty := result.core,content := .moved}).fresh
      (callResultName p y source.flow))
    (noHolds : before.holds = []) (noKnown : after.known = []) (noPayloads : after.payloads = []) :
    let r := callResultName p y source.flow
    let post := (after.addLogic [(r,K.snap result.core)]).addLocal y
      {ty := result.core,content := .whole (K.var r)}
    Related ((x,y)::names) {source with flow := callResultState K p y result.core source.flow} post ∧
    ∀ sig joins tail, Checks K (declarations K w) sig joins post tail →
      Checks K (declarations K w) sig joins before
        (.var y result.core (.assign (.loc y) (.call {callee := .fn f} [.val op] [] [] []) tail)) := by
  let r := callResultName p y source.flow
  have rf : r ∉ after.names ∧ r ≠ y := by
    simp only [State.fresh,State.names,State.addLocal,List.map_append,List.map_cons,
      List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at freshResult ⊢
    refine ⟨?_,fun eq => freshResult (.inr (.inl eq))⟩
    intro mem
    rcases mem with loc | later
    · exact freshResult (.inl loc)
    · exact freshResult (.inr (.inr later))
  have yf : (after.addLogic [(r,K.snap result.core)]).fresh y := by
    simpa [State.fresh,State.addLogic,State.names,Ne.symm rf.2,or_assoc] using freshAfter
  have call := byValueCall K laws w f param r argument result declared evaluated freshResult
  exact (related.addVisible rf.1 _).bindStep K laws w x y result (K.var r)
    freshBefore yf noHolds noKnown noPayloads call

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

theorem endOrder_accepted [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World) (s : Flow T L)
    (accepted : Build.Yields (endOrder (sourceRules K) w s p retained) names) :
    names = ((s.locals.drop retained).map Prod.fst).reverse := by
  obtain ⟨answer,chosen,picked⟩ := Build.stage_accept accepted
  obtain ⟨answers,checked,selected⟩ := RuleSite.one_selected chosen
  have order := RuleSite.accepted_answer checked (rule := elabDropOrder) (part := "locals to end")
    (value := .roots (((s.locals.drop retained).map Prod.fst).reverse))
    (by simp [sourceRules]) rfl rfl (by exact .head _)
  cases Option.some.inj (selected.symm.trans order)
  change Work.Outcome.accept (((s.locals.drop retained).map Prod.fst).reverse) = .accept names at picked
  exact (Work.Outcome.accept.inj picked).symm

theorem dropAction_accepted [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World) (s : Flow T L) (x : String)
    (accepted : Build.Yields (RuleSite.one .source p "drop action"
      ⟨.cleanupRoot x,w,{flow := s}⟩ (sourceRules K)) (.dropTarget (some target))) :
    ∃ record value, s.lookup x = some ⟨(Ty.record record).core,.owned,.whole value⟩ ∧
      w.cleanup ((Ty.record record).core : CTy T L) = true ∧ target = glue record := by
  obtain ⟨answers,checked,selected⟩ := RuleSite.one_selected accepted
  let result : SourceAnswer T L := .dropTarget (match s.lookup x with
    | some ⟨.named record [] [] [],.owned,.whole _⟩ =>
      if w.cleanup (CTy.named record [] [] [] : CTy T L) then some (glue record) else none
    | _ => none)
  have chosen := RuleSite.accepted_answer checked (rule := valuesDropSource)
    (part := "drop action") (value := result)
    (by simp [sourceRules]) rfl rfl (by exact .head _)
  rw [selected] at chosen
  unfold result at chosen
  injection chosen with action
  generalize found : s.lookup x = entry at action
  split at action
  · next _ record value =>
    split at action
    · next needsDrop =>
      exact ⟨record,value,rfl,needsDrop,Option.some.inj (SourceAnswer.dropTarget.inj action)⟩
    · cases action
  · cases action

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
    let post := core.setContent x (.whole updated)
    Writes K (declarations K w) core ((path x).push (.elem index)) (.whole replacement) post ∧
      Related names {source with flow := source.flow.setContent x (.whole updated)} post := by
  let updated := withPath K (declarations K w) (.array element (.lit len)) old [.elem index] replacement
  let post := core.setContent x (.whole updated)
  obtain ⟨hidden,same,visible⟩ := related.state
  have coreLookup : core.lookup x = some ⟨.array element (.lit len),mode,.whole old⟩ :=
    (congrArg (fun s : State T L => s.lookup x) same).trans located
  have knownEmpty : core.known = [] := (congrArg State.known same).trans noKnown
  have payloadEmpty : core.payloads = [] := (congrArg State.payloads same).trans noPayloads
  refine ⟨?_,⟨⟨hidden,?_,?_⟩,?_⟩⟩
  · unfold Writes
    simp only [State.payloadUnder,payloadEmpty,List.find?_nil]
    refine ⟨x,_,.whole updated,rfl,coreLookup,Replace.part (.elem (t := old) rfl .nil),?_⟩
    simp [updated,State.forget,State.setContent,knownEmpty,payloadEmpty]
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

private theorem lookupSet {state : State T L} (found : state.lookup x = some entry)
    (value : Content T L) :
    (state.setContent x value).lookup x = some {entry with content := value} := by
  simp only [State.lookup,State.setContent] at found ⊢
  generalize state.locals = locals at found ⊢
  revert found
  induction locals with
  | nil => intro found; cases found
  | cons pair rest ih =>
    intro found
    obtain ⟨y,current⟩ := pair
    by_cases eq : x = y
    · subst y
      simp at found
      simp [found]
    · have notEq : (x == y) = false := beq_eq_false_iff_ne.mpr eq
      simp [List.lookup_cons,notEq,Ne.symm eq] at found ⊢
      exact ih found

private theorem setContentTwice (state : State T L) (x : String) (v v' : Content T L) :
    (state.setContent x v).setContent x v' = state.setContent x v' := by
  unfold State.setContent
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split <;> rename_i name
  · simp [name]
  · simp

theorem unpackSingleton [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (s : State T L) (x f : String) (ty : Ty)
    (found : s.lookup x = some ⟨rootTy,.owned,.whole value⟩)
    (fields : w.fields rootTy = some [(f,ty.core)])
    (noHolds : s.holds = []) (noKnown : s.known = []) (noPayloads : s.payloads = []) :
    let content := Content.opened [(f,ty.core,.whole (K.part value (.field f)))] false
    ∀ h joins rest, Checks K (declarations K w) h joins (s.setContent x content) rest →
      Checks K (declarations K w) h joins s (.unpack (.loc x) rest) := by
  intro content h joins rest following
  have coreFields : (declarations K w).fieldsOf rootTy = some [(f,ty.core)] := by
    change (w.fields rootTy).orElse _ = _
    rw [fields]
    rfl
  refine Checks.unpack (.loc found) coreFields (fun h => h) ⟨?_,?_⟩ ?_ following
  · intro e mem
    simp [State.held,noHolds] at mem
  · simp [State.exclusive,found,Content.sharedOpenOn]
  · simp only [List.map_cons,List.map_nil,laws.subst_represented]
    change Writes K (declarations K w) s (path x) content (s.setContent x content)
    unfold Writes
    simp only [State.payloadUnder,noPayloads,List.find?_nil]
    exact ⟨x,_,content,rfl,found,.here,by simp [State.forget,State.setContent,noKnown,noPayloads]⟩

theorem moveSingletonField [DecidableEq T] (K : Logic T L) (w : World)
    (s : State T L) (x f : String) (ty : Ty)
    (found : s.lookup x = some ⟨rootTy,.owned,.opened [(f,ty.core,.whole value)] false⟩)
    (noncopy : w.copies (ty.core : CTy T L) = false)
    (noHolds : s.holds = []) (noKnown : s.known = []) (noPayloads : s.payloads = []) :
    OperandOk K (declarations K w) s (.move (.field (.loc x) f)) ty.core value
      (s.setContent x (.opened [(f,ty.core,.moved)] false)) := by
  have size : (ty.core : CTy T L).unsized = false := by cases ty <;> rfl
  have runtime : (ty.core : CTy T L).isLogical = false := by cases ty <;> rfl
  let rp : RPlace T := (path x).push (.field f)
  refine .move (PlaceOk.openField (.loc found) (by simp)) (by simp [declarations,noncopy])
    size runtime ⟨?_,?_⟩ ?_
  · intro e mem
    simp [State.held,noHolds] at mem
  · change s.exclusive rp
    simp [rp,path,RPlace.push,State.exclusive,found,Content.sharedOpenOn]
  · change Writes K (declarations K w) s rp .moved _
    unfold Writes
    simp only [State.payloadUnder,noPayloads,List.find?_nil]
    refine ⟨x,_,_,rfl,found,Replace.opened (U := ty.core) (c := .whole value) (by simp) Replace.here,?_⟩
    simp [State.setContent,State.forget,noKnown,noPayloads]

theorem Related.writeElements [DecidableEq T] (K : Logic T L) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (x : String) (i j a b : T) (element : CTy T L) (len : Nat)
    (located : source.flow.lookup x = some ⟨.array element (.lit len),mode,.whole old⟩)
    (noKnown : source.flow.known = []) (noPayloads : source.flow.payloads = []) :
    let arr := CTy.array element (.lit len)
    let mid := withPath K (declarations K w) arr old [.elem i] a
    let endValue := withPath K (declarations K w) arr mid [.elem j] b
    ∃ post, WritesAll K (declarations K w) core
      [((path x).push (.elem i),a),((path x).push (.elem j),b)] post ∧
      Related names {source with flow := source.flow.setContent x (.whole endValue)} post := by
  let mid := withPath K (declarations K w) (.array element (.lit len)) old [.elem i] a
  have midway := lookupSet located (.whole mid)
  obtain ⟨write,step⟩ := related.writeElement K w x i a element len located noKnown noPayloads
  obtain ⟨write',step'⟩ := step.writeElement K w x j b element len midway noKnown noPayloads
  exact ⟨_,.cons write (.cons write' .nil),by simpa only [setContentTwice] using step'⟩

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

theorem typeValueCall_accepted (accepted : Build.Yields (typeValueCall w site f arg) ty) :
    ∃ h, w.functions.lookup f = some h ∧ h.needs = [] ∧ h.finalEquals = [] ∧
      [(Mode.val,arg)] = h.params.map (fun (_,mode,t) => (mode,some t)) ∧ ty = h.result := by
  unfold typeValueCall at accepted
  split at accepted
  · cases accepted
  · next noGives =>
    obtain ⟨h,found,needs,args,result⟩ := typeCall_accepted accepted
    have finals : h.finalEquals = [] := by simpa [found,List.isEmpty_iff] using noGives
    exact ⟨h,found,needs,finals,args,result⟩

theorem typedValueCallShape {env : Names}
    (accepted : Build.Yields (typeValueCall w site f (env.lookup x)) ty) :
    ∃ h argName argType, w.functions.lookup f = some h ∧
      h.params = [(argName,.val,argType)] ∧ env.lookup x = some argType ∧
      h.needs = [] ∧ h.finalEquals = [] ∧ ty = h.result := by
  obtain ⟨h,decl,needs,gives,args,result⟩ := typeValueCall_accepted accepted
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
    have ⟨head,rest⟩ := List.cons.inj args
    have modeEq := congrArg Prod.fst head
    have lookup := congrArg Prod.snd head
    have empty := List.map_eq_nil_iff.mp rest.symm
    cases modeEq
    cases empty
    exact ⟨h,argName,argType,decl,params,lookup,needs,gives,result⟩

/-- The standalone call and its continuation use the same incoming
typing environment. The statement check requires a unit result. -/
theorem typedCallStep (accepted :
    Build.Yields (typeNode implicit w result site (.call f x next) env) ()) :
    ∃ h argName argType, w.functions.lookup f = some h ∧
      h.params = [(argName,.val,argType)] ∧ env.lookup x = some argType ∧
      h.needs = [] ∧ h.finalEquals = [] ∧ h.result = .unit ∧ Build.Yields (next env) () := by
  simp only [typeNode] at accepted
  obtain ⟨ty,call,rest⟩ := Build.stage_accept accepted
  obtain ⟨choose,ignored,rest⟩ := Build.stage_accept rest
  cases choose
  change ((RuleSite.run .typing site _ _ _).run allRules _).result = _ at ignored
  obtain ⟨_,siteAccepted,_⟩ := RuleSite.accepted_site ignored
  have unit : (ty == Ty.unit) = true :=
    RuleSite.accepted_check siteAccepted (rule := opsStatementValue) (part := "statement result")
      (by simp [typingRules]) rfl rfl (by simp [opsStatementValue])
  obtain ⟨h,argName,argType,decl,params,lookup,noNeeds,noGives,resultType⟩ := typedValueCallShape call
  have resultUnit : h.result = .unit := resultType ▸ of_decide_eq_true unit
  exact ⟨h,argName,argType,decl,params,lookup,noNeeds,noGives,resultUnit,rest⟩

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

/-- The assignment and end of a temporary unit result are shared by
ordinary calls, calls with indexed arguments, and cleanup calls. -/
theorem Related.unitCallStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {before after : State T L} (related : Related names source after)
    (f tmp : String) (args : List (Arg T L)) (posts : List String) (apart : List T)
    (evaluated : RValOk K (declarations K w) (before.addLocal tmp {ty := .tuple [],content := .moved})
      (.call {callee := .fn f} args [] posts apart) (.tuple []) value
      (after.addLocal tmp {ty := .tuple [],content := .moved}))
    (freshBefore : before.fresh tmp) (freshAfter : after.fresh tmp)
    (noHoldsBefore : before.holds = []) (noHoldsAfter : after.holds = [])
    (noKnown : after.known = []) (noPayloads : after.payloads = []) :
    ∀ sig joins tail, Checks K (declarations K w) sig joins after tail →
      Checks K (declarations K w) sig joins before (unitCall f tmp args posts apart tail) := by
  have assigned := related.bindStep K laws w tmp tmp .unit value freshBefore freshAfter
    noHoldsBefore noKnown noPayloads evaluated
  intro sig joins tail checked
  apply assigned.2
  refine .endE (lookupAdded {ty := .tuple [],content := .whole value} freshAfter)
    rfl (.plain rfl) ?_ ?_
  · intro e mem
    simp [State.held,State.addLocal,noHoldsAfter] at mem
  · rw [removeAdded freshAfter]
    exact checked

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
  exact ⟨postRelated,postRelated.unitCallStep K laws w f tmp [.val op] [] [] call
    freshBefore postFresh noHoldsBefore noHoldsAfter noKnown noPayloads⟩

/-- Explicit binders in a straight-line lowered body. Implicit call
versions and initializer result facts are carried by the source plan. -/
def straightDeclarations : Stmt T L → List String
  | .var x _ rest => x :: straightDeclarations rest
  | .assign _ (.call _ _ _ posts _) rest => posts ++ straightDeclarations rest
  | .assign _ _ rest | .endE _ rest | .unpack _ rest => straightDeclarations rest
  | _ => []

def straightFacts (p : String) : Plan T L → List String
  | .bindCall x _ c _ next => callResultName p x c.after :: straightFacts (p ++ ".next") next
  | .elements c _ _ _ _ next => indexedNames p c ++ straightFacts (p ++ ".next") next
  | .bind _ _ _ next | .call _ _ next => straightFacts (p ++ ".next") next
  | .unpack _ next => straightFacts p next
  | _ => []

/-- An ignored result is existentially named. Reserve the remaining
candidate's binders and source facts when constructing that witness. -/
theorem Related.ignoredCallFreshStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {before after : State T L} {op : Operand T L}
    (related : Related names source after) (f param tmp : String) (argument : Ty)
    (declared : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)]} : Header).sig K))
    (evaluated : OperandOk K (declarations K w)
      (before.addLocal tmp {ty := .tuple [],content := .moved}) op argument.core value
      (after.addLocal tmp {ty := .tuple [],content := .moved}))
    (freshBefore : before.fresh tmp) (freshAfter : after.fresh tmp)
    (noHoldsBefore : before.holds = []) (noHoldsAfter : after.holds = [])
    (noKnown : after.known = []) (noPayloads : after.payloads = [])
    (p : String) (next : Plan T L) (tail : Stmt T L) :
    ∃ ghost, ghost ∉ straightDeclarations tail ++ straightFacts p next ∧
      let post := after.addLogic [(ghost,K.snap (.tuple []))]
      Related names source post ∧
      ∀ sig joins, Checks K (declarations K w) sig joins post tail →
        Checks K (declarations K w) sig joins before (unitCall f tmp [.val op] [] [] tail) := by
  let reserved := straightDeclarations tail ++ straightFacts p next
  let ghost := freshSlot (tmp :: after.names ++ reserved) "$ignored"
  have nameFresh := freshSlot_fresh (tmp :: after.names ++ reserved) "$ignored"
  have disjoint : ghost ≠ tmp ∧ ghost ∉ after.names ∧ ghost ∉ reserved := by
    simpa only [ghost,List.mem_cons,List.mem_append,not_or,and_assoc] using nameFresh
  obtain ⟨continued,step⟩ := related.ignoredCallStep K laws w f param tmp ghost argument declared
    evaluated freshBefore freshAfter disjoint.2.1 (Ne.symm disjoint.1)
    noHoldsBefore noHoldsAfter noKnown noPayloads
  exact ⟨ghost,disjoint.2.2,continued,fun _ _ rest => step _ _ _ rest⟩

theorem Related.acceptedIgnoredCall [DecidableEq T] [DecidableEq L]
    (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (p f x param tmp : String) (argument : Ty)
    (decl : (declarations K w).sig (.fn f) [] =
      some (({params := [(param,.val,argument)]} : Header).sig K))
    (localHere : source.flow.lookup x = some ⟨argument.core,m,.whole value⟩)
    (selects : Build.Yields (select K (sourceRules K) w source p (.localVar x)) v)
    (fresh : core.fresh tmp) (noHolds : source.flow.holds = [])
    (noKnown : core.known = []) (noPayloads : core.payloads = [])
    (next : Plan T L) (tail : Stmt T L) :
    ∃ post, Related names {source with flow := v.after} post ∧
      ∀ h joins, Checks K (declarations K w) h joins post tail →
        Checks K (declarations K w) h joins core
          (unitCall f tmp [.val v.op] [] [] tail) := by
  obtain ⟨_,same,_⟩ := related.state
  have holds : core.holds = [] := (congrArg State.holds same).trans noHolds
  have step := related.framedLocal K w p x tmp argument .unit localHere noHolds fresh selects
  obtain ⟨post,_,evaluated,continued,stillFresh,edit⟩ := step
  have invariants : post.holds = [] ∧ post.known = [] ∧ post.payloads = [] := by
    rcases edit with rfl | rfl
    · exact ⟨holds,noKnown,noPayloads⟩
    · simp [take,State.forget,State.setContent,holds,noKnown,noPayloads]
  obtain ⟨r,_,withResult,checked⟩ := continued.ignoredCallFreshStep K laws w f param tmp argument
    decl evaluated fresh stillFresh holds invariants.1 invariants.2.1 invariants.2.2 (p ++ ".next") next tail
  exact ⟨post.addLogic [(r,K.snap (.tuple []))],withResult,checked⟩

/-- A cleanup call takes ownership of the root. Its runtime result is
ignored and its proof name avoids all later cleanup and return binders. -/
theorem Related.dropStep [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (site x tmp record : String) (tail : Stmt T L)
    (declared : (declarations K w).sig (.fn (glue record)) [] =
      some (({params := [("$owned",.val,.record record)]} : Header).sig K))
    (found : source.flow.lookup x = some ⟨(Ty.record record).core,.owned,.whole value⟩)
    (noncopy : w.copies ((Ty.record record).core : CTy T L) = false)
    (fresh : core.fresh tmp) (noHolds : core.holds = [])
    (noKnown : core.known = []) (noPayloads : core.payloads = []) :
    ∃ ghost, ghost ∉ straightDeclarations tail ∧
      let post := (take core x).addLogic [(ghost,K.snap (.tuple []))]
      Related names {source with flow := take source.flow x} post ∧
      ∀ sig joins, Checks K (declarations K w) sig joins post tail →
        Checks K (declarations K w) sig joins core
          (unitCall (glue record) tmp [.val (.move (.loc x))] [] [] tail) := by
  obtain ⟨_,same,_⟩ := related.state
  have here : core.lookup x = _ := (congrArg (fun s : State T L => s.lookup x) same).trans found
  have different : tmp ≠ x := by
    intro eq
    subst tmp
    obtain ⟨l,r,locals,_⟩ := List.lookup_eq_some_iff.mp here
    exact fresh (by simp [State.names,locals])
  let slot : Local T L := {ty := .tuple [],content := .moved}
  have picked := CoreStage.moveLocal K w (core.addLocal tmp slot) x (.record record)
    (lookupExtended slot here) noncopy noHolds
  rw [takeExtended _ _ different] at picked
  have afterFresh : (take core x).fresh tmp := by
    unfold State.fresh State.names
    rw [keep_names_take]
    exact fresh
  obtain ⟨ghost,disjoint,continued,step⟩ :=
    (related.moveRoot x).ignoredCallFreshStep K laws w (glue record) "$owned" tmp (.record record)
      declared picked fresh afterFresh noHolds noHolds
      (by simp [take,State.forget,State.setContent,noKnown])
      (by simp [take,State.forget,State.setContent,noPayloads]) site .done tail
  exact ⟨ghost,by simpa [straightFacts] using disjoint,continued,step⟩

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

private theorem indexedArg [DecidableEq T] (K : Logic T L) (w : World)
    (s : State T L) (x i : String) (element : Ty) (len : Nat)
    (array : s.lookup x = some ⟨.array element.core (.lit len),.lent true,.whole contents⟩)
    (index : s.lookup i = some ⟨Ty.word.core,mode,.whole value⟩)
    (noHolds : s.holds = []) (bound : K.hasType s.logic proof
      (K.inBounds (K.indexModel 64 value) (K.lenOf (.lit len)))) :
    let q := Place.elem (.loc x) (.copy (.loc i)) proof
    let rp := (path x).push (.elem (K.indexModel 64 value))
    let t := K.elem (.array element.core (.lit len)) contents (K.indexModel 64 value) proof
    PlaceOk K (declarations K w) s q rp element.core (.whole t) ∧
      s.canWrite K rp ∧ LentOk K (declarations K w) s q rp element.core
        {place := rp, ty := element.core, final := id} := by
  refine ⟨.elem (.loc array) rfl (CoreStage.copyLocal K w s i Ty.word index rfl noHolds) bound,
    ⟨?_,?_⟩,.part (fun _ _ _ covers => nomatch covers)⟩
  · intro e mem
    simp [State.held,noHolds] at mem
  · simp [State.exclusive,path,RPlace.push,array,Content.sharedOpenOn]

/-- Both arguments read the same original array. Each one declares its
version in order, and the returned writes update their separate paths. -/
theorem indexedArguments [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (s : State T L) (x i j a b left right : String) (element : Ty) (len : Nat)
    (array : s.lookup x = some ⟨.array element.core (.lit len),.lent true,.whole contents⟩)
    (first : s.lookup i = some ⟨Ty.word.core,im,.whole iv⟩)
    (second : s.lookup j = some ⟨Ty.word.core,jm,.whole jv⟩)
    (noHolds : s.holds = []) (freshLeft : s.fresh left)
    (freshRight : (s.addLogic [(left,K.snap element.core)]).fresh right)
    (boundLeft : K.hasType s.logic p (K.inBounds (K.indexModel 64 iv) (K.lenOf (.lit len))))
    (boundRight : K.hasType (s.addLogic [(left,K.snap element.core)]).logic q
      (K.inBounds (K.indexModel 64 jv) (K.lenOf (.lit len)))) :
    let lp := (path x).push (.elem (K.indexModel 64 iv))
    let rp := (path x).push (.elem (K.indexModel 64 jv))
    let atIndex := fun value proof => K.elem (.array element.core (.lit len)) contents
      (K.indexModel 64 value) proof
    let firstInst := (({} : Inst T L).bind a (atIndex iv p)).bind (finalName a) (K.var left)
    let σ := (firstInst.bind b (atIndex jv q)).bind (finalName b) (K.var right)
    ArgsOk K (declarations K w) s
      [.mut (.elem (.loc x) (.copy (.loc i)) p),.mut (.elem (.loc x) (.copy (.loc j)) q)]
      [(a,.mut,element.core),(b,.mut,element.core)] {}
      (s.addLogic [(left,K.snap element.core),(right,K.snap element.core)]) σ
      [(lp,K.var left),(rp,K.var right)] [(lp,.mut),(rp,.mut)] [(lp,.mut),(rp,.mut)] := by
  obtain ⟨place,write,lent⟩ := indexedArg K w s x i element len array first noHolds boundLeft
  let mid := s.addLogic [(left,K.snap element.core)]
  obtain ⟨place',write',lent'⟩ := indexedArg K w mid x j element len array second noHolds boundRight
  have post : mid.addLogic [(right,K.snap element.core)] =
      s.addLogic [(left,K.snap element.core),(right,K.snap element.core)] := by
    simp [mid,State.addLogic,List.append_assoc]
  rw [← post]
  refine .mut place write ?_ lent freshLeft (.mut place' write' ?_ lent' freshRight .nil)
  all_goals simp only [laws.subst_represented]; exact laws.conv_refl _ element

theorem indexedPasses [DecidableEq T] (K : Logic T L) (w : World)
    (s : State T L) (f x : String) (h : Header)
    (declared : (declarations K w).sig (.fn f) [] = some (h.sig K))
    (noNeeds : h.needs = [])
    (arguments : ArgsOk K (declarations K w) s args (h.sig K).params {} after σ ws
      [((path x).push (.elem i),.mut),((path x).push (.elem j),.mut)] held)
    (distinct : i ≠ j) (separate : K.hasType s.logic proof (K.ne i j)) :
    Passes K (declarations K w) s {callee := .fn f} args [] [proof] (h.sig K) σ after ws held := by
  apply Passes.intro
  · exact declared
  · exact ⟨True.intro,rfl,rfl,rfl,IndicesOk.nil,by simp,by simp,by simp,by simp⟩
  · exact ⟨by simp,by simp⟩
  · intro _ mem; simp [Header.sig,noNeeds] at mem
  · intro impossible; cases impossible
  · exact arguments
  · simp [Header.sig,noNeeds]
    exact .nil
  · refine .cons (.proved (fun h => nomatch h.1) (.paths rfl (.elems distinct)) separate .nil) (.cons .nil .nil)

theorem distinctIndices [DecidableEq T] (K : Logic T L) {state : Flow T L}
    (indexed : (LowerInput.mk (.pair i j) state).indices K = some (left,right))
    (accepted : Build.Yields (indexPair K state site i j) (a,b)) : a ≠ b := by
  unfold indexPair at accepted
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

private theorem typedReturnAtEntry (accepted : TypingStage.Valid p (.ret atom)) :
    Build.Yields (typeAtom p.world (p.header.params.map fun (x,_,t) => (x,t)) "body" atom)
      p.header.result := by
  unfold TypingStage.Valid at accepted
  obtain ⟨_,_,typed⟩ := Build.stage_accept accepted.2
  obtain ⟨_,_,ret⟩ := Build.stage_accept typed
  exact typedReturnStep ret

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
    (literal : PrimitiveLiteral atom primitive constant)
    (typing : Build.Yields (typeAtom w env p atom) ty) :
    ConstOk constant (primitive.core : CTy T L) := by
  cases literal with
  | unit => exact .unit
  | bool => exact .bool
  | int => exact CoreStage.literalRange _ _ _ (number_fits typing)

theorem PrimitiveLiteral.selected [DecidableEq T] [DecidableEq L] (K : Logic T L)
    (literal : PrimitiveLiteral atom primitive constant)
    (accepted : Build.Yields (select K (sourceRules K) w s p atom) picked) :
    picked = ⟨primitive.core,.const constant,K.const constant,s.flow,none⟩ := by
  have chosen : Build.Yields (select K (sourceRules K) w s p atom)
      ⟨primitive.core,.const constant,K.const constant,s.flow,none⟩ := by
    cases literal <;> rfl
  exact Work.Outcome.accept.inj (accepted.symm.trans chosen)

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
  have ok := literal.correct (T := T) (L := L) (typedReturnAtEntry typing)
  unfold SourceStage.Valid SourceStage.ValidWith at source
  cases source with
  | ret picked cleanup shape =>
    have unchanged : atom.rename (TypingCandidate.name []) = atom := by
      cases literal <;> rfl
    change Build.Yields
      (select K (sourceRules K) w {flow := initial K h} "body" (atom.rename (TypingCandidate.name []))) _
      at picked
    rw [unchanged] at picked
    have chosen := literal.selected K picked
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
