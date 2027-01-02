import Reference.FinishStraightValidity

namespace Reference.Shared
variable {L : Type} [Connectives L]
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
  /-- Only asm code names pointers, and this fragment has none. -/
  unpointed : core.ptrs = []

theorem relatedEntry (K : Logic T L) (h : Header) :
    Related (h.params.map fun (x,_,_) => (x,x)) (initialContext K h) (initial K h) := by
  refine ⟨⟨[],?_,by simp⟩,?_,rfl⟩
  · have all : (initial K h).logic.filter (fun _ => true) = (initial K h).logic :=
      List.filter_eq_self.mpr (by simp)
    simp [hideFacts,all,initialContext]
  intro pair mem
  obtain ⟨⟨name,mode,ty⟩,param,rfl⟩ := List.mem_map.mp mem
  simp only [initialContext,initial,Header.sig,List.map_map,List.mem_map,Function.comp_apply]
  exact ⟨(name,mode,ty),param,rfl⟩

theorem coreAtEntry [DecidableEq T] (K : Logic T L) (w : World) (h : Header) (body : Stmt T L)
    (ordinary : h.dropDef = false)
    (plain : asmFault (declarations K w) {} body = none) :
    CoreStage.Valid K w h body ↔ Checks K (declarations K w) (h.sig K) [] (initial K h) body := by
  unfold CoreStage.Valid FnChecks
  have params : (h.sig K).called.params = (h.sig K).params := by simp [FnSig.called,Header.sig,ordinary]
  have unnamed : pointersOf (h.sig K) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun q m => by rw [(plainEntries K h q m).1]; rfl)
  have start : bodyStart K (h.sig K) = initial K h := by
    unfold bodyStart
    rw [params,unnamed]
    rfl
  rw [start]
  refine ⟨fun valid => valid.2.2.2.2,fun checked =>
    ⟨⟨sizedHeader K w h,(fun erased => nomatch erased)⟩,plain,(fun e m => ?_),
      (fun q m => (plainEntries K h q m).2),checked⟩⟩
  rw [unnamed] at m
  cases m

omit [Connectives L] in
theorem Related.addLocal {source : Context T L} {core : State T L} (related : Related names source core) (fresh : core.fresh y)
    (x : String) (entry : Local T L) :
    Related ((x,y)::names) {source with flow := source.flow.addLocal y entry} (core.addLocal y entry) := by
  obtain ⟨hidden,same,visible⟩ := related.state
  refine ⟨⟨hidden,?_,?_⟩,?_,related.unpointed⟩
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

omit [Connectives L] in
private theorem keep_names_set (flow : Flow T L) (x : String) (content : Content T L) :
    (flow.setContent x content).locals.map Prod.fst = flow.locals.map Prod.fst := by
  simp only [State.setContent,List.map_map]
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp_apply]
  split <;> rfl

omit [Connectives L] in
private theorem keep_names_take [DecidableEq T] (flow : Flow T L) (x : String) :
    (take flow x).locals.map Prod.fst = flow.locals.map Prod.fst :=
  keep_names_set flow x .moved

omit [Connectives L] in
theorem Related.moveRoot [DecidableEq T] {source : Context T L} {core : State T L} (related : Related names source core) (x : String) :
    Related names {source with flow := take source.flow x} (take core x) := by
  obtain ⟨hidden,same,visible⟩ := related.state
  refine ⟨⟨hidden,?_,?_⟩,?_,by exact related.unpointed⟩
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

omit [Connectives L] in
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

omit [Connectives L] in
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
  refine ⟨⟨x::hidden,kept.trans same,?_⟩,related.bindings,related.unpointed⟩
  intro y member
  rcases List.mem_cons.mp member with rfl | previous
  · exact ⟨by simp [State.addLogic],noSource⟩
  · obtain ⟨declared,unused⟩ := old y previous
    exact ⟨by simp [State.addLogic,declared],unused⟩

omit [Connectives L] in
theorem Related.addVisible {source : Context T L} {core : State T L} (related : Related names source core)
    (fresh : core.fresh x) (fact : L) :
    Related names {source with flow := source.flow.addLogic [(x,fact)]} (core.addLogic [(x,fact)]) := by
  obtain ⟨hidden,same,old⟩ := related.state
  have showFact : x ∉ hidden := fun mem => fresh (by simp [State.names,(old x mem).1])
  refine ⟨⟨hidden,?_,?_⟩,related.bindings,related.unpointed⟩
  · simpa [hideFacts,State.addLogic,showFact] using congrArg
      (fun (s : State T L) => s.addLogic [(x,fact)]) same
  · intro y member
    obtain ⟨declared,unused⟩ := old y member
    have distinct : y ≠ x := fun eq => showFact (eq ▸ member)
    exact ⟨by simp [State.addLogic,declared],by simpa [State.names,State.addLogic,distinct] using unused⟩

omit [Connectives L] in
/-- Extending both logic contexts by the same checked guarantees
preserves the relation even when the Core context has hidden results.
The fragment has no conversion whose guarantee opens into a second fact
(`reprchange.parts`). -/
theorem Related.addGives {core after : State T L}
    (plain : ∀ m facts σ A, K.partsResult m facts σ A = none) (ok : GivesOk K core σ namesOut gives after σ')
    {source : Context T L} (related : Related names source core) :
    ∃ facts : List (String × L), facts.map Prod.fst = namesOut ∧
      after = core.addLogic facts ∧ Related names {source with flow := source.flow.addLogic facts} after := by
  induction ok generalizing source with
  | nil => exact ⟨[],rfl,by simp [State.addLogic],by simpa [State.addLogic] using related⟩
  | @cons start finish initial final x xs w A gs fresh rest ih =>
    rw [State.givesScope, plain] at rest ih
    let fact := (x,K.subst initial A)
    obtain ⟨facts,namesEq,stateEq,continued⟩ := ih (related.addVisible fresh fact.2)
    refine ⟨fact::facts,by simp [fact,namesEq],?_,?_⟩
    · simpa [fact,State.addLogic,List.append_assoc] using stateEq
    · simpa [fact,State.addLogic,List.append_assoc] using continued

omit [Connectives L] in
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
theorem Related.selectLocal [JoinOps T L] [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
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
    ⟨copyable,rfl⟩ | ⟨noncopy,writable,rfl⟩
  · exact ⟨core,CoreStage.copyLocal K w core x ty coreLocal copyable coreHolds,related⟩
  · exact ⟨take core x,CoreStage.moveLocal K w core x ty coreLocal noncopy coreHolds writable,related.moveRoot x⟩

omit [Connectives L] in
private theorem lookupExtended {s : State T L} (entry : Local T L)
    (found : s.lookup x = some old) : (s.addLocal y entry).lookup x = some old := by
  simp only [State.lookup] at found
  simp [State.lookup,State.addLocal,List.lookup_append,found]

omit [Connectives L] in
private theorem takeExtended [DecidableEq T] (s : State T L) (entry : Local T L)
    (distinct : y ≠ x) : take (s.addLocal y entry) x = (take s x).addLocal y entry := by
  simp [take,State.setContent,State.forget,State.addLocal,distinct]

/-- An operand is evaluated with the destination slot already in scope
in Core. Its selection and state edit agree with the unframed source. -/
theorem Related.framedLocal [JoinOps T L] [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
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
    ⟨copyable,rfl⟩ | ⟨noncopy,writable,rfl⟩
  · exact ⟨core,rfl,CoreStage.copyLocal K w _ x ty here copyable coreHolds,related,fresh,.inl rfl⟩
  · have distinct : tmp ≠ x := by
      intro eq
      subst tmp
      obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp coreLocal
      exact fresh (by simp [State.names,eq])
    have step := CoreStage.moveLocal K w _ x ty here noncopy coreHolds writable
    rw [takeExtended _ _ distinct] at step
    refine ⟨take core x,rfl,step,related.moveRoot x,?_,.inr rfl⟩
    unfold State.fresh State.names
    rw [keep_names_take]
    exact fresh

omit [Connectives L] in
private theorem operandUse [DecidableEq T] {K : Logic T L} {D : Decls T L}
    {op : Operand T L} (ok : OperandOk K D state op ty value post) :
    ∃ uses, OperandUses K D state op uses ∧ ApartAll K state.logic (uses.map Proverb.CoreSpec.Use.plain) [] := by
  cases ok with
  | copy located _ _ _ _ => exact ⟨_,.copy located,.cons .nil .nil⟩
  | move located _ _ _ _ _ _ => exact ⟨_,.move located,.cons .nil .nil⟩
  | const => exact ⟨[],.const,.nil⟩
  | param => exact ⟨[],.param,.nil⟩
  | offsetOf => exact ⟨[],.offsetOf,.nil⟩
  | fnAddr => exact ⟨[],.fnAddr,.nil⟩
  | staticAddr => exact ⟨[],.staticAddr,.nil⟩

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
    · exact monomorphicCall _ trivial trivial
    · exact ⟨by simp,by simp,by simp⟩
    · intro _ member; cases member
    · intro h; cases h
    · simp [Arg.instructionOnly]
    · refine .val evaluated usage ?_ .nil
      rw [laws.subst_represented]
      exact laws.conv_refl _ argument
    · exact .nil
    · intro e m x q named
      rw [(plainEntries _ _ _ (List.of_mem_zip m).1).1] at named
      cases named
    · intro e m x named
      rw [(plainEntries _ _ _ (List.of_mem_zip m).1).2] at named
      cases named
    · simpa [header,Header.sig] using apart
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

omit [Connectives L] in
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

omit [Connectives L] in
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

/-- The source and Core states at a boundary between non-indexed
statements. Reserved names are the binders and facts of the remaining
candidate. A reserved name outside the live scope is still available. -/
structure StraightState (types : Names) (names : Bindings) (source : Context T L)
    (core : State T L) (live reserved : List String) : Prop where
  related : Related names source core
  typesAgree : BindingTypes types names source.flow
  noHolds : core.holds = []
  noKnown : core.known = []
  noPayloads : core.payloads = []
  available : ∀ x ∈ reserved, x ∉ live → core.fresh x

theorem StraightState.atEntry (K : Logic T L) (h : Header) (reserved : List String) :
    StraightState (h.params.map fun (x,_,t) => (x,t)) (h.params.map fun (x,_,_) => (x,x))
      (initialContext K h) (initial K h) (headerNames h) reserved := by
  refine ⟨relatedEntry K h,entryBindingTypes K h,rfl,rfl,rfl,?_⟩
  intro x _ outside
  simpa [State.fresh,State.names,initial,Header.sig,headerNames,List.map_map,Function.comp_def] using outside

omit [Connectives L] in
theorem StraightState.restrict {source : Context T L}
    (state : StraightState types names source core live reserved)
    (subset : later ⊆ reserved) : StraightState types names source core live later :=
  {state with available := fun x mem => state.available x (subset mem)}

omit [Connectives L] in
theorem StraightState.addLocal {source : Context T L} {core : State T L}
    (state : StraightState types names source core live reserved)
    (fresh : core.fresh y) (entry : Local T L) (entryType : entry.ty = ty.core) :
    StraightState ((x,ty)::types) ((x,y)::names) {source with flow := source.flow.addLocal y entry}
      (core.addLocal y entry) (y::live) reserved := by
  have sourceFresh : source.flow.fresh y := fun mem => fresh (state.related.visibleNames mem)
  have rel := state.related.addLocal fresh x entry
  refine ⟨⟨rel.state,rel.bindings,rel.unpointed⟩,state.typesAgree.bind sourceFresh entry entryType,
    state.noHolds,state.noKnown,state.noPayloads,?_⟩
  intro z mem outside
  have different : z ≠ y := fun eq => outside (eq ▸ List.mem_cons_self ..)
  have available := state.available z mem (fun inside => outside (.tail _ inside))
  simpa [State.fresh,State.names,State.addLocal,different,or_assoc] using available

omit [Connectives L] in
theorem StraightState.addHidden {source : Context T L} {core : State T L}
    (state : StraightState types names source core live reserved)
    (fresh : core.fresh x) (outside : x ∉ reserved) (fact : L) :
    StraightState types names source (core.addLogic [(x,fact)]) live reserved := by
  refine ⟨state.related.addHidden fresh fact,state.typesAgree,state.noHolds,state.noKnown,state.noPayloads,?_⟩
  intro z mem unused
  have distinct : z ≠ x := fun eq => outside (eq ▸ mem)
  simpa [State.fresh,State.names,State.addLogic,distinct,or_assoc] using state.available z mem unused

omit [Connectives L] in
private theorem lookupChanged (s : State T L) (y x : String) (entry : Local T L)
    (found : s.lookup x = some entry) (value : Content T L) :
    ∃ later, (s.setContent y value).lookup x = some later ∧ later.ty = entry.ty := by
  simp only [State.lookup,State.setContent] at found ⊢
  generalize s.locals = locals at found ⊢
  revert found
  induction locals with
  | nil => intro found; cases found
  | cons pair rest ih =>
    intro found
    obtain ⟨z,e⟩ := pair
    by_cases same : x = z
    · subst z
      simp at found
      cases found
      by_cases changed : x = y
      · exact ⟨{entry with content := value},by simp [changed],rfl⟩
      · exact ⟨entry,by simp [changed],rfl⟩
    · have different : (x == z) = false := beq_eq_false_iff_ne.mpr same
      obtain ⟨later,here,ty⟩ := ih (by simpa [List.lookup_cons,different] using found)
      refine ⟨later,?_,ty⟩
      by_cases changed : z = y
      · subst z
        simp [List.lookup_cons,different,here]
      · simp [List.lookup_cons,different,changed,here]

omit [Connectives L] in
theorem StraightState.moveRoot [DecidableEq T] {source : Context T L} {core : State T L}
    (state : StraightState types names source core live reserved) (y : String) :
    StraightState types names {source with flow := take source.flow y} (take core y) live reserved := by
  refine ⟨state.related.moveRoot y,?_,state.noHolds,?_,?_,?_⟩
  · intro x t inTypes
    obtain ⟨entry,here,ty⟩ := state.typesAgree x t inTypes
    obtain ⟨later,located,sameType⟩ := lookupChanged source.flow y _ entry here .moved
    exact ⟨later,located,sameType.trans ty⟩
  · simp [take,State.forget,State.setContent,state.noKnown]
  · simp [take,State.forget,State.setContent,state.noPayloads]
  · intro x mem outside
    unfold State.fresh State.names
    rw [keep_names_take]
    exact state.available x mem outside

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
  refine .var freshBefore sized (fragmentValue K w _)
    (.assign (S2 := after.addLocal y {ty := ty.core,content := .whole value})
      (.loc lookupBefore) ⟨?_,?_⟩ runtime evaluated (laws.conv_refl _ ty) ?_ rest)
  · intro e mem
    simp [State.held,State.addLocal,noHolds] at mem
  · change (before.addLocal y entry).exclusive (path y)
    simp [State.exclusive,path,lookupBefore,entry,Content.sharedOpenOn]
  · change Writes K (declarations K w) moved (path y) (.whole value)
      (after.addLocal y {ty := ty.core,content := .whole value})
    have noPayload : moved.payloadUnder (path y) = none := by
      simp [State.payloadUnder,moved,State.addLocal,noPayloads]
    refine unmergedWrite (by intros; rfl) noPayload ?_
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

omit [Connectives L] in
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
  refine ⟨⟨hidden,?_,?_⟩,?_,by simp [State.removeLocal,related.unpointed]⟩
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

private theorem dropAnswer_accepted [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    (s : Flow T L) (x : String)
    (accepted : Build.Yields (RuleSite.one .source p "drop action"
      ⟨.cleanupRoot x,w,{flow := s}⟩ (sourceRules K)) answer) :
    dropAction w s x = answer := by
  obtain ⟨answers,checked,selected⟩ := RuleSite.one_selected accepted
  have chosen := RuleSite.accepted_answer checked (rule := valuesDropSource)
    (part := "drop action") (value := dropAction w s x)
    (by simp [sourceRules]) rfl rfl (by exact .head _)
  exact Option.some.inj (chosen.symm.trans selected)

theorem dropAction_accepted [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World) (s : Flow T L) (x : String)
    (accepted : Build.Yields (RuleSite.one .source p "drop action"
      ⟨.cleanupRoot x,w,{flow := s}⟩ (sourceRules K)) (.dropTarget (some target))) :
    ∃ record value, s.lookup x = some ⟨(Ty.record record).core,.owned,.whole value⟩ ∧
      w.cleanup ((Ty.record record).core : CTy T L) = true ∧ target = glue record := by
  have action := dropAnswer_accepted K w s x accepted
  unfold dropAction at action
  generalize found : s.lookup x = entry at action
  split at action
  · next _ record value =>
    split at action
    · next needsDrop =>
      exact ⟨record,value,rfl,needsDrop,Option.some.inj (SourceAnswer.dropTarget.inj action.symm)⟩
    · cases action
  · split at action <;> cases action
  · cases action

private theorem dropFields_accepted [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    (s : Flow T L) (x : String)
    (accepted : Build.Yields (RuleSite.one .source p "drop action"
      ⟨.cleanupRoot x,w,{flow := s}⟩ (sourceRules K)) (.dropFields fields)) :
    ∃ ty fs obligation, s.lookup x = some ⟨ty,.owned,.opened fs obligation⟩ ∧ w.cleanup ty = true := by
  have action := dropAnswer_accepted K w s x accepted
  unfold dropAction at action
  generalize found : s.lookup x = entry at action
  split at action
  · split at action <;> cases action
  · next _ ty fs obligation =>
    split at action
    · exact ⟨ty,fs,obligation,rfl,‹_›⟩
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

omit [Connectives L] in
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
    (h : Header) {joins : Joins T L} {source : Context T L} {core before : State T L} {op : Operand T L}
    (related : Related names source core) (noGives : h.finalEquals = [] ∧ h.gives = [])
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
    exact fun e mem owned _ => discarded e mem owned
  · rw [locals]
    exact closed
  · simpa [DropSelf,lookup] using dropSelf
  · simp [Header.sig,noGives.1,noGives.2]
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
  refine ⟨?_,⟨⟨hidden,?_,?_⟩,?_,by exact related.unpointed⟩⟩
  · refine unmergedWrite (by intros; rfl) (by simp [State.payloadUnder,payloadEmpty]) ?_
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

omit [Connectives L] in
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

omit [Connectives L] in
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
  refine Checks.unpack (.loc found) coreFields (fun h => h) (fragmentValue K w _) ⟨?_,?_⟩ ?_ following
  · intro e mem
    simp [State.held,noHolds] at mem
  · simp [State.exclusive,found,Content.sharedOpenOn]
  · simp only [List.map_cons,List.map_nil,laws.subst_represented]
    change Writes K (declarations K w) s (path x) content (s.setContent x content)
    refine unmergedWrite (by intros; rfl) (by simp [State.payloadUnder,noPayloads]) ?_
    exact ⟨x,_,content,rfl,found,.here,by simp [State.forget,State.setContent,noKnown,noPayloads]⟩

theorem moveSingletonField [DecidableEq T] (K : Logic T L) (w : World)
    (s : State T L) (x f : String) (ty : Ty)
    (ordinary : otherSide f = none)
    (found : s.lookup x = some ⟨rootTy,.owned,.opened [(f,ty.core,.whole value)] false⟩)
    (noncopy : w.copies (ty.core : CTy T L) = false)
    (noHolds : s.holds = []) (noKnown : s.known = []) (noPayloads : s.payloads = []) :
    OperandOk K (declarations K w) s (.move (.field (.loc x) f)) ty.core value
      (s.setContent x (.opened [(f,ty.core,.moved)] false)) := by
  have size : (ty.core : CTy T L).unsized = false := by cases ty <;> rfl
  have runtime : (ty.core : CTy T L).isLogical = false := by cases ty <;> rfl
  let rp : RPlace T := (path x).push (.field f)
  refine .move (PlaceOk.openField (.loc found) (by simp)) (by simp [declarations,noncopy])
    size (fragmentValue K w _) runtime ⟨?_,?_⟩ ?_
  · intro e mem
    simp [State.held,noHolds] at mem
  · change s.exclusive rp
    simp [rp,path,RPlace.push,State.exclusive,found,Content.sharedOpenOn]
  · change Writes K (declarations K w) s rp .moved _
    refine unmergedWrite (by intros; simp [rp,path,RPlace.push,twins,ordinary])
      (by simp [State.payloadUnder,noPayloads]) ?_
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

theorem typedReturnStep (value : ∀ proof, atom ≠ Atom.absurd proof) (accepted :
    Build.Yields (typeNode implicit w result site (.ret atom) env) ()) :
    Build.Yields (typeAtom w env site atom) result := by
  cases atom <;> try exact (value _ rfl).elim
  all_goals
    simp only [typeNode] at accepted
    obtain ⟨_,evaluated,agrees⟩ := Build.stage_accept accepted
    simpa only [Option.some.inj (expectedType_accepted agrees)] using evaluated

theorem typedBindStep (accepted :
    Build.Yields (typeNode implicit w result site (.bind x atom next) env) ()) :
    ∃ ty, Build.Yields (typeAtom w env site atom) ty ∧ Build.Yields (next ((x,ty)::env)) () := by
  simp only [typeNode] at accepted
  exact Build.stage_accept accepted

theorem header_accepted (accepted : TypingStage.Valid (⟨w,h,body⟩ : Input) typed) :
    h.validFinals = true := by
  obtain ⟨_,header,_⟩ := Build.stage_accept accepted.1
  cases valid : h.validFinals with
  | true => rfl
  | false => simp [functionHeader,valid,Build.Yields,Build.blocked,Work.result,Work.replay] at header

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
  split at accepted
  · cases accepted
  · next noGives =>
    obtain ⟨h,found,needs,args,result⟩ := typeCall_accepted accepted
    have finals : h.finalEquals = [] ∧ h.gives = [] := by
      simpa [found,List.isEmpty_iff] using noGives
    exact ⟨h,found,needs,finals.1,args,result⟩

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

omit [Connectives L] in
private theorem removeAdded {s : State T L} {x : String} (fresh : s.fresh x) (entry : Local T L)
    (unpointed : s.ptrs = []) :
    (s.addLocal x entry).removeLocal x = s := by
  have keep : s.locals.filter (fun e => e.1 ≠ x) = s.locals := by
    apply List.filter_eq_self.mpr
    intro e mem
    apply decide_eq_true
    intro equal
    exact fresh (by simp [State.names,List.mem_map.mpr ⟨e,mem,equal⟩])
  simp only [State.addLocal,State.removeLocal,List.filter_append,keep]
  cases s
  simp_all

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
  · rw [removeAdded freshAfter _ related.unpointed]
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
    ∃ ghost, after.fresh ghost ∧ ghost ∉ straightDeclarations tail ++ straightFacts p next ∧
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
  exact ⟨ghost,disjoint.2.1,disjoint.2.2,continued,fun _ _ rest => step _ _ _ rest⟩

theorem Related.acceptedIgnoredCall [JoinOps T L] [DecidableEq T] [DecidableEq L]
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
  obtain ⟨r,_,_,withResult,checked⟩ := continued.ignoredCallFreshStep K laws w f param tmp argument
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
    (lookupExtended slot here) noncopy noHolds (by decide)
  rw [takeExtended _ _ different] at picked
  have afterFresh : (take core x).fresh tmp := by
    unfold State.fresh State.names
    rw [keep_names_take]
    exact fresh
  obtain ⟨ghost,_,disjoint,continued,step⟩ :=
    (related.moveRoot x).ignoredCallFreshStep K laws w (glue record) "$owned" tmp (.record record)
      declared picked fresh afterFresh noHolds noHolds
      (by simp [take,State.forget,State.setContent,noKnown])
      (by simp [take,State.forget,State.setContent,noPayloads]) site .done tail
  exact ⟨ghost,by simpa [straightFacts] using disjoint,continued,step⟩

namespace LoweringStage

/-- The drop sites of a straight-line function exit, with the current
root and its generated callee. Ending block locals is a different
operation and does not occur in a straight-line function exit. -/
inductive ExitRun [DecidableEq T] (K : Logic T L) (w : World) :
    Flow T L → List (Cleanup T L) → Flow T L → Prop
  | nil : ExitRun K w flow [] flow
  | drop (x record : String) (found : flow.lookup x = some ⟨(Ty.record record).core,.owned,.whole value⟩)
      (noncopy : w.copies ((Ty.record record).core : CTy T L) = false)
      (declared : (declarations K w).sig (.fn (glue record)) [] =
        some (({params := [("$owned",.val,.record record)]} : Header).sig K))
      (rest : ExitRun K w (take flow x) cs out) :
      ExitRun K w flow (.drop (path x) {target := glue record,before := flow,after := take flow x}::cs) out

def DropGlueOk (K : Logic T L) (w : World) : Prop :=
  ∀ name, w.cleanup ((Ty.record name).core : CTy T L) = true →
    w.copies ((Ty.record name).core : CTy T L) = false ∧
      (declarations K w).sig (.fn (glue name)) [] =
        some (({params := [("$owned",.val,.record name)]} : Header).sig K)

def ClosedExitRoots (w : World) (flow : Flow T L) : Prop :=
  ∀ x ty access fields obligation,
    (x,Local.mk ty access (.opened fields obligation)) ∈ flow.locals → w.cleanup ty = false

omit [Connectives L] in
private theorem closedExitTake [DecidableEq T] {flow : Flow T L}
    (closed : ClosedExitRoots w flow) (x : String) :
    ClosedExitRoots w (take flow x) := by
  intro y ty access fields obligation mem
  simp only [take, State.forget, State.setContent] at mem
  obtain ⟨entry, present, eq⟩ := List.mem_map.mp mem
  split at eq
  · cases eq
  · exact closed y ty access fields obligation (eq ▸ present)

theorem clean_exit [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World) (p : String)
    (glueOk : DropGlueOk K w) (xs : List String) (closed : ClosedExitRoots w flow)
    (accepted : Build.Yields (clean (sourceRules K) w flow p xs) edge) :
    ExitRun K w flow edge.cleanup edge.after := by
  induction xs generalizing flow edge with
  | nil =>
    change Work.Outcome.accept ⟨flow,[],flow⟩ = Work.Outcome.accept edge at accepted
    cases accepted
    exact .nil
  | cons x xs ih =>
    simp only [clean] at accepted
    obtain ⟨_,_,accepted⟩ := Build.stage_accept accepted
    obtain ⟨answer,choice,rest⟩ := Build.stage_accept accepted
    cases answer <;> try cases rest
    case dropTarget target =>
      cases target with
      | none => exact ih closed rest
      | some target =>
        obtain ⟨record,value,found,drops,rfl⟩ := dropAction_accepted K w flow x choice
        obtain ⟨continued,tailAccepted,shape⟩ := Build.stage_accept rest
        change Work.Outcome.accept _ = Work.Outcome.accept edge at shape
        cases shape
        exact .drop x record found (glueOk record drops).1 (glueOk record drops).2
          (ih (closedExitTake closed x) tailAccepted)
    case dropFields =>
      obtain ⟨ty,fs,obligation,found,drops⟩ := dropFields_accepted K w flow x choice
      obtain ⟨_,_,locals,_⟩ := List.lookup_eq_some_iff.mp found
      have present : (x,Local.mk ty .owned (.opened fs obligation)) ∈ flow.locals := by
        rw [locals]
        simp
      rw [closed x ty .owned fs obligation present] at drops
      cases drops

theorem exits_run [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    (glueOk : DropGlueOk K w) (closed : ClosedExitRoots w flow)
    (accepted : Build.Yields (exits (sourceRules K) w p flow) cs) :
    ∃ out, ExitRun K w flow cs out := by
  obtain ⟨_,_,restored⟩ := Build.stage_accept accepted
  obtain ⟨xs,_,rest⟩ := Build.stage_accept restored
  obtain ⟨edge,ran,chosen⟩ := Build.stage_accept rest
  change Work.Outcome.accept edge.cleanup = Work.Outcome.accept cs at chosen
  cases chosen
  exact ⟨edge.after,clean_exit K w p glueOk xs closed ran⟩

omit [Connectives L] in
theorem dropPlace_selected [DecidableEq T] (K : Logic T L) (p x : String) (flow : Flow T L)
    (found : flow.lookup x = some ⟨ty,.owned,.whole value⟩)
    (accepted : Build.Yields (dropPlace K p x flow) chosen) : chosen = x := by
  unfold dropPlace at accepted
  change ((RuleSite.run .lower _ _ _ _).run allRules _).result = _ at accepted
  obtain ⟨answers,checked,picked⟩ := RuleSite.accepted_site accepted
  have selected := RuleSite.accepted_answer checked (rule := valuesDrop)
    (part := "drop place") (value := .place x)
    (by simp [lowerRules]) rfl rfl (by simp [valuesDrop,found])
  simp only [selected] at picked
  change Work.Outcome.accept x = Work.Outcome.accept chosen at picked
  exact (Work.Outcome.accept.inj picked).symm

/-- The same cleanup induction serves a constant return, a saved return
or a return of a call result. Its continuation receives the source state
after all exit actions and the corresponding Core state. -/
theorem cleanup_agrees [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {h : FnSig T L} {joins : Joins T L}
    (lowered : CleanupValid K p live cs tail body)
    {source : Context T L} {core : State T L} (plan : ExitRun K w source.flow cs out)
    (related : Related names source core)
    (noHolds : core.holds = []) (noKnown : core.known = []) (noPayloads : core.payloads = [])
    (fresh : ∀ x ∈ straightDeclarations body, x ∉ live → core.fresh x)
    (continues : ∀ endState, Related names {source with flow := out} endState →
      Checks K (declarations K w) h joins endState tail) :
    Checks K (declarations K w) h joins core body := by
  induction lowered generalizing source core out with
  | done =>
    cases plan
    exact continues core related
  | unpack | clear | endLocal =>
    cases plan
  | dropField =>
    cases plan
  | @drop x chosen _ tmp _ _ rest c picked unused closed ih =>
    cases plan with
    | drop _ record found noncopy declared remaining =>
      cases dropPlace_selected K p x _ found picked
      have tmpFresh : core.fresh tmp := fresh tmp (by simp [unitCall,straightDeclarations]) unused
      obtain ⟨ghost,safe,continued,put⟩ :=
        related.dropStep K laws w p x tmp record rest declared found noncopy
          tmpFresh noHolds noKnown noPayloads
      apply put
      refine ih remaining continued noHolds ?_ ?_ ?_ continues
      · simp [take,State.addLogic,State.forget,State.setContent,noKnown]
      · simp [take,State.addLogic,State.forget,State.setContent,noPayloads]
      · intro z mem outside
        have oldFresh := fresh z (by simp [unitCall,straightDeclarations,mem]) outside
        have different : z ≠ ghost := fun eq => safe (eq ▸ mem)
        unfold State.fresh State.names at oldFresh ⊢
        rw [show ((take core x).addLogic [(ghost,K.snap (.tuple []))]).locals.map Prod.fst =
          core.locals.map Prod.fst from keep_names_take core x]
        simpa [take,State.addLogic,State.forget,State.setContent,different,or_assoc] using oldFresh

end LoweringStage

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
    let σ := pairInstantiation K (.array element.core (.lit len)) contents iv jv a b left right p q
    ArgsOk K (declarations K w) s
      [.mut (.elem (.loc x) (.copy (.loc i)) p),.mut (.elem (.loc x) (.copy (.loc j)) q)]
      [(a,.mut,element.core),(b,.mut,element.core)] {}
      (s.addLogic [(left,K.snap element.core),(right,K.snap element.core)]) σ
      [(lp,K.var left),(rp,K.var right)] [.plain (lp,.mut),.plain (rp,.mut)] [(lp,.mut),(rp,.mut)] := by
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
    (noNeeds : h.needs = []) (plain : ∀ a ∈ args, a.instructionOnly = false)
    (arguments : ArgsOk K (declarations K w) s args (h.sig K).params {} after σ ws
      [.plain ((path x).push (.elem i),.mut),.plain ((path x).push (.elem j),.mut)] held)
    (distinct : i ≠ j) (separate : K.hasType s.logic proof (K.ne i j)) :
    Passes K (declarations K w) s {callee := .fn f} args [] [proof] (h.sig K) σ after ws held := by
  apply Passes.intro
  · exact declared
  · exact monomorphicCall _ trivial trivial
  · exact ⟨by simp,by simp,by simp⟩
  · intro _ mem; simp [Header.sig,noNeeds] at mem
  · intro impossible
    cases hlt : h.comparison <;> cases hxor : h.xorPrimitive <;> simp [Header.sig, hlt, hxor] at impossible
  · exact fun _ => plain
  · exact arguments
  · simp [Header.sig,noNeeds]
    exact .nil
  · intro e m x q named
    rw [(plainEntries _ _ _ (List.of_mem_zip m).1).1] at named
    cases named
  · intro e m x named
    rw [(plainEntries _ _ _ (List.of_mem_zip m).1).2] at named
    cases named
  · refine .cons (.proved (fun h => nomatch h.1) (.paths rfl (.elems distinct)) separate .nil) (.cons .nil .nil)

omit [Connectives L] in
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

theorem PrimitiveLiteral.selected [JoinOps T L] [DecidableEq T] [DecidableEq L] (K : Logic T L)
    (literal : PrimitiveLiteral atom primitive constant)
    (accepted : Build.Yields (select K (sourceRules K) w s p atom) picked) :
    picked = ⟨primitive.core,.const constant,K.const constant,s.flow,none⟩ := by
  have chosen : Build.Yields (select K (sourceRules K) w s p atom)
      ⟨primitive.core,.const constant,K.const constant,s.flow,none⟩ := by
    cases literal <;> rfl
  exact Work.Outcome.accept.inj (accepted.symm.trans chosen)

theorem PrimitiveLiteral.typed (literal : PrimitiveLiteral atom primitive constant)
    (accepted : Build.Yields (typeAtom w env p atom) ty) : ty = primitive := by
  cases literal <;> simp only [typeAtom] at accepted
  all_goals
    obtain ⟨_,registered,found⟩ := typeAnswer_accepted accepted
    exact Option.some.inj (found.symm.trans
      (RuleSite.accepted_answer registered (rule := typesPrimitive) (part := "expression type")
        (by simp [typingRules]) rfl rfl (by simp [typesPrimitive,atomType])))

inductive LiteralBindings (w : World) (result : Ty) : Tree → Prop
  | ret : PrimitiveLiteral a result c → LiteralBindings w result (.ret a)
  | retLocal : LiteralBindings w result (.ret (.localVar x))
  | bind : PrimitiveLiteral a ty c → LiteralBindings w result k → LiteralBindings w result (.bind x a k)
  | call : w.functions.lookup f = some {params := [(param,.val,ty)]} →
      LiteralBindings w result k → LiteralBindings w result (.call f x k)

private def PlainClosed (w : World) (s : State T L) : Prop :=
  ∀ e ∈ s.locals, w.nonPlain e.2.ty = false ∧ e.2.content.hasAnyOpen = false

omit [Connectives L] in
private theorem PlainClosed.addWhole {s : State T L} {ty : Ty} (quiet : PlainClosed w s)
    (plain : w.nonPlain (ty.core : CTy T L) = false) (x : String) (value : T) :
    PlainClosed w (s.addLocal x {ty := ty.core,content := .whole value}) := by
  intro e mem
  rcases List.mem_append.mp mem with old | added
  · exact quiet e old
  · simp only [List.mem_singleton] at added
    subst e
    exact ⟨plain,by simp [Content.hasAnyOpen]⟩

omit [Connectives L] in
private theorem PlainClosed.addLiteral {s : State T L} (quiet : PlainClosed w s)
    (literal : PrimitiveLiteral a ty c) (x : String) (value : T) :
    PlainClosed w (s.addLocal x {ty := ty.core,content := .whole value}) :=
  quiet.addWhole (by cases literal <;> rfl) x value

private def CopyWhole (w : World) (s : State T L) : Prop :=
  ∀ e ∈ s.locals, ∃ value, e.2.content = .whole value ∧ w.copies e.2.ty = true

omit [Connectives L] in
private theorem CopyWhole.addLiteral {s : State T L} (whole : CopyWhole w s)
    (literal : PrimitiveLiteral a ty c) (x : String) (value : T) :
    CopyWhole w (s.addLocal x {ty := ty.core,content := .whole value}) := by
  intro e mem
  rcases List.mem_append.mp mem with old | added
  · exact whole e old
  · simp only [List.mem_singleton] at added
    subst e
    cases literal <;> exact ⟨value,rfl,rfl⟩

private theorem plainClean [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    (quiet : PlainClosed w flow) (xs : List String)
    (accepted : Build.Yields (clean (sourceRules K) w flow p xs) edge) : edge.cleanup = [] := by
  induction xs generalizing edge with
  | nil =>
    change Work.Outcome.accept ⟨flow,[],flow⟩ = Work.Outcome.accept edge at accepted
    cases accepted
    rfl
  | cons x xs ih =>
    simp only [clean] at accepted
    obtain ⟨_,_,accepted⟩ := Build.stage_accept accepted
    obtain ⟨a,checked,rest⟩ := Build.stage_accept accepted
    cases a <;> try cases rest
    case dropTarget result =>
      cases result with
      | none => exact ih rest
      | some target =>
        obtain ⟨recName,value,here,needDrop,_⟩ := dropAction_accepted K w flow x checked
        obtain ⟨_,_,locals,_⟩ := List.lookup_eq_some_iff.mp here
        have present : (x,{ty := (Ty.record recName).core,content := .whole value}) ∈ flow.locals := by
          rw [locals]
          simp
        have isPlain := (quiet _ present).1
        unfold World.nonPlain at isPlain
        rw [needDrop] at isPlain
        cases isPlain
    case dropFields =>
      obtain ⟨ty,fs,obligation,here,needDrop⟩ := dropFields_accepted K w flow x checked
      obtain ⟨_,_,locals,_⟩ := List.lookup_eq_some_iff.mp here
      have present : (x,{ty,content := .opened fs obligation}) ∈ flow.locals := by
        rw [locals]
        simp
      have isPlain := (quiet _ present).1
      unfold World.nonPlain at isPlain
      rw [needDrop] at isPlain
      cases isPlain

private theorem plainExit [DecidableEq T] [DecidableEq L] (K : Logic T L) (w : World)
    (quiet : PlainClosed w flow) (accepted : Build.Yields (exits (sourceRules K) w p flow) cs) : cs = [] := by
  obtain ⟨_,_,restored⟩ := Build.stage_accept accepted
  obtain ⟨xs,_,rest⟩ := Build.stage_accept restored
  obtain ⟨edge,cleaned,chosen⟩ := Build.stage_accept rest
  change Work.Outcome.accept edge.cleanup = Work.Outcome.accept cs at chosen
  exact (Work.Outcome.accept.inj chosen).symm.trans (plainClean K w quiet xs cleaned)

private theorem PrimitiveLiteral.rename (literal : PrimitiveLiteral a ty c) (rename : String → String) :
    a.rename rename = a := by cases literal <;> rfl

private theorem quietReturn [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (quiet : PlainClosed w core) (noHolds : core.holds = [])
    (evaluated : OperandOk K (declarations K w) before op ty.core value core) :
    Checks K (declarations K w) (({params := [], result := ty} : Header).sig K) [] before (.ret op []) := by
  obtain ⟨_,same,_⟩ := related.state
  have locals := congrArg State.locals same
  change core.locals = source.flow.locals at locals
  have holds := congrArg State.holds same
  change core.holds = source.flow.holds at holds
  exact related.returnStep K laws w {params := [],result := ty} ⟨rfl,rfl⟩ evaluated
    (by intro _ mem; cases mem) (by rw [← locals]; exact fun e mem _ => .plain (quiet e mem).1)
    (by rw [← locals]; exact fun e mem => (quiet e mem).2)
    (fun never => nomatch never) (holds.symm.trans noHolds)

private theorem quietSavedReturn [DecidableEq T] (K : Logic T L) (laws : LogicLaws K) (w : World)
    {source : Context T L} {core : State T L} (related : Related names source core)
    (ty : Ty) (tmp : String) (fresh : core.fresh tmp) (quiet : PlainClosed w core)
    (copy : w.copies (ty.core : CTy T L) = true) (plain : w.nonPlain (ty.core : CTy T L) = false)
    (noHolds : core.holds = []) (noKnown : core.known = []) (noPayloads : core.payloads = [])
    (operand : OperandOk K (declarations K w) (core.addLocal tmp ⟨ty.core,.owned,.moved⟩)
      op ty.core value (core.addLocal tmp ⟨ty.core,.owned,.moved⟩)) :
    Checks K (declarations K w) (({params := [],result := ty} : Header).sig K) [] core
      (.var tmp ty.core (.assign (.loc tmp) (.use op) (.ret (.copy (.loc tmp)) []))) := by
  have step := related.bindStep K laws w "" tmp ty value fresh fresh noHolds noKnown noPayloads (.use operand)
  apply step.2
  exact quietReturn K laws w step.1 (quiet.addWhole plain tmp value) noHolds
    (CoreStage.copyLocal K w _ tmp ty (lookupAdded _ fresh) copy noHolds)

private theorem typedLocal (accepted : Build.Yields (typeAtom w env p (.localVar x)) ty) :
    env.lookup x = some ty := by
  simp only [typeAtom,atomType] at accepted
  cases localType : env.lookup x with
  | none =>
    simp only [localType,Option.isNone_none,↓reduceIte] at accepted
    split at accepted <;> simp [Build.Yields,Build.reject,Build.blocked,Work.result,Work.replay,allRules] at accepted
  | some t =>
    simp only [localType,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at accepted
    obtain ⟨_,checked,found⟩ := typeAnswer_accepted accepted
    have selected := RuleSite.accepted_answer checked (rule := valuesPlace)
      (part := "expression type") (value := t) (by simp [typingRules])
      rfl rfl (by simp [valuesPlace,atomType,localType])
    exact selected.symm.trans found

/-- No statement of the body breaks a rule of asm code, outside a block. -/
private def NoAsmFault (D : Decls T L) (body : Stmt T L) : Prop :=
  ∀ A : AsmScope, A.block = none → asmFault D A body = none

private theorem noAsmRet {D : Decls T L} (v : Operand T L) (proofs : List (LArg T L)) :
    NoAsmFault D (.ret v proofs) := by
  intro A none'
  simp [asmFault,AsmScope.outside,none']

private theorem noAsmUse {D : Decls T L} {rest : Stmt T L} (x : String) (ty : CTy T L)
    (place : Place T L) (v : Operand T L) (later : NoAsmFault D rest) :
    NoAsmFault D (.var x ty (.assign place (.use v) rest)) := by
  intro A none'
  have kept : (A.declare D x ty).block = none := by
    unfold AsmScope.declare
    split <;> simp [none']
  simp [asmFault,rvalFault,kept,later _ kept]

private theorem noAsmUnitCall {rest : Stmt T L} (K : Logic T L) (w : World) (f x : String)
    (args : List (Arg T L)) (posts : List String) (later : NoAsmFault (declarations K w) rest) :
    NoAsmFault (declarations K w) (unitCall f x args posts [] rest) := by
  intro A none'
  have kept : (A.declare (declarations K w) x (.tuple [])).block = none := by
    unfold AsmScope.declare
    split <;> simp [none']
  have forgotten : ((A.declare (declarations K w) x (.tuple [])).forget x).block = none := kept
  have called : rvalFault (declarations K w) (A.declare (declarations K w) x (.tuple []))
      (.call {callee := .fn f} args [] posts []) = none := by
    simp only [rvalFault,Option.bind_eq_none_iff]
    intro fs found
    have listed : ((w.functions ++ w.glueSigs).lookup f).map (Header.sig K) = some fs := found
    obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp listed
    unfold callFault
    rw [kept]
    rfl
  simp [unitCall,asmFault,called,kept,later _ forgotten]

private theorem literalBindingsBody [JoinOps T L] [DecidableEq T] [DecidableEq L]
    (K : Logic T L) (laws : LogicLaws K) (w : World) (result : Ty)
    (fragment : LiteralBindings w result tree)
    (typed : Build.Yields (tree.fold (typeNode implicit w result) p types) ())
    {source : Context T L} {core : State T L}
    (planned : SourceStage.BodyValid K (sourceRules K) w p names source tree plan)
    (lowered : LoweringStage.BodyValid K {params := [],result} p live plan body)
    (state : StraightState types names source core live (straightDeclarations body))
    (quiet : PlainClosed w core) (whole : CopyWhole w core) :
    Checks K (declarations K w) (({params := [],result} : Header).sig K) [] core body ∧
      NoAsmFault (declarations K w) body := by
  induction fragment generalizing p types names plan body core source live with
  | ret literal =>
    have ok := literal.correct (T := T) (L := L) (typedReturnStep (by cases literal <;> simp) typed)
    cases planned with
    | result => cases literal
    | ret selected clean shape =>
      rw [literal.rename] at selected
      cases literal.selected K selected
      obtain ⟨_,same,_⟩ := state.related.state
      have sameLocals := congrArg State.locals same
      change core.locals = source.flow.locals at sameLocals
      cases plainExit K w (fun e mem => quiet e (sameLocals.symm ▸ mem)) clean
      cases shape
      cases lowered with
      | direct cert _ =>
        have eq := cert.1
        change Work.Outcome.accept [] = Work.Outcome.accept _ at eq
        cases eq
        exact ⟨quietReturn K laws w state.related quiet state.noHolds (.const ok),noAsmRet _ _⟩
      | ret cert cleanup =>
        have eq := cert.1
        change Work.Outcome.accept [] = Work.Outcome.accept _ at eq
        cases eq
        cases cleanup
        exact ⟨quietReturn K laws w state.related quiet state.noHolds (.const ok),noAsmRet _ _⟩
      | saved cert operand fresh cleanup =>
        have eq := cert.1
        change Work.Outcome.accept [] = Work.Outcome.accept _ at eq
        cases eq
        cases cleanup
        have tmpFresh := state.available _ (by simp [straightDeclarations]) fresh
        exact ⟨quietSavedReturn K laws w state.related result _ tmpFresh quiet
          (by cases literal <;> rfl) (by cases literal <;> rfl)
          state.noHolds state.noKnown state.noPayloads (.const ok),noAsmUse _ _ _ _ (noAsmRet _ _)⟩
  | @retLocal x =>
    have typedArg := typedLocal (typedReturnStep (by simp) typed)
    obtain ⟨entry,located,ty⟩ := state.typesAgree x result typedArg
    obtain ⟨_,same,_⟩ := state.related.state
    let name := TypingCandidate.name names x
    have coreHere : core.lookup name = some entry :=
      (congrArg (fun s : State T L => s.lookup name) same).trans located
    obtain ⟨_,_,locals,_⟩ := List.lookup_eq_some_iff.mp coreHere
    have present : (name,entry) ∈ core.locals := by rw [locals]; simp
    obtain ⟨value,content,copies⟩ := whole (name,entry) present
    have plain := (quiet (name,entry) present).1
    obtain ⟨_,mode,_⟩ := entry
    cases ty
    cases content
    cases planned with
    | ret selected cleanup shape =>
      rcases CoreStage.selectedLocal K w source p name result located selected with
        ⟨_,rfl⟩ | ⟨impossible,_,_⟩
      · have sameLocals := congrArg State.locals same
        change core.locals = source.flow.locals at sameLocals
        cases plainExit K w (fun e mem => quiet e (sameLocals.symm ▸ mem)) cleanup
        cases shape
        cases lowered with
        | direct cert _ =>
          have eq := cert.1
          change Work.Outcome.accept [] = Work.Outcome.accept _ at eq
          cases eq
          exact ⟨quietReturn K laws w state.related quiet state.noHolds
            (CoreStage.copyLocal K w core name result coreHere copies state.noHolds),noAsmRet _ _⟩
        | saved cert _ unused cleanup =>
          have eq := cert.1
          change Work.Outcome.accept [] = Work.Outcome.accept _ at eq
          cases eq
          cases cleanup
          have fresh := state.available _ (by simp [straightDeclarations]) unused
          exact ⟨quietSavedReturn K laws w state.related result _ fresh quiet copies plain
            state.noHolds state.noKnown state.noPayloads
            (CoreStage.copyLocal K w _ name result (lookupExtended _ coreHere) copies state.noHolds),
            noAsmUse _ _ _ _ (noAsmRet _ _)⟩
      · simp [copies] at impossible
  | bind literal _ ih =>
    obtain ⟨_,argument,tailTyped⟩ := typedBindStep typed
    cases literal.typed argument
    have ok := literal.correct (T := T) (L := L) argument
    cases planned with
    | bindCall => cases literal
    | bind selected _ continues =>
      rw [literal.rename] at selected continues
      rw [show Atom.written _ = [] by cases literal <;> rfl, List.nil_append] at continues
      cases literal.selected K selected
      cases lowered with
      | bind _ fresh rest =>
        have localFresh := state.available _ (by simp [straightDeclarations]) fresh
        have step := state.related.bindStep K laws w "" _ _ (K.const _)
          localFresh localFresh state.noHolds state.noKnown state.noPayloads (.use (.const ok))
        have later := ih tailTyped continues rest
          ((state.addLocal localFresh _ rfl).restrict (by intro _ mem; simp [straightDeclarations,mem]))
          (quiet.addLiteral literal _ _) (whole.addLiteral literal _ _)
        exact ⟨step.2 _ _ _ later.1,noAsmUse _ _ _ _ later.2⟩
  | @call f param argument k x declared _ ih =>
    obtain ⟨h,calleeParam,calleeArgument,header,params,typedArg,_,_,_,restTyped⟩ := typedCallStep typed
    cases Option.some.inj (header.symm.trans declared)
    have sameTy := (List.cons.inj params).1
    have agreedTy : types.lookup x = some argument :=
      typedArg.trans (congrArg (fun q : String × Mode × Ty => some q.2.2) sameTy).symm
    cases planned with
    | call selected planned =>
      obtain ⟨entry,located,ty⟩ := state.typesAgree x argument agreedTy
      obtain ⟨_,same,_⟩ := state.related.state
      have coreHere : core.lookup (TypingCandidate.name names x) = some entry :=
        (congrArg (fun s : State T L => s.lookup (TypingCandidate.name names x)) same).trans located
      obtain ⟨_,_,locals,_⟩ := List.lookup_eq_some_iff.mp coreHere
      obtain ⟨value,content,copies⟩ := whole
        (TypingCandidate.name names x,entry) (by rw [locals]; simp)
      obtain ⟨_,mode,_⟩ := entry
      cases ty
      cases content
      rcases CoreStage.selectedLocal K w source p _ argument located selected with
        ⟨_,rfl⟩ | ⟨notCopy,_,_⟩
      · cases lowered with
        | @call _ _ _ tmp _ tail _ _ unused lowered =>
          have fresh := state.available _ (by simp [unitCall,straightDeclarations]) unused
          have callee : (declarations K w).sig (.fn f) [] =
              some (({params := [(param,.val,argument)]} : Header).sig K) := by
            simp [declarations,List.lookup_append,declared]
          have framed := lookupExtended (y := tmp) ⟨.tuple [],.owned,.moved⟩ coreHere
          have op := CoreStage.copyLocal K w _ _ argument framed copies state.noHolds
          obtain ⟨ghost,ghostFresh,apart,returned,step⟩ := state.related.ignoredCallFreshStep
            K laws w f param tmp argument callee op fresh fresh state.noHolds state.noHolds
            state.noKnown state.noPayloads (p ++ ".next") .done tail
          have smaller := state.restrict (later := straightDeclarations tail) (by
            intro n mem
            simp [unitCall,straightDeclarations,mem])
          have later := ih restTyped planned lowered
            (smaller.addHidden ghostFresh (by simpa [straightFacts] using apart) (K.snap (.tuple [])))
            quiet whole
          exact ⟨step _ _ later.1,noAsmUnitCall _ _ _ _ _ _ later.2⟩
      · simp [copies] at notCopy

/-- Agreement for literal bindings and unit calls ending in a literal or
local return. Candidate names, including a saved return slot, are free. -/
theorem literalBindingsAgreement [JoinOps T L] [DecidableEq T] [DecidableEq L]
    (K : Logic T L) (laws : LogicLaws K) (w : World) (raw : Tree)
    (fragment : LiteralBindings w result typedTree)
    (typing : TypingStage.Valid ⟨w,{params := [],result},raw⟩ typedTree)
    (source : SourceStage.Valid K ⟨w,{params := [],result},typedTree⟩ plan)
    (lowered : LoweringStage.Valid K {params := [],result} plan body) :
    CoreStage.Valid K w {params := [],result} body := by
  obtain ⟨_,_,typed⟩ := Build.stage_accept typing.2
  obtain ⟨_,_,bodyCheck⟩ := Build.stage_accept typed
  obtain ⟨_,checked,_⟩ := Build.stage_accept bodyCheck
  have built := literalBindingsBody K laws w result fragment checked source lowered
    (StraightState.atEntry K _ _) (by intro _ impossible; cases impossible)
    (by intro _ impossible; cases impossible)
  exact (coreAtEntry K w _ body rfl (built.2 {} rfl)).mpr built.1

/-- The one-return case of the literal binding agreement theorem. -/
theorem literalAgreement [JoinOps T L] [DecidableEq T] [DecidableEq L] (K : Logic T L)
    (laws : LogicLaws K) (w : World) (raw : Tree) (literal : PrimitiveLiteral atom primitive constant)
    (typing : TypingStage.Valid ⟨w,{params := [], result := primitive},raw⟩ (.ret atom))
    (source : SourceStage.Valid K ⟨w,{params := [], result := primitive},.ret atom⟩ plan)
    (lowered : LoweringStage.Valid K {params := [], result := primitive} plan body) :
    CoreStage.Valid K w {params := [], result := primitive} body :=
  literalBindingsAgreement K laws w raw (.ret literal) typing source lowered

section OwnedJoins

variable {T : Type} [DecidableEq T]

-- The represented locals either have one partial shape, may be lost under
-- the plain-local exception, or have only whole and moved-out arrivals.
def OwnedJoinSupport (w : World) (s : Flow T L) (edges : At (Flow T L)) : Prop :=
  partialJoinMismatch refusedPartialJoin w s edges = true ∨
  ∀ (x : String) (l : Local T L), (x,l) ∈ s.locals →
    (uniformPartial edges x).isSome = true ∨
    (arrivalContents edges x).any (plainPartialJoin (policy w s x l)) = true ∨
    (shapes edges x).isSome = true

private theorem mapMSome {α β : Type} (f : α → Option β) (xs : List α)
    (defined : ∀ x ∈ xs, (f x).isSome = true) : (xs.mapM f).isSome = true := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := defined a (by simp)
    have hs := ih (fun a m => defined a (by simp [m]))
    cases eq : f a with
    | none => simp [eq] at ha
    | some b =>
      cases tail : as.mapM f with
      | none => simp [tail] at hs
      | some bs => simp [List.mapM_cons, eq, tail]

omit [DecidableEq T] [Connectives L] in
private theorem supportedAtomic (w : World) (s : Flow T L) (edges : At (Flow T L))
    (good : ∀ (x : String) (l : Local T L), (x,l) ∈ s.locals →
      (uniformPartial edges x).isSome = true ∨
      (arrivalContents edges x).any (plainPartialJoin (policy w s x l)) = true ∨
      (shapes edges x).isSome = true) :
    (arrivingShapes w s edges).isSome = true := by
  unfold arrivingShapes
  apply mapMSome
  rintro ⟨x,l⟩ mem
  obtain ⟨original,filter⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at filter
  rcases good x l original with agree | plain | atomic
  · cases result : uniformPartial edges x with
    | none => simp [result] at agree
    | some c => simp [result] at filter
  · have isUnavailable : x ∈ unavailablePlainPartials w s edges := by
      simp only [unavailablePlainPartials, List.mem_filterMap]
      exact ⟨(x,l),original,by simp [plain]⟩
    simp [isUnavailable] at filter
  · cases result : shapes edges x with
    | none => simp [result] at atomic
    | some _ => simp [result]

omit [DecidableEq T] [Connectives L] in
theorem ownedJoinApplies (s : Context T L) (w : World) (site : JoinState.Site)
    (edges : At (Flow T L)) (supported : OwnedJoinSupport w s.flow edges) :
    (valuesOpenJoin (T:=T) (L:=L)).applies ⟨.join site edges,w,s⟩ = true := by
  rcases supported with bad | good
  · simp [valuesOpenJoin,bad]
  · simp [valuesOpenJoin,supportedAtomic w s.flow edges good]

omit [DecidableEq T] in
theorem ownedJoinClaims (K : Logic T L) (s : Context T L) (w : World) (site : JoinState.Site)
    (edges : At (Flow T L)) (supported : OwnedJoinSupport w s.flow edges) :
    RuleSite.claims allRules (⟨.join site edges,w,s⟩ : SourceInput T L) (sourceRules K) =
      [("values.open.join", valuesOpenJoin.says ⟨.join site edges,w,s⟩)] := by
  have id : (valuesOpenJoin (T:=T) (L:=L)).id = "values.open.join" := rfl
  simp [RuleSite.claims, sourceRules, allRules, id, ownedJoinApplies s w site edges supported,
    valuesModesBare, valuesMoved, opsPatLetPlace, valuesOpenOwned, valuesMatchMove, valuesOpenMove, valuesOpenUse, valuesOpenClose,
    typesStruct, valuesLocal, opsLoop, elabJoin, elabDecides, logicFactsFlow, elabDropOrder,
    linearExit, valuesDropSource, valuesOpenAssign, logicVersion, fnContractFinal, valuesOpenBorrowed, holdExit]
-- For every supported input, the join site's complete set of claims either
-- rejects under the join rule or supplies a single unavailable-local answer.
theorem ownedJoinOutcome [DecidableEq L] (K : Logic T L) (s : Context T L) (w : World)
    (site : JoinState.Site) (edges : At (Flow T L))
    (supported : OwnedJoinSupport w s.flow edges) :
    let outcome := RuleSite.resolve ["join agreement","unavailable locals"]
      (RuleSite.claims allRules (⟨.join site edges,w,s⟩ : SourceInput T L) (sourceRules K))
    (∃ xs, outcome = .ok [("unavailable locals",SourceAnswer.unavailable xs)]) ∨
      outcome = .error (.reject ["values.open.join"]) := by
  dsimp only
  rw [ownedJoinClaims K s w site edges supported]
  simp only [valuesOpenJoin]
  split
  · exact Or.inr rfl
  · rename_i locals eq
    generalize hb : (locals.map fun (x,p,xs) => (x,ArrivalMerge.merge p xs)).all
        (fun (_,r) => r.isOk) = passes
    cases passes
    · exact Or.inr rfl
    · exact Or.inl ⟨_,rfl⟩
theorem ownedJoinKnockout [DecidableEq L] (K : Logic T L) (s : Context T L)
    (w : World) (site : JoinState.Site) (edges : At (Flow T L)) :
    RuleSite.resolve ["join agreement","unavailable locals"]
      (RuleSite.claims (withoutRule "values.open.join")
        (⟨.join site edges,w,s⟩ : SourceInput T L) (sourceRules K)) =
      .error (.gap (.silent "join agreement")) := rfl

end OwnedJoins

section OwnedLetPatterns

variable {T : Type} [DecidableEq T] [DecidableEq L]

omit [DecidableEq T] [DecidableEq L] in
theorem ownedLetClaims (K : Logic T L) (s : Context T L) (w : World)
    (pat : LetPlacePattern) (root : String) :
    let input : SourceInput T L := ⟨.letPlace root pat,w,s⟩
    RuleSite.claims allRules input (sourceRules K) =
      if (s.flow.lookup root).any (fun l => l.access == .owned) then
        [("ops.pat.let-place",opsPatLetPlace.says input)]
      else [] := by
  cases owns : (s.flow.lookup root).any (fun l => l.access == .owned) <;>
    simp [sourceRules, RuleSite.claims, allRules, opsPatLetPlace, owns,
      valuesOpenJoin, valuesModesBare, valuesMoved, valuesOpenOwned, valuesMatchMove, valuesOpenMove, valuesOpenUse,
      valuesOpenClose, typesStruct, valuesLocal, valuesOpenAssign, opsLoop, elabJoin, elabDecides,
      logicFactsFlow, elabDropOrder, linearExit, valuesDropSource, logicVersion, fnContractFinal, valuesOpenBorrowed, holdExit]

theorem ownedLetPreservesIgnored (K : Logic T L) (s : Context T L) (w : World)
    (pat : LetPlacePattern) (root : String)
    (owned : (s.flow.lookup root).any (fun l => l.access == .owned) = true) :
    RuleSite.resolve ["ignored parts"]
      (RuleSite.claims allRules (⟨.letPlace root pat,w,s⟩ : SourceInput T L) (sourceRules K)) =
      .ok [("ignored parts",SourceAnswer.preserve)] := by
  rw [ownedLetClaims]
  simp only [owned, ite_true]
  rfl

theorem ownedLetKnockout (K : Logic T L) (s : Context T L) (w : World)
    (pat : LetPlacePattern) (root : String) :
    RuleSite.resolve ["ignored parts"]
      (RuleSite.claims (withoutRule "ops.pat.let-place")
        (⟨.letPlace root pat,w,s⟩ : SourceInput T L) (sourceRules K)) =
      .error (.gap (.silent "ignored parts")) := rfl

end OwnedLetPatterns

/-- The enum arm's complete source answer separates whether the arm takes
payload apart from whether it may do so. Both use only its type and
written binding shape. -/
theorem enumArmOutcome {T : Type} [DecidableEq T] [DecidableEq L]
    (K : Logic T L) (w : World) (s : Context T L) (ty : CTy T L) (binds moves : Bool) :
    let takes := binds || (moves && w.cleanup ty)
    let answer := RuleSite.resolve ["arm payload","owned payload access"]
      (RuleSite.claims allRules (⟨.enumArm ty binds moves,w,s⟩ : SourceInput T L) (sourceRules K))
    answer = if takes && w.hasDrop ty then .error (.reject ["values.open.owned"])
      else .ok [("arm payload",if takes then SourceAnswer.move else SourceAnswer.preserve)] := by
  let i : SourceInput T L := ⟨.enumArm ty binds moves,w,s⟩
  have claims : RuleSite.claims allRules i (sourceRules K) =
      [("values.open.owned",valuesOpenOwned.says i),
       ("values.match.move",valuesMatchMove.says i)] := rfl
  dsimp only
  rw [show (⟨.enumArm ty binds moves,w,s⟩ : SourceInput T L) = i from rfl, claims]
  cases cleanup : w.cleanup ty <;> cases ownDrop : w.hasDrop ty <;>
    cases binds <;> cases moves <;>
    simp [i, valuesOpenOwned, valuesMatchMove, cleanup, ownDrop] <;> rfl

/-- A supported owned-place match leaves every ignored part alone, through
the same explicit rule site used for enum arm payload selection. -/
theorem ownedPlaceMatchOutcome {T : Type} [DecidableEq T] [DecidableEq L]
    (K : Logic T L) (w : World) (s : Context T L) (pat : LetPlacePattern) (root : String)
    (owned : (s.flow.lookup root).any (fun l => l.access == .owned) = true) :
    RuleSite.resolve ["ignored parts"]
      (RuleSite.claims allRules (⟨.matchPlace root pat,w,s⟩ : SourceInput T L) (sourceRules K)) =
      .ok [("ignored parts",SourceAnswer.preserve)] := by
  have claims : RuleSite.claims allRules (⟨.matchPlace root pat,w,s⟩ : SourceInput T L) (sourceRules K) =
      [("values.match.move",{answers := [("ignored parts",SourceAnswer.preserve)]})] := by
    simp [RuleSite.claims, sourceRules, allRules, valuesMatchMove, owned,
      valuesOpenJoin, valuesModesBare, valuesMoved, opsPatLetPlace, valuesOpenOwned, valuesOpenMove,
      valuesOpenUse, valuesOpenClose, typesStruct, valuesLocal, valuesOpenAssign, opsLoop, elabJoin,
      elabDecides, logicFactsFlow, elabDropOrder, linearExit, valuesDropSource, logicVersion, fnContractFinal, valuesOpenBorrowed, holdExit]
  rw [claims]
  rfl

end Reference.Shared
