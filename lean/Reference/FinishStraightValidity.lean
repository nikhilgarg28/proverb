import Reference.FinishLower
import Reference.FinishValidity

/-! The first straight-line validity judgments. The relations consume a
candidate tree, plan or Core body. They do not compare against a runner's
choice of local names or return temporary. -/
namespace Reference.Shared
variable {L : Type} [Connectives L]
open Proverb.CoreSpec

namespace TypingStage

/-- The candidate determines the explicitly chosen types and binding names.
The two validation passes use the runner's declaration and body rule sites. -/
def Valid (p : Input) (out : Tree) : Prop :=
  Build.Yields (typingDeclarations p) () ∧ Build.Yields (TypingCandidate.checkBody p out) ()

theorem typing_valid (accepted : Build.Yields (typing p) typed) : Valid p typed.body := by
  unfold typing at accepted
  obtain ⟨_,headers,h⟩ := Build.stage_accept accepted
  obtain ⟨body,_,h⟩ := Build.stage_accept h
  obtain ⟨_,checked,done⟩ := Build.stage_accept h
  change Work.Outcome.accept { p with body } = Work.Outcome.accept typed at done
  cases done
  exact ⟨headers,checked⟩

end TypingStage

namespace SourceStage
variable [DecidableEq T] [DecidableEq L] [JoinOps T L]

/-- The candidate chooses binders. The operand, edit and cleanup commitments
are the results of the source sites, including their registered checks. -/
inductive BodyValid (K : Logic T L) (rules : SourceRules T L) (w : World) :
    String → Bindings → Context T L → Tree → Plan T L → Prop
  | finish : BodyValid K rules w p names s .done .done
  | ret : Build.Yields (select K rules w s p (a.rename (TypingCandidate.name names))) v →
      Build.Yields (exits rules w p v.after) cs →
      out = v.wrap (.ret v.op cs v.after v.value) →
      BodyValid K rules w p names s (.ret a) out
  | implicitUnit : Build.Yields (select K rules w s p .unit) v →
      Build.Yields (exits rules w p s.flow) cs →
      BodyValid K rules w p names s .implicitReturn (.ret v.op cs s.flow v.value)
  | bind : Build.Yields (select K rules w s p (a.rename (TypingCandidate.name names))) v →
      Build.Yields (bindName rules w {s with flow := v.after} p y) () →
      BodyValid K rules w (p ++ ".next") ((x,y)::names)
        ({s with
          flow := v.after.addLocal y {ty := v.ty, content := .whole v.value}
          writes := (a.rename (TypingCandidate.name names)).written ++ s.writes}) next plan →
      BodyValid K rules w p names s (.bind x a next) (v.wrap (.bind y v.ty v.op plan))
  | call : Build.Yields (select K rules w s p (.localVar (TypingCandidate.name names x))) v →
      BodyValid K rules w (p ++ ".next") names {s with flow := v.after} next plan →
      BodyValid K rules w p names s (.call f x next)
        (.call {target := f, before := s.flow, after := v.after} v.op plan)
  | result : Build.Yields (scalarCallType w p f false) ty →
      Build.Yields (select K rules w s p (.localVar (TypingCandidate.name names x))) v →
      Build.Yields (exits rules w p v.after) cs →
      BodyValid K rules w p names s (.ret (.applied f x))
        (.result {target := f, before := s.flow, after := v.after} v.op ty cs)
  | bindCall : Build.Yields (scalarCallType w p f true) ty →
      Build.Yields (select K rules w s p (.localVar (TypingCandidate.name names arg))) v →
      Build.Yields (bindName rules w {s with flow := v.after} p y) () →
      BodyValid K rules w (p ++ ".next") ((x,y)::names)
        {s with flow := callResultState K p y ty v.after} next plan →
      BodyValid K rules w p names s (.bind x (.applied f arg) next)
        (.bindCall y ty {target := f, before := s.flow, after := v.after} v.op plan)
  | elements :
      Build.Yields (indexedCall K rules w s p f (TypingCandidate.name names x)
        (TypingCandidate.name names i) (TypingCandidate.name names j)) (c,n) →
      BodyValid K rules w (p ++ ".next") names
        {s with flow := c.after, writes := (TypingCandidate.name names x,[])::s.writes} next plan →
      BodyValid K rules w p names s (.elements f x i j next)
        (.elements c (TypingCandidate.name names x) (TypingCandidate.name names i)
          (TypingCandidate.name names j) n plan)

def ValidWith (K : Logic T L) (rules : SourceRules T L) (p : Input) (plan : Plan T L) : Prop :=
  BodyValid K rules p.world "body" (p.header.params.map fun (x,_,_) => (x,x))
    (initialContext K p.header) p.body plan

def Valid (K : Logic T L) (p : Input) (plan : Plan T L) : Prop :=
  ValidWith K (sourceRules K) p plan

def Direct : Atom → Prop
  -- Proof binders add logical variables, not runtime locals.
  | .absurd .. | .prove .. | .proofInput .. | .applied .. | .callValue .. => False
  | _ => True

/-- The straight-line fragment can select values, perform cleanup, and
call functions by value. The runner also admits indexed mutable
arguments, which the agreement theorem excludes by using `false`.
A complete function ends in an explicit or implicit return. The slice
excludes fallthrough to a block continuation, branches, loops, transfer,
standalone expression statements, assignment, deferred initialization
and syntax following a terminal. -/
inductive Straight (indexed : Bool) : Tree → Prop
  | implicitUnit : Straight indexed .implicitReturn
  | ret : Direct a → Straight indexed (.ret a)
  | bind : Direct a → Straight indexed next → Straight indexed (.bind x a next)
  | call : Straight indexed next → Straight indexed (.call f x next)
  | result : Straight indexed (.ret (.applied f x))
  | bindCall : Straight indexed next → Straight indexed (.bind x (.applied f arg) next)
  | elements : indexed = true → Straight indexed next → Straight indexed (.elements f x i j next)

private inductive IdentityBindings : Bindings → Prop
  | nil : IdentityBindings []
  | cons : IdentityBindings names → IdentityBindings ((x,x)::names)

private theorem identityName (h : IdentityBindings names) (x : String) :
    TypingCandidate.name names x = x := by
  induction h with
  | nil => rfl
  | @cons _ y _ ih =>
    by_cases eq : y = x
    · subst y
      simp [TypingCandidate.name]
    · have ne : x ≠ y := Ne.symm eq
      have differs : (x == y) = false := beq_eq_false_iff_ne.mpr ne
      simpa [TypingCandidate.name,List.lookup_cons,differs] using ih

private theorem renameNeed (q : Need) : q.rename id = q := by
  induction q <;> simp_all [Need.rename]

mutual
private theorem renameIdentity (h : IdentityBindings names) (a : Atom) :
    a.rename (TypingCandidate.name names) = a := by
  cases a <;> try simp only [Atom.rename,identityName h]
  · simp [show TypingCandidate.name names = id from funext (identityName h)]
  · simp [show TypingCandidate.name names = id from funext (identityName h)]
  · simp [renameNeed,show TypingCandidate.name names = id from funext (identityName h)]
  · rename_i x f rhs; cases rhs <;> rfl
  · rw [renameIdentity h]
  · rw [renameArgsIdentity h]
    simp [show TypingCandidate.name names = id from funext (identityName h),Contract.Slots.rename_id]
  · rw [renameIdentity h]
  · rename_i x i; cases i <;> simp only [Atom.rename,identityName h]
  · rw [renameIdentity h]
  · rw [renameFieldsIdentity h]
  · rw [renameArgsIdentity h]

private theorem renameFieldsIdentity (h : IdentityBindings names) (fs : List (String × Atom)) :
    Atom.renameFields (TypingCandidate.name names) fs = fs := by
  match fs with
  | [] => rfl
  | (_,_)::_ => rw [Atom.renameFields,renameIdentity h,renameFieldsIdentity h]

private theorem renameArgsIdentity (h : IdentityBindings names) (xs : List Atom) :
    Atom.renameArgs (TypingCandidate.name names) xs = xs := by
  match xs with
  | [] => rfl
  | _::_ => rw [Atom.renameArgs,renameIdentity h,renameArgsIdentity h]
end

private theorem straightNode (K : Logic T L) (rules : SourceRules T L) (w : World)
    (header : Header) (straight : Straight indexed tree) (namesOk : IdentityBindings names)
    (accepted : Build.Yields (tree.fold (sourceNode K rules w header) p s) (plan,output)) :
    BodyValid K rules w p names s tree plan := by
  induction straight generalizing names p s plan output with
  | implicitUnit =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
    obtain ⟨cs,cleanup,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (Plan.ret v.op cs s.flow v.value,s) = Work.Outcome.accept (plan,output) at h
    cases h
    exact .implicitUnit picked cleanup
  | @ret a direct =>
    cases a <;> cases direct <;> simp only [Tree.fold,sourceNode] at accepted
    all_goals
      obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
      obtain ⟨cs,cleanup,h⟩ := Build.stage_accept h
      change Work.Outcome.accept (v.wrap (.ret v.op cs v.after v.value),_) = Work.Outcome.accept (plan,output) at h
      cases h
      apply BodyValid.ret _ cleanup rfl
      rw [renameIdentity namesOk]
      exact picked
  | @bind a next x direct _ ih =>
    cases a <;> cases direct <;> simp only [Tree.fold,sourceNode] at accepted
    all_goals
      obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
      obtain ⟨chosen,named,h⟩ := Build.stage_accept h
      cases chosen
      obtain ⟨⟨rest,after⟩,continued,h⟩ := Build.stage_accept h
      change Work.Outcome.accept (v.wrap (.bind x v.ty v.op rest),after) =
        Work.Outcome.accept (plan,output) at h
      cases h
      refine BodyValid.bind (v := v) ?_ named ?_
      · rw [renameIdentity namesOk]
        exact picked
      · rw [renameIdentity namesOk]
        exact ih (.cons namesOk) continued
  | @call next f x _ ih =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
    obtain ⟨⟨rest,after⟩,continued,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (.call {target := f,before := s.flow,after := v.after} v.op rest,after) =
      Work.Outcome.accept (plan,output) at h
    cases h
    apply BodyValid.call _ (ih namesOk continued)
    rw [identityName namesOk]
    exact picked
  | @result f x =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨ty,scalar,h⟩ := Build.stage_accept accepted
    obtain ⟨v,picked,h⟩ := Build.stage_accept h
    obtain ⟨cs,cleanup,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (.result {target := f,before := s.flow,after := v.after} v.op ty cs,_) =
      Work.Outcome.accept (plan,output) at h
    cases h
    exact .result scalar (by simpa only [identityName namesOk] using picked) cleanup
  | @bindCall next x f arg _ ih =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨ty,scalar,h⟩ := Build.stage_accept accepted
    obtain ⟨v,picked,h⟩ := Build.stage_accept h
    obtain ⟨chosen,named,h⟩ := Build.stage_accept h
    cases chosen
    obtain ⟨⟨rest,after⟩,continued,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (.bindCall x ty {target := f,before := s.flow,after := v.after} v.op rest,after) =
      Work.Outcome.accept (plan,output) at h
    cases h
    exact .bindCall scalar (by simpa only [identityName namesOk] using picked) named
      (ih (.cons namesOk) continued)
  | @elements next f x i j _ _ ih =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨⟨c,n⟩,called,h⟩ := Build.stage_accept accepted
    obtain ⟨⟨rest,after⟩,continued,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (Plan.elements c x i j n rest,after) =
      Work.Outcome.accept (plan,output) at h
    cases h
    simpa only [identityName namesOk] using
      BodyValid.elements (K := K) (rules := rules) (w := w) (s := s) (p := p) (names := names)
        (f := f) (x := x) (i := i) (j := j) (c := c) (n := n) (next := next) (plan := rest)
        (by simpa only [identityName namesOk] using called)
        (by simpa only [identityName namesOk] using ih namesOk continued)

private theorem parameterBindings : ∀ params : List (String × Mode × Ty),
    IdentityBindings (params.map fun (x,_,_) => (x,x))
  | [] => .nil
  | (_,_,_) :: rest => .cons (parameterBindings rest)

theorem source_valid (K : Logic T L) (rules : SourceRules T L) (p : Input)
    (straight : Straight indexed p.body)
    (accepted : Build.Yields (source K rules p) plan) : ValidWith K rules p plan := by
  unfold source at accepted
  obtain ⟨⟨candidate,output⟩,body,h⟩ := Build.stage_accept accepted
  change Work.Outcome.accept candidate = Work.Outcome.accept plan at h
  cases h
  exact straightNode K rules p.world p.header straight (parameterBindings p.header.params) body

end SourceStage

namespace CoreStage
variable {T : Type} [DecidableEq T] [DecidableEq L]

omit [DecidableEq T] [DecidableEq L] [Connectives L] in
private theorem runtimeShape (t : Ty) :
    (t.core : CTy T L).unsized = false ∧ (t.core : CTy T L).isLogical = false := by
  cases t <;> exact ⟨rfl,rfl⟩

private theorem bareAnswers (K : Logic T L) (w : World) (s : Context T L) (x : String)
    (localHere : s.flow.lookup x = some ⟨ty,m,.whole y⟩) (choice : w.copies ty = copies)
    (resolved : RuleSite.Valid (sourceRules K) ["value mode","local content"]
      ⟨.place x true,w,s⟩ answers) :
    answers.lookup "local content" = some (if copies then .preserve else .moveRoot x) ∧
    answers.lookup "value mode" = some (if copies then .copy else .move) := by
  have registered : (valuesModesBare : Rule (SourceInput T L) (SourceAnswer T L)) ∈ sourceRules K := by
    simp [sourceRules]
  have applies : valuesModesBare.applies ⟨.place x true,w,s⟩ = true := by
    simp [valuesModesBare,localHere]
  exact ⟨RuleSite.accepted_answer resolved registered rfl applies (by simp [valuesModesBare,localHere,choice]),
    RuleSite.accepted_answer resolved registered rfl applies (by simp [valuesModesBare,localHere,choice])⟩

theorem selectedLocal [JoinOps T L] (K : Logic T L) (w : World) (s : Context T L) (p x : String) (ty : Ty)
    (localHere : s.flow.lookup x = some ⟨ty.core,m,.whole y⟩)
    (accepted : Build.Yields (select K (sourceRules K) w s p (.localVar x)) v) :
    (w.copies (ty.core : CTy T L) = true ∧
      v = ⟨ty.core,.copy (.loc x),y,s.flow,none⟩) ∨
    (w.copies (ty.core : CTy T L) = false ∧ canTake m = true ∧
      v = ⟨ty.core,.move (.loc x),y,take s.flow x,none⟩) := by
  cases canCopy : w.copies (ty.core : CTy T L) with
  | true =>
    simp only [Build.Yields, select, selectLocal, localHere, canCopy, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at accepted
    change ((RuleSite.run .source p _ _ _).run allRules _).result = _ at accepted
    obtain ⟨_,site,got⟩ := RuleSite.accepted_site accepted
    have ⟨content,mode⟩ := bareAnswers K w s x localHere canCopy site
    simp [content,mode,applySource,Pure.pure,Build.done,Work.result,Work.replay] at got
    exact .inl ⟨rfl,got.symm⟩
  | false =>
    by_cases owner : canTake m = true
    · simp only [Build.Yields,select,selectLocal,localHere,canCopy,Bool.not_false,owner,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at accepted
      change ((RuleSite.run .source p _ _ _).run allRules _).result = _ at accepted
      obtain ⟨_,site,got⟩ := RuleSite.accepted_site accepted
      have ⟨content,mode⟩ := bareAnswers K w s x localHere canCopy site
      simp [content,mode,applySource,Pure.pure,Build.done,Work.result,Work.replay] at got
      exact .inr ⟨rfl,owner,got.symm⟩
    · have notOwner := Bool.eq_false_iff.mpr owner
      simp [Build.Yields,select,selectLocal,localHere,canCopy,notOwner,Build.reject,allRules,Work.result,Work.replay] at accepted

omit [DecidableEq L] in
theorem copyLocal (K : Logic T L) (w : World) (s : State T L) (x : String) (ty : Ty)
    (found : s.lookup x = some ⟨ty.core,mode,.whole value⟩)
    (copyable : w.copies (ty.core : CTy T L) = true) (noHolds : s.holds = []) :
    OperandOk K (declarations K w) s (.copy (.loc x)) ty.core value s :=
  .copy (.loc found) copyable (runtimeShape ty).1 (fragmentValue K w _) (by
    intro e mem
    simp [State.held,noHolds] at mem)

omit [DecidableEq L] in
theorem moveLocal (K : Logic T L) (w : World) (s : State T L) (x : String) (ty : Ty)
    (found : s.lookup x = some ⟨ty.core,m,.whole value⟩)
    (noncopy : w.copies (ty.core : CTy T L) = false) (noHolds : s.holds = [])
    (writable : canTake m = true) :
    OperandOk K (declarations K w) s (.move (.loc x)) ty.core value (take s x) := by
  refine .move (.loc found) (by simp [declarations,noncopy]) (runtimeShape ty).1 (fragmentValue K w _) (runtimeShape ty).2
    ⟨?_,?_⟩ ?_
  · intro e mem
    simp [State.held,noHolds] at mem
  · cases m with
    | owned => simp [State.exclusive,found,Content.sharedOpenOn]
    | lent b => cases b <;> simp [canTake,State.exclusive,found,Content.sharedOpenOn] at writable ⊢
    | yielded _ => contradiction
  · change Writes K (declarations K w) s (path x) .moved (take s x)
    have noPayload : s.payloadUnder (path x) = none := by
      apply List.find?_eq_none.mpr
      intro e _
      simp [path,RPlace.prefixOf,RPlace.push]
    exact unmergedWrite (by intros; rfl) noPayload ⟨x,_,.moved,rfl,found,.here,rfl⟩
omit [DecidableEq T] [DecidableEq L] [Connectives L] in
private theorem lookupOpened (K : Logic T L) (old : T) (f : String)
    (table : List (String × CTy T L)) (h : table.lookup f = some ty) :
    (table.map (fun (name,t) => (name,t,Content.whole (LT := L) (K.part old (.field name))))).lookup f =
      some (ty,.whole (K.part old (.field f))) := by
  induction table with
  | nil => simp at h
  | cons field rest ih =>
    obtain ⟨name,t⟩ := field
    by_cases eq : name = f
    · subst name
      simp at h
      simp [h]
    · have ne : f ≠ name := Ne.symm eq
      have test : (f == name) = false := beq_eq_false_iff_ne.mpr ne
      simpa [List.lookup_cons,test] using ih (by simpa [List.lookup_cons,test] using h)

/-- A copying field read consults the declaration and carries the same
snapshot to Core. Runtime fields in this fragment have no dependent types. -/
theorem copiedFieldSelection [JoinOps T L] (K : Logic T L) (laws : LogicLaws K) (w : World)
    (s : Context T L) (p x f : String) (ty : Ty)
    (root : s.flow.lookup x = some ⟨rootTy,m,.whole value⟩)
    (fields : w.fields rootTy = some table) (fieldTy : table.lookup f = some ty.core)
    (copyable : w.copies (ty.core : CTy T L) = true) (noHolds : s.flow.holds = [])
    (accepted : Build.Yields (select K (sourceRules K) w s p (.field x f)) v) :
    OperandOk K (declarations K w) s.flow v.op v.ty v.value v.after := by
  simp only [select,root,openFields,fields,Option.map_some,lookupOpened K value f table fieldTy] at accepted
  change ((RuleSite.run .source p _ _ _).run allRules _).result = _ at accepted
  obtain ⟨answers,site,got⟩ := RuleSite.accepted_site accepted
  have registered : (typesStruct : Rule (SourceInput T L) (SourceAnswer T L)) ∈ sourceRules K := by
    simp [sourceRules]
  have applies : typesStruct.applies ⟨.field x f,w,s⟩ = true := by
    simp [typesStruct,root,fields,fieldTy,copyable]
  have mode : answers.lookup "field mode" = some .copy :=
    RuleSite.accepted_answer site registered rfl applies (by simp [typesStruct])
  have content : answers.lookup "local content" = some .preserve :=
    RuleSite.accepted_answer site registered rfl applies (by simp [typesStruct])
  have selected : Work.Outcome.accept (Selected.mk ty.core (.copy (.field (.loc x) f))
      (K.part value (.field f)) s.flow none) = Work.Outcome.accept v := by
    simpa [content,mode,applySource,Pure.pure,Build.done,Work.result,Work.replay] using got
  cases selected
  have coreFields : (declarations K w).fieldsOf rootTy = some table := by
    change (w.fields rootTy).orElse _ = _
    rw [fields]
    rfl
  have place := PlaceOk.wholeField (K := K) (D := declarations K w) (.loc root) coreFields fieldTy
  rw [laws.subst_represented] at place
  exact .copy place copyable (runtimeShape ty).1 (fragmentValue K w _)
    (by intro e mem; simp [State.held,noHolds] at mem)

end CoreStage

namespace LoweringStage
variable [DecidableEq T]

def HoleValid (K : Logic T L) (flow : Flow T L) (p : String) (q : Goal T) (proof : T) : Prop :=
  ∃ fromFact, Build.Yields (checkHole K flow p q proof fromFact) proof ∧
    K.hasType flow.logic proof (q.prop K)

inductive CleanupValid (K : Logic T L) (p : String) :
    List String → List (Cleanup T L) → Stmt T L → Stmt T L → Prop
  | done : CleanupValid K p live [] rest rest
  | drop : Build.Yields (dropPlace K p x c.before) chosen →
      name ∉ live → CleanupValid K p live cs rest tail →
      CleanupValid K p live (.drop ⟨.loc x,[]⟩ c::cs) rest
        (unitCall c.target name [.val (.move (.loc chosen))] [] [] tail)
  | dropField : Build.Yields (dropFieldPlace K p x (f::fs) c.before) (chosen,field) →
      name ∉ live → CleanupValid K p live cs rest tail →
      CleanupValid K p live (.drop ⟨.loc x,f::fs⟩ c::cs) rest
        (unitCall c.target name [.val (.move (projected chosen field))] [] [] tail)
  | unpack : CleanupValid K p live cs rest tail →
      CleanupValid K p live (.unpack q::cs) rest (.unpack q tail)
  | clear : CleanupValid K p live cs rest tail →
      CleanupValid K p live (.clear q::cs) rest (.clear q tail)
  | endLocal : CleanupValid K p (live.filter (· != x)) cs rest tail →
      CleanupValid K p live (.endLocal x::cs) rest (.endE x tail)

inductive BodyValid (K : Logic T L) (h : Header) :
    String → List String → Plan T L → Stmt T L → Prop
  | done : BodyValid K h p live .done (.ret (.const .unit) [])
  | ret : Build.Checked (returnProofs {} K search p h flow value) proofs →
      CleanupValid K p live cs (.ret (.const v) proofs) body →
      BodyValid K h p live (.ret (.const v) cs flow value) body
  | direct : Build.Checked (returnProofs {} K search p h flow value) proofs →
      Build.Yields (operand p o) o → BodyValid K h p live (.ret o [] flow value) (.ret o proofs)
  | saved : Build.Checked (returnProofs {} K search p h flow value) proofs →
      Build.Yields (operand p o) o → name ∉ live →
      CleanupValid K p (name::live) cs (.ret (savedOperand name o) proofs) rest →
      BodyValid K h p live (.ret o cs flow value) (.var name h.result.core (.assign (.loc name) (.use o) rest))
  | bind : Build.Yields (operand p o) o → x ∉ live →
      BodyValid K h (p ++ ".next") (x::live) next rest →
      BodyValid K h p live (.bind x ty o next) (.var x ty (.assign (.loc x) (.use o) rest))
  | prepare : BodyValid K h p (constructionNames steps ++ live) next rest →
      Build.Checked (consumeAt {} K search h p rest steps) body →
      BodyValid K h p live (.prepare steps next) body
  | unpack : BodyValid K h p live next rest →
      BodyValid K h p live (.unpack x next) (.unpack (.loc x) rest)
  | call : Build.Yields (operand p o) o → name ∉ live →
      BodyValid K h (p ++ ".next") live next rest →
      BodyValid K h p live (.call c o next) (unitCall c.target name [.val o] [] [] rest)
  | bindCall : Build.Yields (operand p o) o → x ∉ live →
      callResultName p x c.after ∉ x::live →
      BodyValid K h (p ++ ".next") (callResultName p x c.after::x::live) next rest →
      BodyValid K h p live (.bindCall x ty c o next)
        (.var x ty (.assign (.loc x) (.call {callee := .fn c.target} [.val o] [] [] []) rest))
  | result : Build.Yields (operand p o) o → name ∉ live →
      CleanupValid K p (name::live) cs (.ret (.copy (.loc name)) []) rest →
      BodyValid K h p live (.result c o ty cs)
        (.var name ty (.assign (.loc name) (.call {callee := .fn c.target} [.val o] [] [] []) rest))
  | elements :
      Build.Yields (indexTerm K c.before (p ++ ".left") i) a →
      Build.Yields (indexTerm K c.before (p ++ ".right") j) b →
      Build.Yields (indexPair K c.before p i j) (leftIndex,rightIndex) →
      HoleValid K c.before (p ++ ".left") (.bound a n) first →
      HoleValid K c.before (p ++ ".right") (.bound b n) second →
      HoleValid K c.before (p ++ ".apart") (.apart leftIndex rightIndex) distinct →
      indexedTemporary p c live name →
      BodyValid K h (p ++ ".next") (live ++ indexedNames p c) next rest →
      BodyValid K h p live (.elements c x i j n next)
        (unitCall c.target name [.mut (.elem (.loc x) (.copy (.loc i)) first),
          .mut (.elem (.loc x) (.copy (.loc j)) second)] c.posts [distinct] rest)

theorem indexedRename {K : Logic T L} {h : Header} {c : Call T L} {rest : Stmt T L}
    (valid : BodyValid K h p live (.elements c x i j n next)
    (unitCall c.target old [.mut (.elem (.loc x) (.copy (.loc i)) first),
      .mut (.elem (.loc x) (.copy (.loc j)) second)] c.posts [distinct] rest))
    (fresh : indexedTemporary p c live name) :
    BodyValid K h p live (.elements c x i j n next)
      (unitCall c.target name [.mut (.elem (.loc x) (.copy (.loc i)) first),
        .mut (.elem (.loc x) (.copy (.loc j)) second)] c.posts [distinct] rest) := by
  cases valid with
  | elements a b pair one two apart _ k =>
    exact .elements a b pair one two apart fresh k

/-- The candidate chooses temporary names and proof terms. The plan fixes
the statement shape. The registered lower rules select drop places and
indices and check the proposed proofs at their hole sites. -/
def Valid (K : Logic T L) (h : Header) (plan : Plan T L) (body : Stmt T L) : Prop :=
  BodyValid K h "body" (headerNames h) plan body

private theorem operand_same (accepted : Build.Yields (operand p o) op) : op = o := by
  cases o <;> cases accepted <;> rfl

private theorem acceptedBind (accepted : Build.Yields (bindSlot p live x) ()) :
    x ∉ live := by
  intro mem
  simp [bindSlot,mem,Build.Yields,Build.invalidCandidate,Work.result,Work.replay] at accepted

omit [Connectives L] in
private theorem cleanup_valid (K : Logic T L) (p : String) (cs : List (Cleanup T L))
    (accepted : Build.Yields (closeAt K p k live cs) out) :
    CleanupValid K p live cs k out := by
  induction cs generalizing live out with
  | nil =>
    change Work.Outcome.accept k = Work.Outcome.accept out at accepted
    cases accepted
    exact .done
  | cons c rest ih =>
    cases c with
    | unpack q =>
      simp only [closeAt] at accepted
      obtain ⟨tail,cleaned,done⟩ := Build.stage_accept accepted
      change Work.Outcome.accept (.unpack q tail) = Work.Outcome.accept out at done
      cases done
      exact .unpack (ih cleaned)
    | clear q =>
      simp only [closeAt] at accepted
      obtain ⟨tail,cleaned,done⟩ := Build.stage_accept accepted
      change Work.Outcome.accept (.clear q tail) = Work.Outcome.accept out at done
      cases done
      exact .clear (ih cleaned)
    | endLocal x =>
      simp only [closeAt] at accepted
      obtain ⟨tail,cleaned,done⟩ := Build.stage_accept accepted
      change Work.Outcome.accept (.endE x tail) = Work.Outcome.accept out at done
      cases done
      exact .endLocal (ih cleaned)
    | drop pth selected =>
      obtain ⟨root,fields⟩ := pth
      cases root with
      | stat => cases accepted
      | loc x =>
        cases fields with
        | cons projection fields =>
          simp only [closeAt] at accepted
          obtain ⟨tail,cleaned,h⟩ := Build.stage_accept accepted
          obtain ⟨⟨place,fld⟩,picked,h⟩ := Build.stage_accept h
          obtain ⟨op,oper,h⟩ := Build.stage_accept h
          cases operand_same oper
          let name := freshSlot (live ++ selected.before.names) "$tmp"
          change Work.Outcome.accept (unitCall selected.target name
            [.val (.move (projected place fld))] [] [] tail) = Work.Outcome.accept out at h
          cases h
          exact .dropField picked (fun mem => freshSlot_fresh _ _ (List.mem_append_left _ mem)) (ih cleaned)
        | nil =>
          simp only [closeAt] at accepted
          obtain ⟨tail,cleaned,h⟩ := Build.stage_accept accepted
          obtain ⟨place,picked,h⟩ := Build.stage_accept h
          obtain ⟨op,oper,h⟩ := Build.stage_accept h
          cases operand_same oper
          let name := freshSlot (live ++ selected.before.names) "$tmp"
          change Work.Outcome.accept (unitCall selected.target name [.val (.move (.loc place))]
            [] [] tail) = Work.Outcome.accept out at h
          cases h
          exact .drop picked (fun mem => freshSlot_fresh _ _ (List.mem_append_left _ mem)) (ih cleaned)
    | exitScope | release => cases accepted

omit [Connectives L] in
private theorem checkHole_valid (K : Logic T L) (flow : Flow T L) (p : String)
    (q : Goal T) (hint : T) (fromFact : Bool)
    (accepted : Build.Checked (checkHole K flow p q hint fromFact) proof) :
    HoleValid K flow p q proof := by
  have site : RuleSite.Valid (lowerRules K) ["hole term"] ⟨.candidate hint fromFact,flow⟩
      [("hole term",.term hint)] := by
    cases fromFact <;> rfl
  have result := accepted.1
  have ready := accepted.2
  change ((RuleSite.run .lower p _ _ _).run allRules _).result = _ at result
  change ((RuleSite.run .lower p _ _ _).run allRules _).Ready at ready
  rw [RuleSite.run_ok site] at result
  rw [RuleSite.run_ready site] at ready
  change Work.Outcome.accept hint = Work.Outcome.accept proof at result
  cases result
  exact ⟨fromFact,accepted.1,ready.1⟩

omit [Connectives L] in
private theorem fill_valid {K : Logic T L} {search : Search T L} {flow : Flow T L}
    (accepted : Build.Checked (fill K search h flow p q) proof) :
    HoleValid K flow p q proof := by
  cases fact : search.fact flow.logic (q.prop K) with
  | some proof => exact checkHole_valid K flow p q proof true (by simpa [fill,fact] using accepted)
  | none =>
    cases computed : search.compute (q.prop K) with
    | some proof =>
      exact checkHole_valid K flow p q proof false (by simpa [fill,fact,computed] using accepted)
    | none =>
      cases linear : search.linear flow.logic (q.prop K) with
      | some proof =>
        exact checkHole_valid K flow p q proof false (by simpa [fill,fact,computed,linear] using accepted)
      | none =>
        simp only [fill,fact,computed,linear] at accepted
        obtain ⟨_,_,blocked⟩ := Build.stage_accept accepted.1
        cases blocked

inductive Straight : Plan T L → Prop
  | done : Straight .done
  | ret : Straight (.ret o cs flow value)
  | bind : Straight next → Straight (.bind x ty o next)
  | prepare : Straight next → Straight (.prepare steps next)
  | unpack : Straight next → Straight (.unpack x next)
  | call : Straight next → Straight (.call c o next)
  | bindCall : Straight next → Straight (.bindCall x ty c o next)
  | result : Straight (.result c o ty cs)
  | elements : Straight next → Straight (.elements c x i j n next)

omit [DecidableEq T] [Connectives L] in
private theorem Straight.wrap (v : Selected T L) (straight : Straight plan) : Straight (v.wrap plan) := by
  unfold Selected.wrap
  split
  · exact straight
  · exact .unpack straight
  · exact .prepare straight

private theorem straight_body [JoinOps T L] [DecidableEq L] {K : Logic T L} {plan : Plan T L}
    (valid : SourceStage.BodyValid K rules w p names flow tree plan) : Straight plan := by
  induction valid with
  | finish => exact .done
  | ret _ _ shape => rw [shape]; exact Straight.wrap _ .ret
  | implicitUnit => exact .ret
  | bind _ _ _ ih => exact Straight.wrap _ (.bind ih)
  | call _ _ ih => exact .call ih
  | result => exact .result
  | bindCall _ _ _ _ ih => exact .bindCall ih
  | elements _ _ ih => exact .elements ih

theorem straight_source [JoinOps T L] [DecidableEq L] {K : Logic T L} {plan : Plan T L}
    (valid : SourceStage.Valid K input plan) : Straight plan := straight_body valid

def terminalWithoutIndexed : Plan T L → Prop
  | .ret .. | .result .. => True
  | .bind _ _ _ rest | .bindCall _ _ _ _ rest | .call _ _ rest | .unpack _ rest | .prepare _ rest =>
    terminalWithoutIndexed rest
  | _ => False

omit [DecidableEq T] [Connectives L] in
private theorem terminalWrap (v : Selected T L) (h : terminalWithoutIndexed rest) :
    terminalWithoutIndexed (v.wrap rest) := by
  unfold Selected.wrap
  split <;> exact h

theorem terminal_body [JoinOps T L] [DecidableEq L] {K : Logic T L}
    (source : SourceStage.BodyValid K rules w p names flow tree plan)
    (scope : SourceStage.Straight false tree) : terminalWithoutIndexed plan := by
  induction source with
  | finish => cases scope
  | elements => cases scope with | elements impossible _ => cases impossible
  | ret _ _ shape => rw [shape]; exact terminalWrap _ trivial
  | implicitUnit | result => exact trivial
  | bind picked _ _ ih =>
    cases scope with
    | bind _ rest => exact terminalWrap _ (ih rest)
    | bindCall rest =>
      exact terminalWrap _ (ih rest)
  | call _ _ ih => cases scope with | call rest => exact ih rest
  | bindCall _ _ _ _ ih =>
    cases scope with
    | bind direct _ => exact False.elim direct
    | bindCall rest => exact ih rest

private theorem lowerNode_valid (K : Logic T L) (search : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (straight : Straight plan)
    (accepted : Build.Checked (lowerWith {} K search h edge p (.ret (.const .unit) []) live plan) out) :
    BodyValid K h p live plan out := by
  induction straight generalizing p live out with
  | done =>
    have result := accepted.1
    change Work.Outcome.accept (.ret (.const .unit) []) = Work.Outcome.accept out at result
    cases result
    exact .done
  | @ret o cs flow value =>
    simp only [lowerWith] at accepted
    obtain ⟨proofs,verified,continued⟩ := Build.stage_checked accepted
    have ran := continued.1
    obtain ⟨op,picked,ran⟩ := Build.stage_accept ran
    cases operand_same picked
    cases cs with
    | nil =>
      change Work.Outcome.accept (.ret o proofs) = Work.Outcome.accept out at ran
      cases ran
      exact .direct verified picked
    | cons c rest =>
      cases o with
      | const v =>
        change Build.Yields (Build.stage (Build.act _ (Stmt.ret (.const v) proofs))
          (fun ret => closeAt K p ret live (c::rest))) out at ran
        obtain ⟨tail,ret,clean⟩ := Build.stage_accept ran
        change Work.Outcome.accept (.ret (.const v) proofs) = Work.Outcome.accept tail at ret
        cases ret
        exact .ret verified (cleanup_valid K p _ clean)
      | param | offsetOf | fnAddr | staticAddr => cases picked
      | move place | copy place =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨saved,selection,ran⟩ := Build.stage_accept ran
        cases operand_same selection
        obtain ⟨tail,ret,ran⟩ := Build.stage_accept ran
        change Work.Outcome.accept (.ret _ proofs) = Work.Outcome.accept tail at ret
        cases ret
        obtain ⟨body,cleanup,done⟩ := Build.stage_accept ran
        cases done
        exact .saved verified picked (freshSlot_fresh _ _) (cleanup_valid K p _ cleanup)
  | @bind next x ty o _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨name,named,h⟩ := Build.stage_checked accepted
    cases name
    obtain ⟨op,picked,h⟩ := Build.stage_checked h
    cases operand_same picked.1
    obtain ⟨body,rest,done⟩ := Build.stage_checked h
    cases done.1
    exact .bind picked.1 (acceptedBind named.1) (ih rest)
  | prepare _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨body,rest,done⟩ := Build.stage_checked accepted
    exact .prepare (ih rest) done
  | @unpack next x _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨body,rest,done⟩ := Build.stage_checked accepted
    cases done.1
    exact .unpack (ih rest)
  | @call next c o _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨op,picked,h⟩ := Build.stage_checked accepted
    cases operand_same picked.1
    obtain ⟨body,rest,done⟩ := Build.stage_checked h
    cases done.1
    exact .call picked.1 (fun mem => freshSlot_fresh _ _ (List.mem_append_left _ mem)) (ih rest)
  | @bindCall next x ty c o _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨name,named,h⟩ := Build.stage_checked accepted
    cases name
    obtain ⟨result,resultFresh,h⟩ := Build.stage_checked h
    cases result
    obtain ⟨op,picked,h⟩ := Build.stage_checked h
    cases operand_same picked.1
    obtain ⟨rhs,rhsOk,h⟩ := Build.stage_checked h
    cases rhsOk.1
    obtain ⟨body,rest,done⟩ := Build.stage_checked h
    cases done.1
    exact .bindCall picked.1 (acceptedBind named.1) (acceptedBind resultFresh.1) (ih rest)
  | @result c o ty cs =>
    have ran := accepted.1
    simp only [lowerWith] at ran
    obtain ⟨value,picked,ran⟩ := Build.stage_accept ran
    cases operand_same picked
    obtain ⟨ret,retOk,ran⟩ := Build.stage_accept ran
    cases retOk
    obtain ⟨rest,cleaned,ran⟩ := Build.stage_accept ran
    obtain ⟨op,picked,ran⟩ := Build.stage_accept ran
    cases operand_same picked
    obtain ⟨rhs,rhsOk,ran⟩ := Build.stage_accept ran
    cases rhsOk
    cases ran
    exact .result picked (fun mem => freshSlot_fresh _ _ (List.mem_append_left _ mem))
      (cleanup_valid K p _ cleaned)
  | @elements next c x i j n _ ih =>
    simp only [lowerWith] at accepted
    obtain ⟨a,firstIndex,h⟩ := Build.stage_checked accepted
    obtain ⟨b,secondIndex,h⟩ := Build.stage_checked h
    obtain ⟨first,boundFirst,h⟩ := Build.stage_checked h
    obtain ⟨second,boundSecond,h⟩ := Build.stage_checked h
    obtain ⟨⟨leftIndex,rightIndex⟩,pair,h⟩ := Build.stage_checked h
    obtain ⟨distinct,apart,h⟩ := Build.stage_checked h
    obtain ⟨args,arguments,h⟩ := Build.stage_checked h
    cases arguments.1
    obtain ⟨proofs,proofsOk,h⟩ := Build.stage_checked h
    cases proofsOk.1
    obtain ⟨body,rest,h⟩ := Build.stage_checked h
    obtain ⟨wrapped,callOk,h⟩ := Build.stage_checked h
    cases callOk.1
    cases h.1
    exact .elements firstIndex.1 secondIndex.1 pair.1 (fill_valid boundFirst)
      (fill_valid boundSecond) (fill_valid apart)
      (fun mem => freshSlot_fresh _ _ (List.mem_append_left _ mem)) (ih rest)

theorem lower_valid (K : Logic T L) (search : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (straight : Straight plan)
    (accepted : Build.Checked (lower K search h edge "body" (.ret (.const .unit) []) plan) body) :
    Valid K h plan body :=
  lowerNode_valid K search h edge straight accepted

end LoweringStage
end Reference.Shared
