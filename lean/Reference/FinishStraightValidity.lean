import Reference.FinishSource
import Reference.FinishValidity

/-! The first straight-line validity judgments. The relations consume a
candidate tree, plan or Core body. They do not compare against a runner's
choice of local names or return temporary. -/
namespace Reference.Shared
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
variable [DecidableEq T] [DecidableEq L]

/-- The candidate chooses binders. The operand, edit and cleanup commitments
are the results of the source sites, including their registered checks. -/
inductive BodyValid (K : Logic T L) (rules : SourceRules T L) (w : World) :
    String → Bindings → Context T L → Tree → Plan T L → Prop
  | finish : BodyValid K rules w p names s .done .done
  | ret : Build.Yields (select K rules w s p (a.rename (TypingCandidate.name names))) v →
      Build.Yields (exits rules w p v.after) cs →
      out = v.wrap (.ret v.op cs) →
      BodyValid K rules w p names s (.ret a) out
  | implicitUnit : Build.Yields (select K rules w s p .unit) v →
      Build.Yields (exits rules w p s.flow) cs →
      BodyValid K rules w p names s .implicitReturn (.ret v.op cs)
  | bind : Build.Yields (select K rules w s p (a.rename (TypingCandidate.name names))) v →
      Build.Yields (bindName rules w {s with flow := v.after} p y) () →
      BodyValid K rules w (p ++ ".next") ((x,y)::names)
        ({s with flow := v.after.addLocal y {ty := v.ty, content := .whole v.value}}) next plan →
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
        {s with flow := c.after, writes := TypingCandidate.name names x::s.writes} next plan →
      BodyValid K rules w p names s (.elements f x i j next)
        (.elements c (TypingCandidate.name names x) (TypingCandidate.name names i)
          (TypingCandidate.name names j) n plan)

def ValidWith (K : Logic T L) (rules : SourceRules T L) (p : Input) (plan : Plan T L) : Prop :=
  BodyValid K rules p.world "body" (p.header.params.map fun (x,_,_) => (x,x))
    {flow := initial K p.header} p.body plan

def Valid (K : Logic T L) (p : Input) (plan : Plan T L) : Prop :=
  ValidWith K (sourceRules K) p plan

def Direct : Atom → Prop
  | .applied .. => False
  | _ => True

/-- The straight-line fragment can select values, perform cleanup, and
call functions by value or with separate indexed mutable arguments. -/
inductive Straight : Tree → Prop
  | done : Straight .done
  | implicitUnit : Straight .implicitReturn
  | ret : Direct a → Straight (.ret a)
  | bind : Direct a → Straight next → Straight (.bind x a next)
  | call : Straight next → Straight (.call f x next)
  | result : Straight (.ret (.applied f x))
  | bindCall : Straight next → Straight (.bind x (.applied f arg) next)
  | elements : Straight next → Straight (.elements f x i j next)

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

private theorem renameIdentity (h : IdentityBindings names) (a : Atom) :
    a.rename (TypingCandidate.name names) = a := by
  induction a <;> simp_all [Atom.rename,identityName h]

private theorem straightNode (K : Logic T L) (rules : SourceRules T L) (w : World)
    (header : Header) (straight : Straight tree) (namesOk : IdentityBindings names)
    (accepted : Build.Yields (tree.fold (sourceNode K rules w header) p s) (plan,output)) :
    BodyValid K rules w p names s tree plan := by
  induction straight generalizing names p s plan output with
  | done =>
    change Work.Outcome.accept (Plan.done,s) = Work.Outcome.accept (plan,output) at accepted
    cases accepted
    exact .finish
  | implicitUnit =>
    simp only [Tree.fold,sourceNode] at accepted
    obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
    obtain ⟨cs,cleanup,h⟩ := Build.stage_accept h
    change Work.Outcome.accept (Plan.ret v.op cs,s) = Work.Outcome.accept (plan,output) at h
    cases h
    exact .implicitUnit picked cleanup
  | @ret a direct =>
    cases a <;> cases direct <;> simp only [Tree.fold,sourceNode] at accepted
    all_goals
      obtain ⟨v,picked,h⟩ := Build.stage_accept accepted
      obtain ⟨cs,cleanup,h⟩ := Build.stage_accept h
      change Work.Outcome.accept (v.wrap (.ret v.op cs),_) = Work.Outcome.accept (plan,output) at h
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
      apply BodyValid.bind _ named (ih (.cons namesOk) continued)
      rw [renameIdentity namesOk]
      exact picked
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
  | @elements next f x i j _ ih =>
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
    (straight : Straight p.body)
    (accepted : Build.Yields (source K rules p) plan) : ValidWith K rules p plan := by
  unfold source at accepted
  obtain ⟨⟨candidate,output⟩,body,h⟩ := Build.stage_accept accepted
  change Work.Outcome.accept candidate = Work.Outcome.accept plan at h
  cases h
  exact straightNode K rules p.world p.header straight (parameterBindings p.header.params) body

end SourceStage

namespace LoweringStage

def unitCall (f x : String) (args : List (Arg T L)) (rest : Stmt T L) : Stmt T L :=
  .var x (.tuple []) (.assign (.loc x) (.call {callee := .fn f} args [] [] []) (.endE x rest))

inductive CleanupValid : List String → List (Cleanup T L) → Stmt T L → Stmt T L → Prop
  | done : CleanupValid live [] rest rest
  | drop : name ∉ live → CleanupValid live cs rest tail →
      CleanupValid live (.drop ⟨.loc x,[]⟩ c::cs) rest
        (unitCall c.target name [.val (.move (.loc x))] tail)
  | endLocal : CleanupValid (live.filter (· != x)) cs rest tail →
      CleanupValid live (.endLocal x::cs) rest (.endE x tail)

def savedOperand (name : String) : Operand T L → Operand T L
  | .move _ => .move (.loc name)
  | _ => .copy (.loc name)

inductive BodyValid (h : Header) : List String → Plan T L → Stmt T L → Prop
  | ret : CleanupValid live cs (.ret (.const v) []) body →
      BodyValid h live (.ret (.const v) cs) body
  | direct : BodyValid h live (.ret o []) (.ret o [])
  | saved : name ∉ live → CleanupValid (name::live) cs (.ret (savedOperand name o) []) rest →
      BodyValid h live (.ret o cs) (.var name h.result.core (.assign (.loc name) (.use o) rest))
  | bind : x ∉ live → BodyValid h (x::live) next rest →
      BodyValid h live (.bind x ty o next) (.var x ty (.assign (.loc x) (.use o) rest))
  | call : name ∉ live → BodyValid h live next rest →
      BodyValid h live (.call c o next) (unitCall c.target name [.val o] rest)

/-- The straight-line plan lowers to the candidate with fresh local
binders and the plan's cleanup order. The Core judgment checks the
candidate's types and logic. -/
def Valid (h : Header) (plan : Plan T L) (body : Stmt T L) : Prop :=
  let live := h.params.map Prod.fst ++ h.needs.zipIdx.map (fun (_,i) => "$h" ++ toString i)
  BodyValid h live plan body

end LoweringStage
end Reference.Shared
