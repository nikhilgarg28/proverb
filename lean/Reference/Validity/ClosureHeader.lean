import Reference.Validity.ClosureBinders

/-! Join the local parse choice to binder resolution. Only the generic
closure route is checked here. All other syntax is returned to its own
grammar. The name identity indexes the optional bound annotation. -/
namespace Reference.Validity.ClosureHeader
open ClosureBinders ClosurePrefix
open EquationPattern (Expr)

-- spec: fn.closure.generics
abbrev Annotations := Nat → Option (List Expr)

-- spec: fn.closure.generics
def writtenNames (a : Annotations) (ns : List Nat) : List Written :=
  ns.map (fun n => ⟨n,a n⟩)

-- spec: fn.closure.generics
inductive Result where
  | qualified
  | generic (captures : List Nat) (bindings : List Binding) (params : List Nat)
  | fallback

-- spec: fn.closure.generics
inductive Interprets (a : Annotations) (t : Target) : Route → Result → Prop where
  | qualified : Interprets a t .qualified .qualified
  | fallback : Interprets a t .fallback .fallback
  | generic : Binds t (writtenNames a ns) bs →
      Interprets a t (.closure cs ns ps) (.generic cs bs ps)

-- spec: fn.closure.generics
def resolve (a : Annotations) (t : Target) : Route → Except Unit Result
  | .qualified => .ok .qualified
  | .fallback => .ok .fallback
  | .closure cs ns ps =>
    (ClosureBinders.bind t (writtenNames a ns)).map (fun bs => .generic cs bs ps)

-- spec: fn.closure.generics
theorem resolved (a : Annotations) (t : Target) (r : Route) (y : Result) :
    resolve a t r = .ok y ↔ Interprets a t r y := by
  constructor
  · cases r with
    | qualified | fallback => intro h; cases h; constructor
    | closure cs ns ps =>
      rw [resolve]
      cases e : ClosureBinders.bind _ _ <;> intro h <;> cases h
      exact .generic ((bound ..).mp e)
  · intro h; cases h with
    | qualified | fallback => rfl
    | generic b => rw [resolve,(bound ..).mpr b]; rfl

-- spec: fn.closure.generics
def stage (a : Annotations) (t : Target) :=
  Stage.ofDecision (resolve a t) (Interprets a t) (resolved a t)

-- spec: fn.closure.generics
def pipeline (a : Annotations) (t : Target) := ClosurePrefix.stage.thenDo (stage a t)

-- spec: fn.closure.generics
theorem recognized (a : Annotations) (t : Target) (x : Input)
    (cs : List Nat) (bs : List Binding) (ps : List Nat) :
    (pipeline a t).check x = .ok (.generic cs bs ps) ↔
      ∃ ns fs, x.start = .brackets cs ∧ x.tail = .complete ns ps ∧
        t = .trait fs ∧ Aligned fs (writtenNames a ns) bs := by
  rw [Stage.accepts]
  change (∃ r, Reads x r ∧ Interprets a t r (.generic cs bs ps)) ↔ _
  constructor
  · rintro ⟨r,p,b⟩
    cases b with
    | generic e =>
      cases e with
      | method h => exact ⟨_,_,(written p).1,(written p).2,rfl,h⟩
  · cases x
    rintro ⟨ns,fs,rfl,rfl,rfl,h⟩; exact ⟨_,.generic,.generic (.method h)⟩

-- spec: fn.closure.generics fn.closure.needs.about
theorem scope (ok : (pipeline a t).check x = .ok (.generic cs bs ps))
    (s : ClosureMentions.Scope) (site : Site) :
    ∃ ns, x.tail = .complete ns ps ∧ (extend s bs site).generics = ns ++ s.generics ∧
      (extend s bs site).keys = s.keys := by
  obtain ⟨ns,_,_,tail,_,h⟩ := (recognized ..).mp ok
  exact ⟨ns,tail,by simp [extend,(order h).1,writtenNames,Function.comp_def],rfl⟩

end Reference.Validity.ClosureHeader
