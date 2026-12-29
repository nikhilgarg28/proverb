import Reference.Validity.JoinFrame

/-! Logical parameter types in an ordered signature can mention
ambient names, the fresh content binders and preceding arguments.
Indices are absolute within each of the two new vectors. -/
namespace Reference.Validity.JoinSubstitute
open VersionRead JoinFrame

-- spec: core.check.join core.check.loop
inductive Name where
  | outer (i : Nat)
  | content (i : Nat)
  | arg (i : Nat)
  deriving DecidableEq

-- spec: core.check.join core.check.loop
abbrev Template := Tree Name

-- spec: core.check.join core.check.loop
structure Env where
  contents : List Term
  earlier : List Term

-- spec: core.check.join core.check.loop
def push (env : Env) (v : Term) : Env :=
  {env with earlier := env.earlier ++ [v]}

-- spec: core.check.join core.check.loop
def lookup (env : Env) : Name → Option Term
  | .outer i => some (.ref i)
  | .content i => env.contents[i]?
  | .arg i => env.earlier[i]?

-- spec: core.check.join core.check.loop
inductive Reads (env : Env) : Template → Term → Prop where
  | rigid : Reads env (.rigid i) (.rigid i)
  | outer : Reads env (.ref (.outer i)) (.ref i)
  | content : env.contents[i]? = some t → Reads env (.ref (.content i)) t
  | earlier : env.earlier[i]? = some t → Reads env (.ref (.arg i)) t
  | app : Reads env a x → Reads env b y → Reads env (.app a b) (.app x y)

-- spec: core.check.join core.check.loop
def instantiate (env : Env) : Template → Option Term
  | .rigid i => some (.rigid i)
  | .ref r => lookup env r
  | .app f x => do return .app (← instantiate env f) (← instantiate env x)

-- spec: core.check.join core.check.loop
theorem instantiated (env : Env) (t : Template) (v : Term) :
    instantiate env t = some v ↔ Reads env t v := by
  constructor
  · induction t generalizing v with
    | rigid => intro eq; cases eq; exact .rigid
    | ref r =>
      cases r with
      | outer => intro eq; cases eq; exact .outer
      | content => exact Reads.content
      | arg => exact Reads.earlier
    | app l r il ir =>
      rw [instantiate]
      cases a : instantiate env l <;> cases b : instantiate env r <;>
        intro h <;> cases h
      exact .app (il _ a) (ir _ b)
  · intro h; induction h with
    | rigid | outer => rfl
    | content eq | earlier eq => exact eq
    | app _ _ ih jh => rw [instantiate,ih,jh]; rfl

-- spec: core.check.join core.check.loop
def Scoped (env : Env) (t : Template) :=
  ∀ r ∈ refs t, ∃ v, lookup env r = some v

-- spec: core.check.join core.check.loop
theorem scope (env : Env) (t : Template) :
    (∃ v, Reads env t v) ↔ Scoped env t := by
  induction t with
  | rigid i => exact ⟨fun _ => by simp [Scoped,refs],fun _ => ⟨_,.rigid⟩⟩
  | ref r => simp only [← instantiated,instantiate,Scoped,refs,List.forall_mem_singleton]
  | app a b ih jh =>
    unfold Scoped at *
    rw [refs,List.forall_mem_append,← ih,← jh]
    constructor
    · rintro ⟨_,h⟩; cases h with
      | app l r => exact ⟨⟨_,l⟩,_,r⟩
    · rintro ⟨⟨_,l⟩,_,r⟩; exact ⟨_,.app l r⟩

-- spec: core.check.join core.check.loop
theorem sound_position (ok : Reads env t v) (m : Name.arg i ∈ refs t) :
    i < env.earlier.length := by
  obtain ⟨w,existsAt⟩ := (scope ..).mp ⟨v,ok⟩ _ m
  obtain ⟨lt,_⟩ := (List.getElem?_eq_some_iff.mp (show env.earlier[i]? = some w from existsAt))
  exact lt

end Reference.Validity.JoinSubstitute
