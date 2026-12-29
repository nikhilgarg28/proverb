import Reference.Validity.JoinArguments

/-! A jump observes a single current store. All content variables
are bound before any logical argument is checked. A missing content
is an error, including when no argument mentions that binder. -/
namespace Reference.Validity.JoinJump
open VersionPath JoinFrame JoinSubstitute JoinArguments

-- spec: core.check.join core.check.loop
structure Signature where
  listed : List Place
  parameters : List Template

-- spec: core.check.join core.check.loop
structure Frame where
  before : Store
  fields : List Place

-- spec: core.check.join core.check.loop
structure Jump (S : Type) where
  now : Store
  args : List Term
  context : S

-- spec: core.check.join core.check.loop
def read (σ : Store) (p : Place) : Except Unit Term :=
  match σ.contents p with
  | none => .error ()
  | some t => .ok t

-- spec: core.check.join core.check.loop
theorem whole (σ : Store) (p : Place) (t : Term) :
    read σ p = .ok t ↔ σ.contents p = some t := by
  rw [read]
  cases σ.contents p <;> simp

-- spec: core.check.join core.check.loop
def Current (σ : Store) (xs : List Place) (vs : List Term) :=
  Each (fun p t => σ.contents p = some t) xs vs

-- spec: core.check.join core.check.loop
theorem current (σ : Store) (xs : List Place) (vs : List Term) :
    xs.mapM (read σ) = Except.ok vs ↔ Current σ xs vs :=
  traverse _ _ xs (fun p _ => whole σ p) vs

-- spec: core.check.join core.check.loop
theorem present (h : Current σ xs vs) {i : Nat} (m : xs[i]? = some p) :
    ∃ v, vs[i]? = some v ∧ σ.contents p = some v := by
  induction h generalizing i with
  | nil => simp at m
  | cons head _ ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at m
      cases m; exact ⟨_,rfl,head⟩
    | succ => simpa only [List.getElem?_cons_succ] using ih (by simpa using m)

variable {S : Type} (check : Checker S) (frame : Frame) (sig : Signature)

-- spec: core.check.join core.check.loop
def jump (j : Jump S) : Except Unit (List Term × S) :=
  if agrees frame.fields sig.listed frame.before j.now then do
    let vs ← sig.listed.mapM (read j.now)
    let dst ← JoinArguments.pass check ⟨vs,[]⟩ sig.parameters j.args j.context
    return (vs,dst)
  else .error ()

-- spec: core.check.join core.check.loop
def Admits (j : Jump S) (out : List Term × S) :=
  Agrees frame.fields sig.listed frame.before j.now ∧
  Current j.now sig.listed out.1 ∧
  Passes check ⟨out.1,[]⟩ sig.parameters j.args j.context out.2

-- spec: core.check.join core.check.loop
theorem admitted (j : Jump S) (out : List Term × S) :
    jump check frame sig j = .ok out ↔ Admits check frame sig j out := by
  simp only [jump,guard_success,agreed,bind_ok,current,passed,pure,Except.pure,
    Except.ok.injEq,Admits]
  constructor
  · rintro ⟨a,vs,b,s,c,rfl⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨a,_,b,_,c,rfl⟩

-- spec: core.check.join core.check.loop
def stage : Stage (Jump S) (List Term × S) Unit :=
  Stage.ofDecision (jump check frame sig) (Admits check frame sig) (admitted check frame sig)

-- spec: core.check.join core.check.loop
theorem checked_at (ok : Admits check frame sig j out) {i : Nat} (m : sig.parameters[i]? = some t) :
    ∃ ty x a b, j.args[i]? = some x ∧
      Reads ⟨out.1,j.args.take i⟩ t ty ∧ (check ty x).valid a b :=
  JoinArguments.at_index check ok.2.2 m

-- spec: core.check.join core.check.loop
theorem unavailable {i : Nat} (j : Jump S) (m : sig.listed[i]? = some p)
    (missing : j.now.contents p = none) : jump check frame sig j = .error () := by
  cases h : jump check frame sig j with
  | error e => cases e; rfl
  | ok out =>
    obtain ⟨_,_,a⟩ := present ((admitted ..).mp h).2.1 m
    rw [missing] at a; cases a

-- spec: core.check.join core.check.loop
theorem preserved (ok : Admits check frame sig j out) (h : p ∈ frame.fields)
    (unwritten : Frontier sig.listed p) :
    j.now.contents p = frame.before.contents p := ok.1.2 p h unwritten

end Reference.Validity.JoinJump
