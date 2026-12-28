import Reference.Validity.ReportedUse
import Reference.Validity.ScopeSearch

/-! A well-typed call in an ordinary proof without an opening.
The highlighted occurrence is selected by ordinary proof diagnostics.
Only the declared facts and the unexpanded goal enter the proof
procedure. After failure, check whether opening exactly this call
can be suggested. The procedure need not inspect any body. -/
namespace Reference.Validity.OpaqueProof
open EquationPattern OpeningFault
open CheckedBody (Rules Declaration)

-- spec: logic.unfold.diagnostic
structure Obligation where
  site : Site
  arity : Nat
  args : Args arity
  context : Pattern 1
  present : InLeft 0 context
  facts : List Expr

-- spec: logic.unfold.diagnostic
def call (q : Obligation) := fill q.args (head q.arity q.site.decl.key)

-- spec: logic.unfold.diagnostic
def query (q : Obligation) : ScopeSearch.Query :=
  ⟨fill (fun _ => call q) q.context,q.facts⟩

-- spec: logic.unfold.diagnostic
theorem occurrence (q : Obligation) : readArg 0 q.context (query q).goal = call q :=
  recover _ _ (fun _ => call q) q.present

-- spec: logic.unfold.diagnostic
structure Failure where
  location : Nat
  callee : Nat
  application : Expr
  suggestOpening : Option Expr

-- spec: logic.unfold.diagnostic
def explain (p : Rules) (q : Obligation) : Failure :=
  ⟨q.site.location,q.site.decl.key,call q,
    if (OpeningAdvice.first p q.site OpeningAdvice.reasons).isNone then some (call q) else none⟩

-- spec: logic.unfold.diagnostic
theorem advice (p : Rules) (q : Obligation) (x : Expr) :
    (explain p q).suggestOpening = some x ↔ Authorized p q.site ∧ call q = x := by
  simp only [explain,Option.isNone_iff_eq_none,← OpeningAdvice.silent p q.site _ (.refl _)]
  cases OpeningAdvice.first p q.site OpeningAdvice.reasons <;> simp

variable {O : Type}

-- spec: logic.unfold.diagnostic
def attempt (p : Rules) (proof : Stage ScopeSearch.Query O Unit) (q : Obligation) :
    Except Failure O :=
  (proof.check (query q)).mapError fun _ => explain p q

-- spec: logic.unfold.diagnostic
theorem accepted (p : Rules) (proof : Stage ScopeSearch.Query O Unit) (q : Obligation) (o : O) :
    attempt p proof q = .ok o ↔ proof.valid (query q) o := by
  rw [attempt,← proof.accepts]
  cases proof.check (query q) <;> simp [Except.mapError]

-- spec: logic.unfold.diagnostic
theorem rejected (p : Rules) (proof : Stage ScopeSearch.Query O Unit) (q : Obligation)
    (d : Failure) :
    attempt p proof q = .error d ↔ proof.rejects (query q) () ∧ d = explain p q := by
  rw [attempt,← proof.errors]
  cases proof.check (query q) with
  | ok => simp [Except.mapError]
  | error e => cases e; simp [Except.mapError,eq_comm]

-- spec: logic.unfold.diagnostic
def stage (p : Rules) (proof : Stage ScopeSearch.Query O Unit) : Stage Obligation O Failure :=
  ⟨fun q => proof.valid (query q),fun q d => proof.rejects (query q) () ∧ d = explain p q,
    attempt p proof,accepted p proof,rejected p proof⟩

-- spec: logic.unfold.diagnostic
theorem opacity (p u : Rules) (proof : Stage ScopeSearch.Query O Unit)
    (q : Obligation) (form : CheckedBody.Form) (o : O) :
    let changed := {q with site := {q.site with decl := {q.site.decl with form := form}}}
    attempt p proof q = .ok o ↔ attempt u proof changed = .ok o := by
  simp only [accepted]
  rfl

-- spec: logic.unfold.diagnostic
theorem identifies (p : Rules) (proof : Stage ScopeSearch.Query O Unit) (q : Obligation)
    (d : Failure) (no : attempt p proof q = .error d) :
    d.location = q.site.location ∧ d.callee = q.site.decl.key ∧
    d.application = readArg 0 q.context (query q).goal ∧
    ∀ x, d.suggestOpening = some x ↔ Authorized p q.site ∧ d.application = x := by
  obtain ⟨_,rfl⟩ := (rejected ..).mp no
  exact ⟨rfl,rfl,(occurrence q).symm,advice p q⟩

end Reference.Validity.OpaqueProof
