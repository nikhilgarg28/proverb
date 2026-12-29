import Reference.Validity.CopyBound
import Reference.Validity.CopyDepth

/-! Coherence between Copy and Discard on abstract parameters. Program
admission checks named lists of binders before it checks function bodies. -/
namespace Reference.Validity.CopyParameters
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev Headers := List (String × List Kernel.TyParam)

-- spec: types.class.copy core.ctx.own.cell
def Compatible (ps : List Kernel.TyParam) : Prop :=
  ∀ q ∈ ps, q.copy = true → q.maybeLinear = false

/-- The first incompatible declaration, retaining its name even when
unrelated headers or several incompatible parameters precede later ones. -/
-- spec: types.class.copy core.ctx.own.cell
inductive First (name : String) : Headers → Prop where
  | here : ¬ Compatible ps → First name ((name, ps) :: ds)
  | later : Compatible ps → First name ds → First name ((n, ps) :: ds)

-- spec: types.class.copy core.ctx.own.cell
theorem compatible (ps : List Kernel.TyParam) :
    ps.any (fun q => q.copy && q.maybeLinear) = false ↔ Compatible ps := by
  simp [Compatible, List.any_eq_false, Bool.and_eq_true]

-- spec: types.class.copy core.ctx.own.cell
theorem accepts (ds : Headers) :
    checkCopyParameters ds = .ok () ↔ ∀ d ∈ ds, Compatible d.2 := by
  induction ds with
  | nil => simp [checkCopyParameters]; rfl
  | cons d ds ih =>
    obtain ⟨name, ps⟩ := d
    cases hit : ps.any (fun q => q.copy && q.maybeLinear) with
    | false => simp [checkCopyParameters, hit, (compatible ps).mp hit, ih]
    | true =>
      have bad : ¬ Compatible ps := fun h => by simpa [hit] using (compatible ps).mpr h
      simp [checkCopyParameters, hit, bad]

-- spec: types.class.copy core.ctx.own.cell
theorem errors (ds : Headers) (label : String × String) :
    (checkCopyParameters ds).mapError (fun e => (e.decl, e.rule)) = .error label ↔
      First label.1 ds ∧ label.2 = "core.check.copy" := by
  induction ds with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | cons d ds ih =>
    obtain ⟨name, ps⟩ := d
    cases hit : ps.any (fun q => q.copy && q.maybeLinear) with
    | false =>
      have good := (compatible ps).mp hit
      simp only [checkCopyParameters, hit, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨tail, code⟩; exact ⟨.later good tail, code⟩
      · rintro ⟨first, code⟩
        cases first with
        | here bad => exact (bad good).elim
        | later _ tail => exact ⟨tail, code⟩
    | true =>
      have bad : ¬ Compatible ps := fun h => by simpa [hit] using (compatible ps).mpr h
      simp only [checkCopyParameters, hit, ↓reduceIte]
      change Except.error (α := Unit) (name, "core.check.copy") = .error label ↔ _
      constructor
      · intro h; cases h; exact ⟨.here bad, rfl⟩
      · rintro ⟨first, code⟩
        cases first with
        | here => exact congrArg Except.error (Prod.ext rfl code.symm)
        | later good _ => exact (bad good).elim

-- spec: types.class.copy core.ctx.own.cell
def stage : Stage Headers Unit (String × String) where
  valid ds _ := ∀ d ∈ ds, Compatible d.2
  rejects ds label := First label.1 ds ∧ label.2 = "core.check.copy"
  check ds := (checkCopyParameters ds).mapError fun e => (e.decl, e.rule)
  accepts ds _ := by simpa only [observed_ok] using accepts ds
  errors := errors

/-- Every admitted declaration supplies a scope in which Copy entails
both plain and Discard for every parameter, even with shadowing names. -/
-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem in_scope (P : Program) (x : String) (ok : Compatible P.scope) :
    isCopy P (.param x) = true →
      isPlain P (.param x) = true ∧ isDiscardF P 64 (.param x) = true := by
  intro copy
  have bound := (CopyBound.lookup x P.scope).mpr ((CopyBound.parameter P x).mp copy)
  unfold isPlain
  rw [isPlainF, isDiscardF]
  simp only [structuralClass, normTy, normalizeTypeShape]
  cases found : P.scope.find? (·.name == x) with
  | none => simp [found] at bound
  | some q =>
    simp [found] at bound
    exact ⟨bound, by simp [ok q (List.mem_of_find?_eq_some found) bound]⟩

-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem admitted (P : Program) (ds : Headers) (name x : String) (member : (name, P.scope) ∈ ds)
    (ok : checkCopyParameters ds = .ok ()) :
    isCopy P (.param x) = true →
      isPlain P (.param x) = true ∧ isDiscardF P 64 (.param x) = true :=
  in_scope P x ((accepts ds).mp ok _ member)

-- spec: types.class.copy core.ctx.own.cell
theorem declarations (P : Program) :
    checkCopyParameters P.copyParameterLists = .ok () ↔
      (∀ d ∈ P.structs, Compatible d.typeParams) ∧
      (∀ d ∈ P.enums, Compatible d.typeParams) ∧
      (∀ f ∈ P.fns, Compatible f.2.typeParams) ∧
      (∀ f ∈ P.erasedFns, Compatible f.2.1.typeParams) := by
  simp only [accepts, Program.copyParameterLists, Program.sigs, List.forall_mem_append,
    List.forall_mem_map, and_assoc]

/-- An accepted Core program has a prepared environment with compatible
headers; each parameter class query is evaluated in that very environment. -/
-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem checked_program (P : Program) (ok : P.check = .ok ()) :
    ∃ Q, P.checkHeaders = .ok Q ∧ Q.checkDefinitions = .ok () ∧
      ∀ d ∈ Q.copyParameterLists, Compatible d.2 ∧
        ∀ x, isCopy {Q with scope := d.2} (.param x) = true →
          isPlain {Q with scope := d.2} (.param x) = true ∧
          isDiscardF {Q with scope := d.2} 64 (.param x) = true := by
  unfold Program.check at ok
  cases ready : P.checkHeaders with
  | error e => simp [ready, Bind.bind, Except.bind] at ok
  | ok Q =>
    cases guard : checkCopyParameters Q.copyParameterLists with
    | error e => simp [ready, guard, Bind.bind, Except.bind] at ok
    | ok u =>
      have accepted := (accepts Q.copyParameterLists).mp guard
      refine ⟨Q, rfl, ?_, fun d member => ⟨accepted d member, fun x => ?_⟩⟩
      · simpa [ready, guard, Bind.bind, Except.bind] using ok
      · exact in_scope {Q with scope := d.2} x (accepted d member)

-- spec: types.class.copy core.ctx.own.cell
theorem snapshots (P : Program) : P.withSnapshots.copyParameterLists = P.copyParameterLists := by
  unfold Program.withSnapshots
  split <;> rfl

-- spec: types.class.copy core.ctx.own.cell
theorem prepared {P Q : Program} (ready : P.prepareTypes = .ok Q) :
    Q.copyParameterLists = P.copyParameterLists := by
  unfold Program.prepareTypes at ready
  cases defs : P.snapshotDefinitions with
  | error e => simp [defs, Bind.bind, Except.bind] at ready
  | ok ds =>
    have eq : ({P with definitions := ds} : Program).withSnapshots = Q := by
      simpa [defs, Bind.bind, Except.bind, Pure.pure, Except.pure] using ready
    rw [← eq]
    exact snapshots _

-- spec: types.class.copy core.ctx.own.cell
theorem headers {P Q : Program} (ready : P.checkHeaders = .ok Q) :
    Q.copyParameterLists = P.copyParameterLists := by
  unfold Program.checkHeaders at ready
  cases names : P.checkNamesAndConstants with
  | error e => simp [names, Bind.bind, Except.bind] at ready
  | ok u =>
    cases env : P.prepareTypes with
    | error e => simp [names, env, Bind.bind, Except.bind] at ready
    | ok R =>
      cases data : R.checkDataDeclarations with
      | error e => simp [names, env, data, Bind.bind, Except.bind] at ready
      | ok u =>
        have eq : R = Q := by
          simpa [names, env, data, Bind.bind, Except.bind, Pure.pure, Except.pure] using ready
        exact eq ▸ prepared env

/-- An incompatible binder in an original program header precludes
acceptance. An earlier check may select a different diagnostic. -/
-- spec: types.class.copy core.ctx.own.cell
theorem conflict_rejects (P : Program) {name ps} (member : (name, ps) ∈ P.copyParameterLists)
    (bad : ¬ Compatible ps) : ∃ e, P.check = .error e := by
  cases result : P.check with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    obtain ⟨Q, ready, _, classes⟩ := checked_program P result
    exact (bad (classes (name, ps) (by rwa [headers ready])).1).elim

-- spec: types.class.copy core.ctx.own.cell
theorem singleton (copy linear : Bool) :
    checkCopyParameters [("decl", [{name := "T", copy, maybeLinear := linear}])] = .ok () ↔
      copy = false ∨ linear = false := by
  cases copy <;> cases linear <;> simp [accepts, Compatible]

/-- Every leaf has a direct scalar, pointer or parameter rule. The domain
allows unbounded parameters, including ones that cause a negative answer. -/
-- spec: types.class.copy.param core.ctx.own.cell
def Supported (t : Ty) : Prop :=
  ∀ u ∈ CopyDepth.leaves t, CopyDepth.Atomic u ∨ ∃ x, u = .param x

-- spec: types.class.copy.param core.ctx.own.cell
def Copies (ps : List Kernel.TyParam) (t : Ty) : Prop :=
  ∀ u ∈ CopyDepth.leaves t, CopyDepth.Atomic u ∨ ∃ x, u = .param x ∧ CopyBound.Bound x ps

-- spec: types.class.copy.param core.ctx.own.cell
theorem aggregate (P : Program) (t : Ty) (domain : Supported t) :
    isCopy P t = true ↔ Copies P.scope t := by
  rw [CopyDepth.copy]
  constructor
  · intro all u member
    rcases domain u member with scalar | ⟨x, rfl⟩
    · exact .inl scalar
    · exact .inr ⟨x, rfl, (CopyBound.parameter P x).mp (all _ member)⟩
  · intro copies u member
    rcases copies u member with scalar | ⟨x, rfl, bound⟩
    · exact (CopyDepth.atomic P scalar).1
    · exact (CopyBound.parameter P x).mpr bound

-- spec: types.class.copy.param core.ctx.own.cell
def aggregateStage (P : Program) : Stage {t : Ty // Supported t} Bool Empty where
  valid t b := b = true ↔ Copies P.scope t.val
  rejects _ e := nomatch e
  check t := .ok (isCopy P t.val)
  accepts t b := by
    simp only [Except.ok.injEq, ← aggregate P t.val t.property]
    exact Bool.eq_iff_iff.trans ⟨Iff.symm, Iff.symm⟩
  errors _ e := nomatch e

/-- Apply the proofs for the named header, its parameters and structural
types together. The original program may use ordinary or erased functions;
the type may contain any number of copies of different parameters. -/
-- spec: types.class.copy types.class.copy.param core.ctx.own.cell
theorem checked_aggregate (P : Program) (ok : P.check = .ok ()) (name : String)
    (ps : List Kernel.TyParam) (member : (name, ps) ∈ P.copyParameterLists)
    (t : Ty) (domain : Supported t) :
    let Q := {P with scope := ps}
    (isCopy Q t = true ↔ Copies ps t) ∧
    (Copies ps t → isPlain Q t = true ∧ isDiscardF Q 64 t = true) := by
  intro Q
  obtain ⟨R, ready, _, scope⟩ := checked_program P ok
  have clean := (scope (name, ps) (by rwa [headers ready])).1
  refine ⟨aggregate Q t domain, fun copies => ?_⟩
  have leaf (u) (m : u ∈ CopyDepth.leaves t) : isPlain Q u = true ∧ isDiscardF Q 64 u = true := by
    rcases copies u m with scalar | ⟨x, rfl, bound⟩
    · exact (CopyDepth.atomic Q scalar).2
    · exact in_scope Q x clean ((CopyBound.parameter Q x).mpr bound)
  exact ⟨(CopyDepth.plain Q t).mpr (fun u m => (leaf u m).1),
    (CopyDepth.discard Q t 63).mpr (fun u m => (leaf u m).2)⟩

end Reference.Validity.CopyParameters
