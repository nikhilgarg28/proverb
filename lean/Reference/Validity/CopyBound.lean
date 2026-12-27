import Reference.Validity.Copy

/-! Reading the Copy bound of an abstract parameter, then using the value
by copy any finite number of times. The kernel normalizer is a separate
premise so a concrete substitution cannot silently justify the bound. -/
namespace Reference.Validity.CopyBound
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
inductive Bound (x : String) : List Kernel.TyParam → Prop where
  | here : q.name = x → q.copy = true → Bound x (q :: qs)
  | later : q.name ≠ x → Bound x qs → Bound x (q :: qs)

-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
theorem lookup (x : String) (qs : List Kernel.TyParam) :
    (qs.find? (·.name == x)).any (·.copy) = true ↔ Bound x qs := by
  induction qs with
  | nil => exact ⟨by simp, fun h => nomatch h⟩
  | cons q qs ih =>
    by_cases same : q.name = x
    · simp only [List.find?_cons, same, beq_self_eq_true, Option.any_some]
      exact ⟨.here same, fun h => by cases h with
        | here _ copy => exact copy
        | later diff _ => contradiction⟩
    · have no : (q.name == x) = false := by simp [same]
      simp only [List.find?_cons, no, ih]
      exact ⟨.later same, fun h => by cases h with
        | here eq _ => contradiction
        | later _ rest => exact rest⟩

-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
theorem abstract (P : Program) (T : Ty) {x : String} (normal : normTy P T = .param x) :
    isCopy P T = true ↔ Bound x P.scope := by
  unfold isCopy
  have leaf (f : Ty → Bool) : structuralClass f T = f T := by
    cases T <;> simp_all [structuralClass, normTy, normalizeTypeShape]
  rw [isCopyF, leaf, normal]
  exact lookup x P.scope

-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
theorem parameter (P : Program) (x : String) : isCopy P (.param x) = true ↔ Bound x P.scope :=
  abstract P _ (by simp [normTy, normalizeTypeShape])

-- spec: types.param.copy types.class.copy.param
theorem independent (P Q : Program) (x : String) (same : P.scope = Q.scope) :
    isCopy P (.param x) = isCopy Q (.param x) := by
  apply Bool.eq_iff_iff.mpr
  rw [parameter, parameter, same]

/-- Once a type parameter is declared, appending parameters for scopes
opened in the body cannot replace its declared Copy evidence. -/
-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
theorem declared_first (x : String) (ps tail : List Kernel.TyParam)
    (declared : ∃ q ∈ ps, q.name = x) : Bound x (ps ++ tail) ↔ Bound x ps := by
  rw [← lookup, ← lookup, List.find?_append]
  have present : (ps.find? (·.name == x)).isSome := by
    simpa only [List.find?_isSome, beq_iff_eq] using declared
  cases found : ps.find? (·.name == x) with
  | none => simp [found] at present
  | some => rfl

/-- The checker for the actual function body uses the declared binders
first. For their Copy decisions the caller's program, its initial scope
and every scope opened by this particular body are irrelevant. -/
-- spec: types.param.copy types.class.copy.param core.ctx.own.cell
theorem function_scope (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) :
    ∃ Q, Kernel.checkFn P sig body = Proverb.CoreSpec.checkFn (logic Q) (decls Q) (oracle Q) sig body ∧
      (∀ x, isCopy Q (.param x) = true ↔ Bound x (sig.typeParams ++ body.openedScope (logic P))) ∧
      ∀ x, (∃ q ∈ sig.typeParams, q.name = x) → (isCopy Q (.param x) = true ↔ Bound x sig.typeParams) := by
  let Q := {P with scope := sig.typeParams ++ body.openedScope (logic P)}
  refine ⟨Q, rfl, parameter Q, fun x declared => ?_⟩
  exact (parameter Q x).trans (declared_first x sig.typeParams _ declared)

/-- A class query returns either Boolean answer. The negative answer
has a meaning even when the query itself succeeds. -/
-- spec: types.param.copy types.class.copy.param
def stage (P : Program) : Stage String Bool Empty where
  valid x b := b = true ↔ Bound x P.scope
  rejects _ e := nomatch e
  check x := .ok (isCopy P (.param x))
  accepts x b := by
    simp only [Except.ok.injEq]
    rw [← parameter P x]
    exact Bool.eq_iff_iff.trans ⟨Iff.symm, Iff.symm⟩
  errors _ e := nomatch e

-- spec: types.param.copy core.check.copy core.check.hold
theorem local_copy (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T : Ty} {a t} (found : S.lookup name = some ⟨T, a, .whole t⟩)
    {x : String} (normal : normTy P T = .param x) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc name)) = .ok ((T,t,S),g) ↔
      Bound x P.scope ∧ T.unsized = false ∧ S.canRead (logic P) ⟨.loc name, []⟩ := by
  rw [Copy.kernel, abstract P T normal]
  simp only [true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨rp, ok, read⟩
    rw [place, found] at ok
    cases ok
    exact read
  · intro read
    exact ⟨_, by rw [place, found]; rfl, read⟩

-- spec: types.param.copy types.class.copy core.check.copy core.syntax.statements
theorem repeat_reads (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T : Ty} {a t} (found : S.lookup name = some ⟨T, a, .whole t⟩)
    (sized : T.unsized = false) (read : S.canRead (logic P) ⟨.loc name, []⟩)
    (copy : isCopy P T = true) (n : Nat) :
    Operands.many (logic P) (decls P) (oracle P) S g (List.replicate n (.copy (.loc name))) =
      .ok ((List.replicate n T, List.replicate n t, S), g) := by
  have once := (Copy.kernel P S (.loc name) T t S g g).mpr
    ⟨rfl, copy, sized, _, by rw [place, found]; rfl, read⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, Operands.cons, once, Bind.bind, Except.bind, ih]
    rfl

-- spec: types.param.copy core.check.copy
theorem no_bound (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name x : String)
    {a t} (found : S.lookup name = some ⟨.param x, a, .whole t⟩) (absent : ¬ Bound x P.scope) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc name)) = .error "core.check.copy" := by
  have missing : (oracle P).copy (.param x) = false :=
    Bool.eq_false_iff.mpr (fun h => absent ((parameter P x).mp h))
  rw [Read.copy_run, place, found]
  change Read.copyResult (logic P) (oracle P) S ((⟨.loc name, []⟩, .param x, .whole t), g) = _
  simp [Read.copyResult, missing]

/-- Both outcomes occur for the very same local syntax, type and store.
The sole scope entry differs in its declared Copy flag. -/
-- spec: types.param.copy core.check.copy
theorem witnesses (P : Program) (g : Gen KTm KTy) (t : KTm) :
    let S : State KTm KTy := {locals := [("v", ⟨.param "T", .owned, .whole t⟩)]}
    let run := fun (Q : Program) => Operands.one (logic Q) (decls Q) (oracle Q) S g (.copy (.loc "v"))
    run {P with scope := [{name := "T", copy := true}]} = .ok ((.param "T", t, S), g) ∧
    run {P with scope := [{name := "T"}]} = .error "core.check.copy" := by
  dsimp only
  constructor
  · apply (local_copy _ _ g "v" (a := .owned) (x := "T") (by rfl)
      (by simp [normTy, normalizeTypeShape])).mpr
    exact ⟨.here rfl rfl, rfl, by simp [State.canRead, State.held]⟩
  · apply no_bound (a := .owned) (t := t) (x := "T") _ _ _ _ (by rfl)
    intro h
    cases h with
    | here _ h => contradiction
    | later h _ => exact h rfl

end Reference.Validity.CopyBound
