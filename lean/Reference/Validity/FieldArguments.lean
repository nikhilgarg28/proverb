import Reference.Validity.NominalCopy
import Reference.Validity.ParameterMove

/-! Substitution under the Copy rule for a generic declaration. Only
arguments corresponding to the field's parameters contribute requirements. -/
namespace Reference.Validity.FieldArguments
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- Walk the header and the application together. Each declaration
position, including one never used by a field, consumes one argument. -/
-- spec: types.class.copy.param core.ctx.own.cell
inductive Argument (x : String) : List Kernel.TyParam → List Ty → Ty → Prop where
  | first : q.name = x → Argument x (q :: qs) (t :: ts) t
  | later : q.name ≠ x → Argument x qs ts t → Argument x (q :: qs) (u :: ts) t

-- spec: types.class.copy.param core.ctx.own.cell
theorem lookup (x : String) (ps : List Kernel.TyParam) (args : List Ty) (t : Ty) :
    ((ps.map (·.name)).zip args).lookup x = some t ↔ Argument x ps args t := by
  induction ps generalizing args with
  | nil => exact ⟨by simp, fun h => nomatch h⟩
  | cons p ps ih =>
    cases args with
    | nil => exact ⟨by simp, fun h => nomatch h⟩
    | cons a args =>
      by_cases here : p.name = x
      · simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, here, beq_self_eq_true,
          Option.some.injEq]
        constructor
        · rintro rfl; exact .first here
        · intro h; cases h with
          | first => rfl
          | later no _ => contradiction
      · have different : (x == p.name) = false := by simp [Ne.symm here]
        simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, different, ih]
        constructor
        · exact .later here
        · intro h; cases h with
          | first eq => contradiction
          | later _ tail => exact tail

-- spec: types.class.copy.param core.ctx.own.cell
theorem parameter (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    (x : String) {t} (binding : Argument x ps args t) :
    P.partTyAt ps args es (.param x) = t := by
  change CTy.subst ((ps.map (·.name)).zip args) _ _ _ (normalizeTypeShape id _ (.param x)) = t
  simp only [normalizeTypeShape, CTy.subst]
  rw [(lookup x ps args t).mpr binding]
  rfl

-- spec: types.class.copy.param core.ctx.own.cell
theorem scalar (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    {t} (a : CopyDepth.Atomic t) : CopyDepth.Atomic (P.partTyAt ps args es t) := by
  change CopyDepth.Atomic (CTy.subst _ _ _ _ (normalizeTypeShape id _ t))
  cases a <;> simp only [normalizeTypeShape, CTy.subst] <;> constructor

-- spec: types.class.copy.param core.ctx.own.cell
theorem array (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    (t : Ty) (n : Len) :
    P.partTyAt ps args es (.array t n) =
      .array (P.partTyAt ps args es t) (n.subst ((ps.map (·.name)).zip args)) := by
  change CTy.subst _ _ _ _ (normalizeTypeShape id _ (.array t n)) = _
  simp only [normalizeTypeShape, CTy.subst]
  rfl

-- spec: types.class.copy.param core.ctx.own.cell
theorem tuple (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    (ts : List Ty) (proofs : List Nat) :
    P.partTyAt ps args es (.tuple ts proofs) = .tuple (ts.map (P.partTyAt ps args es)) proofs := by
  have all (types : List (String × Ty)) (tm : KTm → KTm) (lt : KTy → KTy) (ev : Kernel.Ev → Kernel.Ev)
      (us : List Ty) : CTy.substAll types tm lt ev us = us.map (CTy.subst types tm lt ev) := by
    induction us with
    | nil => rfl
    | cons u us ih => simp only [CTy.substAll, List.map_cons, ih]
  change CTy.subst _ _ _ _ (normalizeTypeShape id _ (.tuple ts proofs)) = _
  simp only [normalizeTypeShape, CTy.subst, all, List.map_map]
  rfl

/-- Structural substitution may introduce any number of new leaves at a
parameter, and preserves the order and multiplicity of different fields. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem leaves (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev) (t : Ty) :
    CopyDepth.leaves (P.partTyAt ps args es t) =
      (CopyDepth.leaves t).flatMap (fun u => CopyDepth.leaves (P.partTyAt ps args es u)) := by
  induction t using CopyDepth.leaves.induct with
  | case1 t n ih => simpa only [array, CopyDepth.leaves] using ih
  | case2 ts pr ih =>
    simp only [tuple, CopyDepth.leaves, List.flatMap_map, List.flatMap_assoc]
    induction ts with
    | nil => rfl
    | cons t ts tail =>
      simp only [List.flatMap_cons]
      rw [ih t (by simp), tail (fun u m => ih u (by simp [m]))]
  | case3 t na nt =>
    have one : CopyDepth.leaves t = [t] := by
      cases t <;> first | exact (na _ _ rfl).elim | exact (nt _ _ rfl).elim | simp [CopyDepth.leaves]
    simp [one]

/-- A written field requires a predicate only of the arguments it actually
uses. A scalar or pointer has no requirement on its own arguments. -/
-- spec: types.class.copy.param core.ctx.own.cell
def Each (ps : List Kernel.TyParam) (args : List Ty) (requirement : Ty → Prop) (t : Ty) : Prop :=
  ∀ u ∈ CopyDepth.leaves t, CopyDepth.Atomic u ∨
    ∃ x a, u = .param x ∧ Argument x ps args a ∧ requirement a

-- spec: types.class.copy.param core.ctx.own.cell
theorem weaken {ps args t} {A B : Ty → Prop} (h : Each ps args A t)
    (imp : ∀ a, A a → B a) : Each ps args B t := by
  intro u m
  rcases h u m with scalar | ⟨x, a, eq, bind, cond⟩
  · exact .inl scalar
  · exact .inr ⟨x, a, eq, bind, imp a cond⟩

/-- The individual leaf obligations before and after real field
instantiation coincide for every predicate that holds on atomic types. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem obligations (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    (t : Ty) (registered : Each ps args (fun _ => True) t) (test : Ty → Prop)
    (atom : ∀ {u}, CopyDepth.Atomic u → test u) :
    (∀ v ∈ CopyDepth.leaves (P.partTyAt ps args es t), test v) ↔
      Each ps args (fun a => ∀ v ∈ CopyDepth.leaves a, test v) t := by
  rw [leaves, List.forall_mem_flatMap]
  constructor
  · intro all u m
    rcases registered u m with atomic | ⟨x, a, rfl, bound, _⟩
    · exact .inl atomic
    · exact .inr ⟨x, a, rfl, bound, by simpa only [parameter P ps args es x bound] using all _ m⟩
  · intro all u m
    rcases all u m with atomic | ⟨x, a, rfl, bound, pass⟩
    · have leaf := scalar P ps args es atomic
      have single {v : Ty} (a : CopyDepth.Atomic v) : CopyDepth.leaves v = [v] := by
        cases a <;> simp [CopyDepth.leaves]
      simpa [single leaf] using atom leaf
    · simpa only [parameter P ps args es x bound] using pass

-- spec: types.class.copy.param core.ctx.own.cell
theorem decision (P : Program) (ps : List Kernel.TyParam) (args : List Ty) (es : List Kernel.Ev)
    (t : Ty) (ready : Each ps args CopyParameters.Supported t) (k : Nat) :
    isCopyF P (k+1) (P.partTyAt ps args es t) = true ↔ Each ps args (CopyParameters.Copies P.scope) t := by
  have registered := weaken ready (fun _ _ => True.intro)
  have usable : CopyParameters.Supported (P.partTyAt ps args es t) :=
    (obligations P ps args es t registered _ (fun a => Or.inl a)).mpr ready
  exact (NominalCopy.field_copy P _ usable k).trans
    (obligations P ps args es t registered _ (fun a => Or.inl a))

/-- The classifier on a named instance, in terms of the declaration as
written and the arguments bound to its parameters. Both true and false
outcomes are covered; the type may have unused arguments. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem instance_copy (P : Program) (name : String) (args : List Ty) (is : List KTm)
    (es : List Kernel.Ev) (ps : List Kernel.TyParam) (mark : Bool) (written : List Ty)
    (members : NominalCopy.Members P name args es mark
      (written.map (P.partTyAt ps (args.map (normTy P)) es)))
    (ready : ∀ t ∈ written, Each ps (args.map (normTy P)) CopyParameters.Supported t) :
    isCopy P (.named name args is es) = true ↔ mark = true ∧
      ∀ t ∈ written, Each ps (args.map (normTy P)) (CopyParameters.Copies P.scope) t := by
  rw [isCopy, NominalCopy.declaration]
  constructor
  · rintro ⟨mark', fs, selected, yes, all⟩
    obtain ⟨rfl, rfl⟩ := NominalCopy.unique members selected
    rw [List.forall_mem_map] at all
    exact ⟨yes, fun t m => (decision P ps _ es t (ready t m) 62).mp (all t m)⟩
  · rintro ⟨yes, all⟩
    refine ⟨_, _, members, yes, List.forall_mem_map.mpr ?_⟩
    exact fun t m => (decision P ps _ es t (ready t m) 62).mpr (all t m)

/-- Return to the parent copy rule. For an initialized readable local
the actual operand checker returns its term and the original state exactly
when every use of a parameter in the declaration's fields has evidence. -/
-- spec: core.check.copy types.class.copy.param core.ctx.own.cell
theorem local_read (P : Program) (name : String) (args : List Ty) (is : List KTm)
    (es : List Kernel.Ev) (ps : List Kernel.TyParam) (mark : Bool) (written : List Ty)
    (members : NominalCopy.Members P name args es mark
      (written.map (P.partTyAt ps (args.map (normTy P)) es)))
    (ready : ∀ t ∈ written, Each ps (args.map (normTy P)) CopyParameters.Supported t)
    (S : State KTm KTy) (g : Gen KTm KTy) (localName : String) {a term}
    (stored : S.lookup localName = some ⟨.named name args is es, a, .whole term⟩)
    (readable : S.canRead (logic P) ⟨.loc localName, []⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc localName)) =
      .ok (((.named name args is es : Ty), term, S), g) ↔ mark = true ∧
        ∀ t ∈ written, Each ps (args.map (normTy P)) (CopyParameters.Copies P.scope) t := by
  rw [Copy.kernel, ← instance_copy P name args is es ps mark written members ready]
  exact ⟨fun h => h.2.1, fun copy => ⟨rfl, copy, rfl, _, by rw [place, stored]; rfl, readable⟩⟩

-- spec: core.check.move types.class.copy.param core.ctx.own.cell
theorem local_move (P : Program) (name : String) (args : List Ty) (is : List KTm)
    (es : List Kernel.Ev) (ps : List Kernel.TyParam) (mark : Bool) (written : List Ty)
    (members : NominalCopy.Members P name args es mark
      (written.map (P.partTyAt ps (args.map (normTy P)) es)))
    (ready : ∀ t ∈ written, Each ps (args.map (normTy P)) CopyParameters.Supported t)
    (S : State KTm KTy) (g : Gen KTm KTy) (localName : String) {a term}
    (stored : S.lookup localName = some ⟨.named name args is es, a, .whole term⟩)
    (writable : S.canWrite (logic P) ⟨.loc localName, []⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.move (.loc localName)) =
      .ok (((.named name args is es : Ty), term,
        (S.setContent localName .moved).forget ⟨.loc localName, []⟩), g) ↔
        ¬ (mark = true ∧ ∀ t ∈ written, Each ps (args.map (normTy P)) (CopyParameters.Copies P.scope) t) := by
  rw [ParameterMove.move_local P S g localName stored rfl rfl writable]
  exact Bool.eq_false_iff.trans (not_congr (instance_copy P name args is es ps mark written members ready))

/-- A generic enum with one nullary variant and one parameter payload.
The test on the payload uses the actual type argument in the caller's
scope, even if it has the same spelling as the declaration's parameter. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem optional (P : Program) (name : String) (t : Ty) (is : List KTm) (es : List Kernel.Ev)
    (d : EnumDecl) (q : Kernel.TyParam) (noneTag someTag : String)
    (noRecord : P.structs.find? (·.name == name) = none) (found : P.enums.find? (·.name == name) = some d)
    (params : d.typeParams = [q]) (variants : d.variants = [(noneTag, []), (someTag, [.param q.name])])
    (ready : CopyParameters.Supported (normTy P t)) :
    isCopy P (.named name [t] is es) = true ↔ d.copy = true ∧ CopyParameters.Copies P.scope (normTy P t) := by
  have bind : Argument q.name [q] [normTy P t] (normTy P t) := .first rfl
  have actual : NominalCopy.Members P name [t] es d.copy [normTy P t] := by
    have selected := NominalCopy.Members.variants (args := [t]) (es := es) d noRecord found
    simpa [params, variants, parameter P [q] [normTy P t] es q.name bind] using selected
  rw [isCopy, NominalCopy.declaration]
  constructor
  · rintro ⟨_, _, selected, yes, all⟩
    obtain ⟨rfl, rfl⟩ := NominalCopy.unique actual selected
    exact ⟨yes, (NominalCopy.field_copy P _ ready 62).mp (all _ (by simp))⟩
  · rintro ⟨yes, copy⟩
    exact ⟨d.copy, [normTy P t], actual, yes, by simpa using (NominalCopy.field_copy P _ ready 62).mpr copy⟩

/-- Keep the same marked enum declaration in both queries. Choosing a
Boolean argument or an abstract argument with no Copy bound changes the
answer even though neither the program nor the variant declaration changes. -/
-- spec: types.class.copy.param core.ctx.own.cell
theorem witnesses (P : Program) :
    let q : Kernel.TyParam := {name := "T"}
    let d : EnumDecl :=
      { name := "Maybe", typeParams := [q], copy := true, variants := [("None", []), ("Some", [.param "T"])] }
    let Q := {P with structs := [], enums := [d], scope := [{name := "T", maybeLinear := true}]}
    isCopy Q (.named "Maybe" [.bool] [] []) = true ∧
      isCopy Q (.named "Maybe" [.param "T"] [] []) = false := by
  intro q d Q
  have b : normTy Q .bool = .bool := by simp [normTy, normalizeTypeShape]
  have p : normTy Q (.param "T") = .param "T" := by simp [normTy, normalizeTypeShape]
  have rb : CopyParameters.Supported (normTy Q .bool) := by
    rw [b]; intro u m; simp [CopyDepth.leaves] at m; subst u; exact .inl .boolean
  have rp : CopyParameters.Supported (normTy Q (.param "T")) := by
    rw [p]; intro u m; simp [CopyDepth.leaves] at m; subst u; exact .inr ⟨_, rfl⟩
  constructor
  · apply (optional Q "Maybe" .bool [] [] d q "None" "Some" rfl rfl rfl rfl rb).mpr
    refine ⟨rfl, ?_⟩
    rw [b]; intro u m; simp [CopyDepth.leaves] at m; subst u; exact .inl .boolean
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_, copies⟩ := (optional Q "Maybe" (.param "T") [] [] d q "None" "Some" rfl rfl rfl rfl rp).mp yes
    rw [p] at copies
    rcases copies (.param "T") (by simp [CopyDepth.leaves]) with atomic | ⟨x, eq, bound⟩
    · cases atomic
    · cases eq
      have h := (CopyBound.lookup _ _).mpr bound
      change false = true at h
      contradiction

end Reference.Validity.FieldArguments
