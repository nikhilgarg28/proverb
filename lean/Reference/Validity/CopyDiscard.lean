import Reference.Validity.CopyPlain

/-! The generic Discard classifier and the no-cleanup query are separate
kernel operations. This proof covers every type form, with explicit
obligations on the surrounding type and associated-type binders. -/
namespace Reference.Validity.CopyDiscard
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: types.class.copy core.ctx.own.cell
def Associated (P : Program) : Prop :=
  ∀ tr ∈ P.traits, ∀ name ∈ tr.copyAssocs,
    name ∈ tr.assocs ∧ name ∉ tr.maybeLinearAssocs

/-- For a projection that remains abstract after normalization, the two
class decisions depend on the flags of the very same selected trait. -/
-- spec: types.class.copy core.ctx.own.cell gen.assoc.copy gen.assoc.discard core.check.trait
theorem projection (P : Program) (trait member : String) (args : List Ty)
    (indices : List KTm) (es : List Kernel.Ev) (tr : TraitDecl)
    (found : P.traits.find? (·.name == trait) = some tr)
    (abstract : normTy P (.assoc trait member args indices es) = .assoc trait member args indices es) :
    let t : Ty := .assoc trait member args indices es
    (isCopy P t = true ↔ member ∈ tr.copyAssocs) ∧
      (isDiscardF P 64 t = true ↔ member ∈ tr.assocs ∧ member ∉ tr.maybeLinearAssocs) := by
  dsimp only
  unfold isCopy
  rw [isCopyF, isDiscardF]
  simp [structuralClass, abstract, found]

-- spec: types.class.copy core.ctx.own.cell gen.assoc.copy gen.assoc.discard
theorem projection_law (P : Program) (trait member : String) (args : List Ty)
    (indices : List KTm) (es : List Kernel.Ev) (tr : TraitDecl)
    (found : P.traits.find? (·.name == trait) = some tr)
    (abstract : normTy P (.assoc trait member args indices es) = .assoc trait member args indices es) :
    let t : Ty := .assoc trait member args indices es
    (isCopy P t = true → isDiscardF P 64 t = true) ↔
      (member ∈ tr.copyAssocs → member ∈ tr.assocs ∧ member ∉ tr.maybeLinearAssocs) := by
  obtain ⟨copy, discard⟩ := projection P trait member args indices es tr found abstract
  exact ⟨fun h has => discard.mp (h (copy.mpr has)),
    fun h has => discard.mpr (h (copy.mp has))⟩

-- spec: types.class.copy core.ctx.own.cell
structure Bounds (P : Program) : Prop where
  records : ∀ d ∈ P.structs, CopyDeclaration.Compatible d.copy d.plain d.linear
  variants : ∀ d ∈ P.enums, CopyDeclaration.Compatible d.copy d.plain d.linear
  params : CopyParameters.Compatible P.scope
  assocs : Associated P

-- spec: types.class.copy core.ctx.own.cell
theorem opened {P : Program} (b : Bounds P) (bs : List (List (String × List Ty) × Bool)) :
    Bounds (P.inAny bs) := by
  refine ⟨b.records, b.variants, ?_, b.assocs⟩
  intro q mem h
  simp only [Program.inAny, List.mem_append] at mem
  rcases mem with m | m
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp m
    exact b.params p mp h
  · rw [List.mapIdx_eq_zipIdx_map] at m
    obtain ⟨⟨p, i⟩, _, rfl⟩ := List.mem_map.mp m
    contradiction

-- spec: types.class.copy core.ctx.own.cell
theorem at_depth (P : Program) (b : Bounds P) (k : Nat) (t : Ty) :
    isCopyF P k t = true → isDiscardF P k t = true := by
  induction k generalizing t P with
  | zero => simp [isCopyF]
  | succ k ih =>
    rw [isCopyF, isDiscardF]
    apply CopyPlain.structural
    intro u
    generalize normTy P u = v
    cases v <;> first | exact id | exact fun _ => rfl | (intro h; contradiction) | skip
    case array e n => exact ih P b e
    case tuple ts proofs =>
      simp only [List.all_eq_true]
      exact fun all t m => ih P b t (all t m)
    case any bs ls body => exact ih _ (opened b bs) body
    case param x =>
      dsimp only
      cases h : P.scope.find? (·.name == x) with
      | none => exact id
      | some q =>
        simp only [Option.any_some, Bool.not_eq_true']
        exact b.params q (List.mem_of_find?_eq_some h)
    case assoc trait member args indices ev =>
      dsimp only
      cases h : P.traits.find? (·.name == trait) with
      | none => exact id
      | some tr =>
        simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
        intro has
        have both := b.assocs tr (List.mem_of_find?_eq_some h) member has
        exact ⟨both.1, by simpa using both.2⟩
    case named n ts indices es =>
      dsimp only
      cases st : P.structs.find? (·.name == n) with
      | some d =>
        simp only [Bool.and_eq_true, List.all_eq_true]
        rintro ⟨mark, fields⟩
        have clean := b.records d (List.mem_of_find?_eq_some st) mark
        refine ⟨by simp [clean.2], ?_⟩
        rw [Bool.or_eq_true]
        exact .inr (List.all_eq_true.mpr (fun f m => ih P b _ (fields f m)))
      | none =>
        cases en : P.enums.find? (·.name == n) with
        | none => exact id
        | some d =>
          simp only [Bool.and_eq_true, List.all_eq_true]
          rintro ⟨mark, fields⟩
          obtain ⟨plain, linear⟩ := b.variants d (List.mem_of_find?_eq_some en) mark
          simp only [linear, Bool.false_eq_true, ↓reduceIte]
          split
          · have marked : CopyPlain.Marked P :=
              ⟨fun d m h => (b.records d m h).1, fun d m h => (b.variants d m h).1⟩
            simp only [plain, Bool.true_and, List.all_eq_true]
            exact fun v m f j => CopyPlain.at_depth P marked k _ (fields v m f j)
          · rw [Bool.or_eq_true]
            exact .inr (List.all_eq_true.mpr (fun v m => List.all_eq_true.mpr
              (fun f j => ih P b _ (fields v m f j))))

-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem header (P : Program) (ok : P.check = .ok ()) (name : String)
    (ps : List Kernel.TyParam) (listed : (name, ps) ∈ P.copyParameterLists) (members : Associated P)
    (t : Ty) : let Q := {P with scope := ps}
    isCopy Q t = true → isPlain Q t = true ∧ isDiscardF Q 64 t = true := by
  intro Q cp
  obtain ⟨R, ready, _, scope⟩ := CopyParameters.checked_program P ok
  have params := (scope (name,ps) (by rwa [CopyParameters.headers ready])).1
  obtain ⟨st, en⟩ := CopyDeclaration.program P ok
  have b : Bounds Q := ⟨fun d m h => ⟨(st d m h).1, (st d m h).2.1⟩,
    fun d m h => ⟨(en d m h).1, (en d m h).2.1⟩, params, members⟩
  exact ⟨CopyPlain.accepted P ok ps t cp, at_depth Q b 64 t cp⟩

-- spec: types.class.copy core.ctx.own.cell types.class.copy.param
theorem no_abstract_copy (P : Program) (ok : P.check = .ok ()) (name : String)
    (ps : List Kernel.TyParam) (listed : (name, ps) ∈ P.copyParameterLists)
    (noneMarked : ∀ tr ∈ P.traits, tr.copyAssocs = []) (t : Ty) :
    let Q := {P with scope := ps}
    isCopy Q t = true → isPlain Q t = true ∧ isDiscardF Q 64 t = true := by
  apply header P ok name ps listed _ t
  intro tr member n declared
  rw [noneMarked tr member] at declared
  contradiction

end Reference.Validity.CopyDiscard
