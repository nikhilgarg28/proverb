import Reference.Validity.NoSpecialization

/-! Core carries its own substitution through the receiver and all ordinary
arguments. These judgments describe the order and decomposition of that
check. They leave variable binding and logical type equality visible. -/
namespace Reference.Validity.CoreOverlap
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev Substitution := List (String × Ty)

/-- Each equation sees the previous one's output. Two arguments therefore
cannot choose independent meanings for a repeated parameter. -/
-- spec: core.check.trait gen.impl.no-specialization
inductive Chain (variables : List String) : Substitution → List Ty → List Ty → Substitution → Prop where
  | done : Chain variables s [] [] s
  | next : unifyTy variables s p q = some mid → Chain variables mid ps qs final →
      Chain variables s (p :: ps) (q :: qs) final

-- spec: core.check.trait gen.impl.no-specialization
theorem sequence (vs : List String) (s out : Substitution) (ps qs : List Ty) :
    unifyTys vs s ps qs = some out ↔ Chain vs s ps qs out := by
  induction ps generalizing qs s with
  | nil =>
    cases qs with
    | nil =>
      rw [unifyTys.eq_def]
      constructor
      · intro h
        cases Option.some.inj h
        exact .done
      · intro h; cases h; rfl
    | cons q qs =>
      rw [unifyTys.eq_def]
      constructor <;> intro h <;> cases h
  | cons p ps ih =>
    cases qs with
    | nil =>
      rw [unifyTys.eq_def]
      constructor <;> intro h <;> cases h
    | cons q qs =>
      rw [unifyTys.eq_def]
      change (unifyTy vs s p q).bind (fun m => unifyTys vs m ps qs) = some out ↔ _
      rw [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨mid, h, tail⟩
        exact .next h ((ih (s := mid) (qs := qs)).mp tail)
      · intro h
        cases h with
        | next h t => exact ⟨_, h, (ih (s := _) (qs := qs)).mpr t⟩

-- spec: core.check.trait
theorem arity {vs : List String} {s out : Substitution} {ps qs : List Ty}
    (path : Chain vs s ps qs out) : ps.length = qs.length := by
  induction path with
  | done => rfl
  | next _ _ ih => simpa only [List.length_cons] using congrArg (· + 1) ih

-- spec: core.check.trait gen.impl.no-specialization
theorem nominal (vs : List String) (s out : Substitution) (n m : String) (ps qs : List Ty)
    (a b : List KTm) (e f : List Ev) :
    unifyTy vs s (.named n ps a e) (.named m qs b f) = some out ↔
      n = m ∧ Chain vs s ps qs out := by
  rw [unifyTy.eq_def]
  change (if n == m then unifyTys vs s ps qs else none) = some out ↔ _
  by_cases same : n = m <;> simp [same, sequence]

-- spec: core.check.trait
theorem tuple (vs : List String) (s out : Substitution) (ps qs : List Ty) (a b : List Nat) :
    unifyTy vs s (.tuple ps a) (.tuple qs b) = some out ↔ Chain vs s ps qs out := by
  rw [unifyTy.eq_def]
  exact sequence vs s out ps qs

-- spec: core.check.trait
theorem pointers (vs : List String) (s : Substitution) (p q : Ty) :
    unifyTy vs s (.ptr p) (.ptr q) = unifyTy vs s p q ∧
      unifyTy vs s (.slice p) (.slice q) = unifyTy vs s p q := by
  constructor
  · rw [unifyTy.eq_def vs s (.ptr p) (.ptr q)]
  · rw [unifyTy.eq_def vs s (.slice p) (.slice q)]

-- spec: core.check.trait
theorem array (vs : List String) (s out : Substitution) (p q : Ty) (m n : Len) :
    unifyTy vs s (.array p m) (.array q n) = some out ↔
      ∃ mid, unifyTy vs s (.const m) (.const n) = some mid ∧ unifyTy vs mid p q = some out := by
  rw [unifyTy.eq_def]
  exact Option.bind_eq_some_iff

-- spec: core.check.trait
theorem function (vs : List String) (s out : Substitution) (ms ns : List Mode)
    (ps qs : List Ty) (p q : Ty) :
    unifyTy vs s (.fnPtr ms ps p) (.fnPtr ns qs q) = some out ↔
      ms == ns ∧ Chain vs s (p :: ps) (q :: qs) out := by
  rw [unifyTy.eq_def]
  change (if ms == ns then unifyTys vs s (p :: ps) (q :: qs) else none) = some out ↔ _
  cases h : (ms == ns) <;> simp [sequence]

-- spec: core.check.trait
theorem external (vs : List String) (s out : Substitution) (ps qs : List Ty) (p q : Ty) :
    unifyTy vs s (.externFn ps p) (.externFn qs q) = some out ↔ Chain vs s (p :: ps) (q :: qs) out := by
  rw [unifyTy.eq_def]
  exact sequence vs s out _ _

-- spec: core.check.trait
inductive Atomic : Ty → Prop where
  | int : Atomic (.int w signed size)
  | float : Atomic (.float w)
  | bool : Atomic .bool
  | char : Atomic .char
  | str : Atomic .str
  | never : Atomic .never

-- spec: core.check.trait
theorem atoms (vs : List String) (s : Substitution) {p q : Ty} (x : Atomic p) (y : Atomic q) :
    unifyTy vs s p q = (if p == q then some s else none) := by
  cases x <;> cases y <;> rw [unifyTy.eq_def]

-- spec: core.check.trait
theorem logical (vs : List String) (s : Substitution) (A B : KTy) (f g : Form KTm KTy) :
    unifyTy vs s (.logical A f) (.logical B g) =
      (if A == B then unifyForms vs s [f] [g] else none) := by
  rw [unifyTy.eq_def vs s (.logical A f) (.logical B g)]

-- spec: core.check.trait
private def variables (i j : Impl) : List String :=
  let left := i.typeParams.map (·.name)
  left ++ j.typeParams.map (fun q => q.name ++ overlapSuffix left)

-- spec: core.check.trait
def rightHead (i j : Impl) : List Ty :=
  let suffix := overlapSuffix (i.typeParams.map (·.name))
  let ren := j.typeParams.map fun q => (q.name, {q with name := q.name ++ suffix}.arg)
  (j.ty :: j.args).map (·.subst ren id id)

-- spec: core.check.trait
private theorem length_bound (left : List String) (x : String) (mem : x ∈ left) :
    x.length ≤ left.foldr (fun n bound => max n.length bound) 0 := by
  induction left with
  | nil => cases mem
  | cons n ns ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

/-- Every transformed right-hand name differs from every left-hand name,
including arbitrary Core names that already contain apostrophes. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem fresh (left : List String) (x y : String) (mem : x ∈ left) :
    x ≠ y ++ overlapSuffix left := by
  unfold overlapSuffix
  split
  · intro eq
    have sizes := congrArg (fun z : String => z.toList.length) eq
    simp only [String.toList_append, String.toList_ofList, List.length_append, List.length_replicate,
      String.length_toList] at sizes
    have bound := length_bound left x mem
    omega
  · rename_i clean
    intro eq
    have ends : x.endsWith '\'' = true :=
      String.endsWith_char_iff_exists_append.mpr ⟨y, eq⟩
    exact clean (List.any_eq_true.mpr ⟨x, mem, ends⟩)

-- spec: core.check.trait gen.impl.no-specialization
theorem injective_names (left : List String) (x y : String) :
    x ++ overlapSuffix left = y ++ overlapSuffix left ↔ x = y := by
  constructor
  · intro eq
    apply String.toList_injective
    have lists := congrArg String.toList eq
    simpa only [String.toList_append, List.append_left_inj] using lists
  · rintro rfl; rfl

-- spec: core.check.trait gen.impl.no-specialization
theorem scopes (i j : Impl) :
    let left := i.typeParams.map (·.name)
    let right := j.typeParams.map (fun q => q.name ++ overlapSuffix left)
    variables i j = left ++ right ∧ ∀ x ∈ left, x ∉ right := by
  refine ⟨rfl, ?_⟩
  intro x mem other
  obtain ⟨q, _, eq⟩ := List.mem_map.mp other
  exact fresh _ x q.name mem eq.symm

-- spec: core.check.trait gen.impl.no-specialization
def Compatible (i j : Impl) : Prop :=
  i.trait = j.trait ∧ ∃ final, Chain (variables i j) [] (i.ty :: i.args) (rightHead i j) final

-- spec: core.check.trait gen.impl.no-specialization
theorem overlap_iff (i j : Impl) : i.overlaps j = true ↔ Compatible i j := by
  simp only [Impl.overlaps, Compatible, variables, rightHead, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists, sequence]

/-- An empty substitution leaves every Core type unchanged, including
types carried under binders and the evidence attached to a type. -/
-- spec: core.check.trait
private theorem length_identity (n : Len) : n.subst ([] : Substitution) = n := by
  cases n <;> rfl

mutual
-- spec: core.check.trait
theorem identity_type (t : Ty) : t.subst [] id id = t := by
  cases t with
  | ptr t => simp only [CTy.subst, identity_type t]
  | slice t => simp only [CTy.subst, identity_type t]
  | array t n => simp only [CTy.subst, identity_type t, length_identity]
  | «const» n => simp only [CTy.subst, length_identity]
  | tuple ts proofSlots => simp only [CTy.subst, identity_list ts]
  | named n ts is es => simp [CTy.subst, identity_list ts]
  | assoc tr n ts is es => simp [CTy.subst, identity_list ts]
  | fnPtr ms ts t => simp only [CTy.subst, identity_list ts, identity_type t]
  | externFn ts t => simp only [CTy.subst, identity_list ts, identity_type t]
  | logical A f => simp only [CTy.subst, id_eq, identity_form f]
  | «any» bs ls b => simp [CTy.subst, identity_binders bs, identity_type b]
  | _ => rfl

-- spec: core.check.trait
private theorem identity_list (ts : List Ty) : CTy.substAll [] id id id ts = ts := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [CTy.substAll, identity_type t, identity_list ts]

-- spec: core.check.trait
private theorem identity_form (f : Form KTm KTy) : CTy.substForm [] id id id f = f := by
  cases f with
  | plain => rfl
  | snap t | model t | self t => simp only [CTy.substForm, identity_type t]
  | parts fs => simp only [CTy.substForm, identity_forms fs]

-- spec: core.check.trait
private theorem identity_forms (fs : List (Form KTm KTy)) : CTy.substForms [] id id id fs = fs := by
  cases fs with
  | nil => rfl
  | cons f fs => simp only [CTy.substForms, identity_form f, identity_forms fs]

-- spec: core.check.trait
private theorem identity_binders (bs : List (List (String × List Ty) × Bool)) :
    CTy.substBinders [] id id id bs = bs := by
  cases bs with
  | nil => rfl
  | cons pair bs =>
    obtain ⟨heads, flag⟩ := pair
    simp only [CTy.substBinders, identity_bounds heads, identity_binders bs]

-- spec: core.check.trait
private theorem identity_bounds (bs : List (String × List Ty)) : CTy.substBounds [] id id id bs = bs := by
  cases bs with
  | nil => rfl
  | cons pair bs =>
    obtain ⟨name, args⟩ := pair
    simp only [CTy.substBounds, identity_list args, identity_bounds bs]
end

/-- A declaration without parameters supplies exactly the written receiver
and arguments to the unifier, even for a type containing nested binders. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem monomorphic (i j : Impl) (closed : j.typeParams = []) :
    i.overlaps j = true ↔ i.trait = j.trait ∧
      ∃ final, Chain (i.typeParams.map (·.name)) [] (i.ty :: i.args) (j.ty :: j.args) final := by
  simp [overlap_iff, Compatible, variables, rightHead, closed, identity_type]

-- spec: core.check.trait gen.impl.no-specialization
theorem same_arity {i j : Impl} (ok : i.overlaps j = true) : i.args.length = j.args.length := by
  obtain ⟨_, endState, path⟩ := (overlap_iff i j).mp ok
  simpa [rightHead] using arity path

/-- Distinct occurrences may be identical declarations. An accepted Core
program cannot contain two successful full traces against any registered
implementation, irrespective of whether a program body uses the trait. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem conflict (P : Program) (selected d e : Impl) (registered : selected ∈ P.impls)
    (before between after : List Impl) (decls : P.impls = before ++ d :: (between ++ e :: after))
    (left : Compatible d selected) (right : Compatible e selected) : P.check ≠ .ok () := by
  intro ok
  have one := NoSpecialization.admitted P ok selected registered
  have left := (overlap_iff ..).mpr left
  have right := (overlap_iff ..).mpr right
  rw [decls] at one
  simp [List.filter_append, left, right] at one
  omega

end Reference.Validity.CoreOverlap
