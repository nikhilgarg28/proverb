import Reference.Validity.CopyDiscard

/-! A known equality for an abstract associated type comes from the
receiver's own bound closure. The declaration-order search is observable
when an unchecked scope has multiple answers. -/
namespace Reference.Validity.ProjectionBinding
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: core.ty.assoc gen.assoc.copy
def Matches (normalize : Ty → Ty) (trait member : String) (args : List Ty)
    (bound : Kernel.Bound) (value : Ty) : Prop :=
  bound.trait = trait ∧ Each (fun written actual => (normalize written == actual) = true) bound.args args ∧ bound.bindings.lookup member = some value

-- spec: core.ty.assoc gen.assoc.copy
inductive First (matchesValue : Kernel.Bound → Ty → Prop) : List Kernel.Bound → Ty → Prop where
  | here : matchesValue b t → First matchesValue (b :: tail) t
  | later : (∀ v, ¬matchesValue b v) → First matchesValue tail t → First matchesValue (b :: tail) t

-- spec: core.ty.assoc gen.assoc.copy
private def choice (normalize : Ty → Ty) (trait member : String) (args : List Ty)
    (b : Kernel.Bound) : Option Ty :=
  if b.trait == trait && b.args.length == args.length && b.args.map normalize == args
  then b.bindings.lookup member else none

/-- Each type argument uses Core's evidence-insensitive type comparison. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem arguments (normalize : Ty → Ty) (left right : List Ty) :
    (left.map normalize == right) = true ↔
      Each (fun written actual => (normalize written == actual) = true) left right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
    | cons _ _ => constructor <;> intro h <;> cases h
  | cons a xs ih =>
    cases right with
    | nil => constructor <;> intro h <;> cases h
    | cons b ys =>
      change ((normalize a == b) && (xs.map normalize == ys)) = true ↔ _
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨head, tail⟩; exact .cons head tail
      · intro h; cases h with | cons head tail => exact ⟨head, tail⟩

-- spec: core.ty.assoc gen.assoc.copy
theorem candidate (normalize : Ty → Ty) (trait member : String) (args : List Ty)
    (b : Kernel.Bound) (v : Ty) :
    choice normalize trait member args b = some v ↔ Matches normalize trait member args b v := by
  unfold choice Matches
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have tr := beq_iff_eq.mp h.1.1
    have aligned := (arguments _ _ _).mp h.2
    simp [tr, aligned]
  · rename_i h
    constructor
    · intro no; cases no
    · rintro ⟨tr, aligned, _⟩
      have len : b.args.length = args.length := by
        clear h
        generalize b.args = xs at aligned ⊢
        induction aligned <;> simp_all
      have compared := (arguments _ _ _).mpr aligned
      simp [tr, len, compared] at h

-- spec: core.ty.assoc gen.assoc.copy
theorem first (normalize : Ty → Ty) (trait member : String) (args : List Ty)
    (bounds : List Kernel.Bound) (value : Ty) :
    bounds.findSome? (choice normalize trait member args) = some value ↔
      First (Matches normalize trait member args) bounds value := by
  induction bounds with
  | nil => constructor <;> intro h <;> cases h
  | cons b bs ih =>
    let f := choice normalize trait member args
    have hit := candidate normalize trait member args b
    change (b :: bs).findSome? f = some value ↔ _
    rw [List.findSome?_cons]
    cases sel : f b with
    | none =>
      have miss : ∀ t, ¬Matches normalize trait member args b t := fun t good => by
        have eq : f b = some t := (hit t).mpr good
        rw [sel] at eq; cases eq
      constructor
      · intro h; exact .later miss (ih.mp h)
      · intro h; cases h with
        | here m => exact (miss value m).elim
        | later _ tail => exact ih.mpr tail
    | some t =>
      have good := (hit t).mp sel
      constructor
      · intro eq; cases eq; exact .here good
      · intro h; cases h with
        | here m => exact sel.symm.trans ((hit value).mpr m)
        | later miss _ => exact (miss t good).elim

-- spec: core.ty.assoc gen.assoc.copy
def available (P : Program) (name : String) : List Kernel.Bound :=
  (P.scope.filter (·.name == name)).flatMap fun q => q.bounds.flatMap (P.closureAt (.param name))

-- spec: core.ty.assoc gen.assoc.copy
theorem equality (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty) (t : Ty) :
    fixedBy P seen (.param name) trait member args = some t ↔
      First (Matches (normTyIn P seen) trait member args) (available P name) t :=
  first _ _ _ _ _ _

-- spec: core.ty.assoc gen.assoc.copy
theorem unresolved (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty) :
    fixedBy P seen (.param name) trait member args = none ↔
      ∀ b ∈ available P name, ∀ t, ¬Matches (normTyIn P seen) trait member args b t := by
  change (available P name).findSome? (choice (normTyIn P seen) trait member args) = none ↔ _
  rw [List.findSome?_eq_none_iff]
  simp only [← candidate]
  constructor
  · intro absent b m t; rw [absent b m]; simp
  · intro no b m
    cases e : choice (normTyIn P seen) trait member args b with
    | none => rfl
    | some t => exact (no b m t e).elim

-- spec: core.ty.assoc gen.assoc.copy
theorem first_member {r : Kernel.Bound → Ty → Prop} (h : First r bs t) : ∃ b ∈ bs, r b t := by
  induction h with
  | here h => exact ⟨_, List.mem_cons_self, h⟩
  | later _ _ ih =>
    obtain ⟨b, m, h⟩ := ih
    exact ⟨b, List.mem_cons_of_mem _ m, h⟩

-- spec: core.ty.assoc gen.assoc.copy
def Established (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty) (t : Ty) : Prop :=
  ∃ b ∈ available P name, Matches (normTyIn P seen) trait member args b t

/-- In a scope where matching bindings agree, a declarative witness anywhere
in the closure suffices, independently of how the search is ordered. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem established (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty)
    (consistent : ∀ a b, Established P seen name trait member args a →
      Established P seen name trait member args b → a = b) (t : Ty) :
    fixedBy P seen (.param name) trait member args = some t ↔ Established P seen name trait member args t := by
  constructor
  · intro found; exact first_member ((equality P seen name trait member args t).mp found)
  · intro witness
    cases h : fixedBy P seen (.param name) trait member args with
    | none =>
      obtain ⟨b, m, matched⟩ := witness
      exact ((unresolved P seen name trait member args).mp h b m t matched).elim
    | some a =>
      have actual := first_member ((equality P seen name trait member args a).mp h)
      rw [consistent a t actual witness]

-- spec: core.ty.assoc gen.assoc.copy
def stage (P : Program) (seen : List Ty) (name trait member : String) :
    Stage {args : List Ty // ∀ a b, Established P seen name trait member args a →
      Established P seen name trait member args b → a = b} (Option Ty) Empty where
  valid i
    | some t => Established P seen name trait member i.val t
    | none => ¬∃ t, Established P seen name trait member i.val t
  rejects _ _ := False
  check i := .ok (fixedBy P seen (.param name) trait member i.val)
  accepts i o := by
    simp only [Except.ok.injEq]
    cases o with
    | some t => exact established P seen name trait member i.val i.property t
    | none =>
      rw [unresolved]
      simp [Established]
      constructor
      · intro no t b mem; exact no b mem t
      · intro no b mem t; exact no t b mem
  errors _ e := nomatch e

-- spec: core.ty.assoc gen.assoc.copy
theorem parameter (P : Program) (name trait member : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    normTy P (.assoc trait member (.param name :: args) indices evidence) =
      match fixedBy P [me] (.param name) trait member ts with
      | some t => normTyIn P [me] t
      | none => me := by
  dsimp only
  simp only [normTy, normalizeTypeShape, List.map_cons, normalizeProjection, resolveProjection, fixedBy]
  simp only [List.contains_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
  <;> rfl

/-- Without a known equality, keep the normalized arguments, member indices and evidence. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem no_equality (P : Program) (name trait member : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    (∀ b ∈ available P name, ∀ t, ¬Matches (normTyIn P [me]) trait member ts b t) →
      normTy P (.assoc trait member (.param name :: args) indices evidence) = me := by
  intro ts me missing
  have eq := parameter P name trait member args indices evidence
  have no := (unresolved P [me] name trait member ts).mpr missing
  dsimp only at eq
  rw [no] at eq
  exact eq

-- spec: core.ty.assoc gen.assoc.copy
theorem known_equality (P : Program) (name trait member : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) (t : Ty) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    First (Matches (normTyIn P [me]) trait member ts) (available P name) t →
      normTy P (.assoc trait member (.param name :: args) indices evidence) = normTyIn P [me] t := by
  intro ts me known
  have eq := parameter P name trait member args indices evidence
  have fixed := (equality P [me] name trait member ts t).mpr known
  dsimp only at eq
  rw [fixed] at eq
  exact eq

/-- A known equality can establish Copy regardless of the member's class
mark. The resulting parameter has exactly the guarantee of its own binder. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem known_parameter (P : Program) (name trait member other : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) (t : Ty) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    First (Matches (normTyIn P [me]) trait member ts) (available P name) t →
      normTyIn P [me] t = .param other →
      (isCopy P (.assoc trait member (.param name :: args) indices evidence) = true ↔
        CopyBound.Bound other P.scope) := by
  intro ts me known reduced
  exact CopyBound.abstract P _ ((known_equality P name trait member args indices evidence t known).trans reduced)

-- spec: core.ty.assoc gen.assoc.copy gen.assoc.discard
theorem known_atomic (P : Program) (name trait member : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) (t u : Ty) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    let original : Ty := .assoc trait member (.param name :: args) indices evidence
    First (Matches (normTyIn P [me]) trait member ts) (available P name) t →
      normTyIn P [me] t = u → CopyDepth.Atomic u →
      isCopy P original = true ∧ isDiscardF P 64 original = true := by
  intro ts me original known reduced leaf
  have eq := (known_equality P name trait member args indices evidence t known).trans reduced
  unfold isCopy
  rw [isCopyF, isDiscardF]
  unfold original
  simp only [structuralClass, eq]
  cases leaf <;> exact ⟨rfl, rfl⟩

/-- Whenever no equality matches, the normalized argument list may change,
but the declaration still decides both classes. This holds with arbitrary
implementation evidence on the original projection. -/
-- spec: core.ty.assoc gen.assoc.copy gen.assoc.discard
theorem abstract_classes (P : Program) (name trait member : String) (args : List Ty)
    (indices : List KTm) (evidence : List Kernel.Ev) (tr : TraitDecl)
    (found : P.traits.find? (·.name == trait) = some tr) :
    let ts := args.map (normTy P)
    let me : Ty := .assoc trait member (.param name :: ts) indices evidence
    let raw : Ty := .assoc trait member (.param name :: args) indices evidence
    (¬∃ t, Established P [me] name trait member ts t) →
      (isCopy P raw = true ↔ member ∈ tr.copyAssocs) ∧
      (isDiscardF P 64 raw = true ↔ member ∈ tr.assocs ∧ member ∉ tr.maybeLinearAssocs) := by
  intro ts me raw absent
  have stay := no_equality P name trait member args indices evidence (fun b h t m =>
    absent ⟨t, b, h, m⟩)
  unfold isCopy
  rw [isCopyF, isDiscardF]
  unfold raw
  simp [structuralClass, stay, found]

-- spec: core.ty.assoc gen.assoc.copy
theorem closure_traits (P Q : Program) (same : P.traits = Q.traits) (ty : Ty) (b : Kernel.Bound) :
    P.closureAt ty b = Q.closureAt ty b := by
  have walk (k : Nat) (todo seen : List Kernel.Bound) :
      Program.closureAt.go P ty k todo seen = Program.closureAt.go Q ty k todo seen := by
    induction k generalizing todo seen with
    | zero => rfl
    | succ k ih =>
      cases todo with
      | nil => rfl
      | cons b rest =>
        simp only [Program.closureAt.go, same]
        split <;> apply ih
  unfold Program.closureAt
  rw [same]
  exact walk _ _ _

/-- Adding or replacing concrete implementations cannot lend a class
guarantee to a free member. Evidence carried by the two uses may differ. -/
-- spec: core.ty.assoc gen.assoc.copy gen.assoc.discard
theorem implementations (P : Program) (impls : List Impl) (name trait member : String) (args : List Ty)
    (indices : List KTm) (left right : List Kernel.Ev) (tr : TraitDecl)
    (found : P.traits.find? (·.name == trait) = some tr)
    (free : ∀ b ∈ available P name, b.bindings.lookup member = none) :
    let raw := fun ev => (.assoc trait member (.param name :: args) indices ev : Ty)
    isCopy P (raw left) = isCopy {P with impls} (raw right) ∧
    isDiscardF P 64 (raw left) = isDiscardF {P with impls} 64 (raw right) := by
  intro raw
  let Q : Program := {P with impls}
  have members : available Q name = available P name := by
    unfold available
    have c : Q.closureAt (.param name) = P.closureAt (.param name) := by
      funext b; exact closure_traits Q P rfl _ b
    rw [c]
  have result (R : Program) (ev : List Kernel.Ev) (decl : R.traits = P.traits)
      (scope : available R name = available P name) :
      (isCopy R (raw ev) = true ↔ member ∈ tr.copyAssocs) ∧
      (isDiscardF R 64 (raw ev) = true ↔ member ∈ tr.assocs ∧ member ∉ tr.maybeLinearAssocs) := by
    apply abstract_classes R name trait member args indices ev tr (by rwa [decl])
    rintro ⟨t, b, mem, matched⟩
    have bind := matched.2.2
    rw [scope] at mem
    rw [free b mem] at bind
    cases bind
  obtain ⟨copy₁, discard₁⟩ := result P left rfl rfl
  obtain ⟨copy₂, discard₂⟩ := result Q right rfl members
  exact ⟨Bool.eq_iff_iff.mpr (copy₁.trans copy₂.symm), Bool.eq_iff_iff.mpr (discard₁.trans discard₂.symm)⟩

/-- A declared bound with no supertraits contributes exactly itself. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem direct_closure (P : Program) (ty : Ty) (b : Kernel.Bound) (tr : TraitDecl)
    (selected : P.traits.find? (·.name == b.trait) = some tr) (root : tr.supers = []) :
    P.closureAt ty b = [b] := by
  have done (k : Nat) : Program.closureAt.go P ty k [] [b] = [b] := by cases k <;> rfl
  unfold Program.closureAt
  rw [Program.closureAt.go]
  simpa [selected, root] using done P.traits.length

-- spec: core.ty.assoc gen.assoc.copy
theorem direct_member (P : Program) (name member : String) (q : Kernel.TyParam) (b : Kernel.Bound)
    (decl : P.scope.filter (·.name == name) = [q]) (bound : q.bounds = [b])
    (tr : TraitDecl) (selected : P.traits.find? (·.name == b.trait) = some tr)
    (root : tr.supers = []) (noArgs : b.args = []) (seen : List Ty) :
    fixedBy P seen (.param name) b.trait member [] = b.bindings.lookup member := by
  simp [fixedBy, bindingForProjection, decl, bound, direct_closure P _ b tr selected root, noArgs,
    List.findSome?_cons]
  cases b.bindings.lookup member <;> rfl

/-- A single direct bound gives a coherent domain for the lookup contract,
even with arbitrary other parameter names elsewhere in the scope. -/
-- spec: core.ty.assoc gen.assoc.copy
theorem direct_consistent (P : Program) (name trait member : String) (q : Kernel.TyParam) (b : Kernel.Bound)
    (decl : P.scope.filter (·.name == name) = [q]) (bound : q.bounds = [b])
    (tr : TraitDecl) (selected : P.traits.find? (·.name == b.trait) = some tr)
    (root : tr.supers = []) (seen args : List Ty) (t u : Ty) :
    Established P seen name trait member args t → Established P seen name trait member args u → t = u := by
  have list : available P name = [b] := by
    simp [available, decl, bound, direct_closure P _ b tr selected root]
  rintro ⟨x, hx, mt⟩ ⟨y, hy, mu⟩
  obtain rfl : x = b := by simpa [list] using hx
  obtain rfl : y = x := by simpa [list] using hy
  exact Option.some.inj (mt.2.2.symm.trans mu.2.2)

end Reference.Validity.ProjectionBinding
