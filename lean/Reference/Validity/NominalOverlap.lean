import Reference.Validity.CoreOverlap
import Reference.Validity.HeadUnification

/-! The same finite nominal tree can carry different Core logical indices
and evidence at each occurrence. Ground heads have no substitutable type
or const parameters, however deeply their named arguments are nested. -/
namespace Reference.Validity.NominalOverlap
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open HeadInstance (Tree)
open CoreOverlap (Substitution Chain)

mutual
-- spec: core.check.trait gen.impl.no-specialization
inductive Represents : Ty → Tree → Prop where
  | named {name : String} {args : List Ty} {children : List Tree}
      {indices : List KTm} {evidence : List Proverb.CoreSpec.Kernel.Ev} : Arguments args children →
      Represents (.named name args indices evidence) (.node name children)

-- spec: core.check.trait
inductive Arguments : List Ty → List Tree → Prop where
  | nil : Arguments [] []
  | cons : Represents t h → Arguments ts hs → Arguments (t :: ts) (h :: hs)
end

mutual
-- spec: core.check.trait
private theorem stable {t : Ty} {h : Tree} (repr : Represents t h) (s : Substitution) :
    t.subst s id id = t := by
  cases repr with
  | named args => simp [CTy.subst, stable_args args s]
termination_by sizeOf h

-- spec: core.check.trait
private theorem stable_args {ts : List Ty} {hs : List Tree} (repr : Arguments ts hs) (s : Substitution) :
    CTy.substAll s id id id ts = ts := by
  cases repr with
  | nil => rfl
  | cons head tail => simp only [CTy.substAll, stable head s, stable_args tail s]
termination_by sizeOf hs
end

-- spec: core.check.trait
private theorem stable_map {ts : List Ty} {hs : List Tree} (repr : Arguments ts hs) (s : Substitution) :
    ts.map (·.subst s id id) = ts := by
  cases repr with
  | nil => rfl
  | cons head tail => simp only [List.map_cons, stable head s, stable_map tail s]
termination_by sizeOf hs

mutual
-- spec: core.check.trait gen.impl.no-specialization
theorem unifies {p q : Ty} {x y : Tree} (left : Represents p x) (right : Represents q y)
    (vs : List String) (s out : Substitution) :
    unifyTy vs s p q = some out ↔ x = y ∧ out = s := by
  cases left with
  | named ps =>
    cases right with
    | named qs =>
      rw [CoreOverlap.nominal, unifies_args ps qs]
      simp only [Tree.node.injEq, and_assoc]
termination_by sizeOf x

-- spec: core.check.trait gen.impl.no-specialization
theorem unifies_args {ps qs : List Ty} {xs ys : List Tree} (left : Arguments ps xs) (right : Arguments qs ys)
    (vs : List String) (s out : Substitution) :
    Chain vs s ps qs out ↔ xs = ys ∧ out = s := by
  cases left with
  | nil =>
    cases right with
    | nil =>
      constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
      · rintro ⟨_, rfl⟩; exact .done
    | cons _ _ =>
      constructor
      · intro h; cases h
      · rintro ⟨no, _⟩; cases no
  | cons x xs =>
    cases right with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨no, _⟩; cases no
    | cons y ys =>
      constructor
      · intro h
        cases h with
        | next first more =>
          obtain ⟨key, same⟩ := (unifies x y _ _ _).mp first
          obtain ⟨keys, final⟩ := (unifies_args xs ys _ _ _).mp more
          exact ⟨by rw [key, keys], final.trans same⟩
      · rintro ⟨all, same⟩
        subst out
        obtain ⟨key, keys⟩ := List.cons.inj all
        exact .next ((unifies x y vs s s).mpr ⟨key, rfl⟩)
          ((unifies_args xs ys vs s s).mpr ⟨keys, rfl⟩)
termination_by sizeOf xs
end

-- spec: core.check.trait gen.impl.no-specialization
theorem kernel (i j : Impl) (xs ys : List Tree)
    (left : Arguments (i.ty :: i.args) xs) (right : Arguments (j.ty :: j.args) ys) :
    i.overlaps j = true ↔ i.trait = j.trait ∧ xs = ys := by
  rw [CoreOverlap.overlap_iff]
  unfold CoreOverlap.Compatible CoreOverlap.rightHead
  rw [stable_map right]
  constructor
  · rintro ⟨key, final, yes⟩
    exact ⟨key, ((unifies_args left right _ _ _).mp yes).1⟩
  · rintro ⟨key, same⟩
    exact ⟨key, [], (unifies_args left right _ [] []).mpr ⟨same, rfl⟩⟩

mutual
-- spec: gen.impl.coherence
def pattern : Tree → Proverb.GenericHead.Pattern
  | .node name children => .node name (patterns children)

-- spec: gen.impl.coherence
def patterns : List Tree → List Proverb.GenericHead.Pattern
  | [] => []
  | t :: ts => pattern t :: patterns ts
end

mutual
-- spec: gen.impl.coherence
private theorem ground (env : Nat → Tree) (t : Tree) : HeadInstance.instanceOf env (pattern t) = t := by
  cases t with
  | node name children =>
    simp only [pattern, HeadInstance.instanceOf, ground_args env children]

-- spec: gen.impl.coherence
private theorem ground_args (env : Nat → Tree) (ts : List Tree) :
    HeadInstance.instances env (patterns ts) = ts := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [patterns, HeadInstance.instances, ground env t, ground_args env ts]
end

/-- The source structural decision and Core's independently computed
decision agree for arbitrary nominal forests. Each argument may have its
own indices and evidence on either side. -/
-- spec: gen.impl.coherence gen.impl.no-specialization core.check.trait
theorem agreement (i j : Impl) (xs ys : List Tree)
    (left : Arguments (i.ty :: i.args) xs) (right : Arguments (j.ty :: j.args) ys) :
    i.overlaps j = true ↔ i.trait = j.trait ∧ Proverb.GenericHead.overlap (patterns xs) (patterns ys) = true := by
  rw [kernel i j xs ys left right, HeadUnification.overlap_iff]
  have common : HeadInstance.Common (patterns xs) (patterns ys) ↔ xs = ys := by
    constructor
    · rintro ⟨l, r, eq⟩; simpa only [ground_args] using eq
    · intro eq
      exact ⟨fun _ => .node "" [], fun _ => .node "" [], by simpa only [ground_args] using eq⟩
  rw [common]

/-- The complete Core checker rejects two occurrences with the same
nominal structure and trait, even when every function body is unused.
There is no premise about the result of either unifier. -/
-- spec: gen.impl.no-specialization core.check.trait
theorem rejects (P : Program) (d e : Impl) (xs : List Tree)
    (left : Arguments (d.ty :: d.args) xs) (right : Arguments (e.ty :: e.args) xs)
    (same : d.trait = e.trait) (before between after : List Impl)
    (decls : P.impls = before ++ d :: (between ++ e :: after)) : P.check ≠ .ok () := by
  apply CoreOverlap.conflict P e d e (by simp [decls]) before between after decls
  · exact (CoreOverlap.overlap_iff ..).mp ((kernel d e xs xs left right).mpr ⟨same, rfl⟩)
  · exact (CoreOverlap.overlap_iff ..).mp ((kernel e e xs xs right right).mpr ⟨rfl, rfl⟩)

end Reference.Validity.NominalOverlap
