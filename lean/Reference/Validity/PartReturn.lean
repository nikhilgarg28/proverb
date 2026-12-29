import Reference.Validity.PartWrite

/-! The checked place supplies its target type identity. On a range
this identity denotes the slice type. Only a covering final selector
replaces the normal result binder by an array binder. -/
namespace Reference.Validity.PartReturn
open PartWrite PartContent PartCover
open BundleAlias (Length)

-- spec: core.check.call.part core.check.element
inductive Binder where
  | target (ty : Nat)
  | array (sliceTy : Nat) (length : Length)

-- spec: core.check.call.part core.check.element
structure Binding where
  ty : Binder
  post : Expr

-- spec: core.check.call.part core.check.element
def bindLast (ty name : Nat) : Option Step → Binding
  | some (.range (some n) a b) =>
    if covers (some n) a b then ⟨.array ty n,.elements (.var name)⟩
    else ⟨.target ty,.var name⟩
  | _ => ⟨.target ty,.var name⟩

-- spec: core.check.call.part core.check.element
def Covers (s : Option Step) (n : Length) :=
  ∃ a b, s = some (.range (some n) a b) ∧ a = .literal 0 ∧ b = BundleAlias.upper n

-- spec: core.check.call.part core.check.element
inductive Binds (ty name : Nat) (s : Option Step) : Binding → Prop where
  | cover : Covers s n → Binds ty name s ⟨.array ty n,.elements (.var name)⟩
  | usual : (∀ n, ¬ Covers s n) → Binds ty name s ⟨.target ty,.var name⟩

-- spec: core.check.call.part core.check.element
theorem bound (ty name : Nat) (s : Option Step) (b : Binding) :
    bindLast ty name s = b ↔ Binds ty name s b := by
  constructor
  · rintro rfl
    match s with
    | some (.range (some n) i j) =>
      rw [bindLast]
      split
      · next c =>
        obtain ⟨k,eq,lo,hi⟩ := (covering ..).mp c
        cases eq
        exact .cover ⟨_,_,rfl,lo,hi⟩
      · next c =>
        apply Binds.usual
        rintro k ⟨a,b,e,lo,hi⟩
        cases e
        exact c ((covering ..).mpr ⟨_,rfl,lo,hi⟩)
    | none | some (.field _) | some (.element ..) | some (.range none ..) =>
      exact .usual (by simp [Covers])
  · intro h
    cases h with
    | @cover n hit =>
      obtain ⟨a,b,rfl,rfl,rfl⟩ := hit
      simp [bindLast,covers]
    | usual no =>
      match s with
      | some (.range (some n) i j) =>
        rw [bindLast,ite_eq_right]
        intro c
        obtain ⟨k,e,l,h⟩ := (covering ..).mp c
        cases e
        exact no _ ⟨_,_,rfl,l,h⟩
      | none | some (.field _) | some (.element ..) | some (.range none ..) => rfl

-- spec: core.check.call.part core.check.element
theorem terminal (v p : Expr) (n : Length) (t k : Nat) :
    let s := Step.range (some n) (.literal 0) (BundleAlias.upper n)
    PartWrite.put v p [s] = .ok v ∧
    bindLast t k (some s) = ⟨.array t n,.elements (.var k)⟩ ∧
    project v s = .elements v := by
  intro s
  have c : Whole (some n) (.literal 0) (BundleAlias.upper n) := ⟨_,rfl,rfl,rfl⟩
  exact ⟨(written ..).mpr (.through trivial .terminal (.covered rfl c)),
    (bound ..).mpr (.cover ⟨_,_,rfl,rfl,rfl⟩),direct ..⟩

-- spec: core.check.call.part core.check.element
theorem inner (v p : Expr) (n : Length) (s : Step) (ss : List Step) (z : Expr)
    (h : Writes v (.elements p) (s :: ss) z) :
    let a := BundleIndex.Term.literal 0
    let b := BundleAlias.upper n
    PartWrite.put v p (.range (some n) a b :: s :: ss) = .ok (.splice p a b z) := by
  apply (written ..).mpr
  refine .through trivial ?_ (.splice (by simp))
  simp only [project,direct]
  exact h

end Reference.Validity.PartReturn
