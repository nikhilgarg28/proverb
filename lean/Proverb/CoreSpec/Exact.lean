import Proverb.CoreSpec.Kernel

/-!
# Exact types (`mach.type`, `core.type.exact`)

The record of a stored value holds the exact type of the type it was stored
with, a value that says which type that is, with all its arguments. The core
has one inductive type for them:

* `ExactType.Name n`, a name, as a number: a built-in form's is below 256
  (`Kernel.exactHead`) and a declaration's is its path read as a number
  (`Kernel.nameNumber`).
* `ExactType.Apply f x`, a type applied to one more argument.
* `ExactType.Value Γ A v`, a value `v`. In a tuple type it can depend on the
  parts before it that are named, so it is a function of `Γ`, the type that
  holds those parts, and `()` where there are none.

`Kernel.exactTerm` computes the exact type of a type. This file has the
declaration, and the proofs that no two types have one exact type
(`Code.exact_inj`) and no two declarations one number (`nameNumber_inj`).
-/
namespace Proverb.CoreSpec.Kernel.Exact
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

def exactInductive : ProofKernel.Inductive :=
  let E : KTerm := .constant "ExactType" []
  { name := "ExactType", params := 0, type := .sort 2
    ctors :=
      [{ name := "ExactType.Name", type := .pi (.constant "Nat" []) E },
       { name := "ExactType.Apply", type := .pi E (.pi E E) },
       -- `(Γ : Type) → (A : Γ → Type) → ((γ : Γ) → A γ) → ExactType`
       { name := "ExactType.Value"
         type := .pi (.sort 1) (.pi (.pi (.bound 0) (.sort 1))
           (.pi (.pi (.bound 1) (.app (.bound 1) (.bound 0))) E)) }] }

/-- A program with the prelude's exact types. -/
def withExactTypes (P : Program) : Program :=
  { P with inductives := exactInductive :: P.inductives }

/-! ## No two types have one exact type -/

/-- The inductive type, in Lean. -/
inductive ExactType : Type 1
  | name (n : Nat)
  | apply (f x : ExactType)
  | value (Γ : Type) (A : Γ → Type) (v : (γ : Γ) → A γ)

/-- An argument of a declared or a built-in type. -/
inductive Arg : Type 1
  | type (A : Type)
  | value (A : Type) (a : A)

/-- A type, the arguments of one, or the parts of a tuple type. -/
inductive Tag
  | type | args | parts

@[reducible] def Tag.Of : Tag → Type 1
  | .type | .parts => Type
  | .args => List Arg

/-- The types as `exactTerm` meets them, below the parts `Γ` of the tuple
types around them, each with what it is at every value of those parts.
`names n` is how many numbers the form or declaration of number `n` has before
its arguments, as an integer type has its width, and `den n` says what it is
at them and its arguments. -/
inductive Code (names : Nat → Nat) (den : Nat → List Nat → List Arg → Type) : (t : Tag) → (Γ : Type) → (Γ → t.Of) → Type 2
  /-- A form or declaration at its arguments. -/
  | named {Γ as} (n : Nat) (ns : List Nat) (hn : ns.length = names n)
      (h : n ≠ ExactHead.tuple.number ∧ n ≠ ExactHead.logical.number ∧ n ≠ ExactHead.proof.number)
      (c : Code names den .args Γ as) : Code names den .type Γ (fun γ => den n ns (as γ))
  /-- A type of the logic. `form` says which one it is where `A` does not
  (`core.type.logical`), and nothing is asked of it. -/
  | logical {Γ} (A : Type) (form : ExactType) : Code names den .type Γ (fun _ => A)
  | tuple {Γ D} (c : Code names den .parts Γ D) : Code names den .type Γ D
  | nil {Γ} : Code names den .args Γ (fun _ => [])
  | typeArg {Γ D as} (t : Code names den .type Γ D) (c : Code names den .args Γ as) :
      Code names den .args Γ (fun γ => .type (D γ) :: as γ)
  | valueArg {Γ as} (A : Γ → Type) (v : (γ : Γ) → A γ) (c : Code names den .args Γ as) :
      Code names den .args Γ (fun γ => .value (A γ) (v γ) :: as γ)
  /-- A length, a value that mentions no part. -/
  | constArg {Γ as} (n : Nat) (c : Code names den .args Γ as) : Code names den .args Γ (fun γ => .value Nat n :: as γ)
  | done {Γ} : Code names den .parts Γ (fun _ => PUnit)
  /-- A part that `Γ` holds for those after it. `m` says which parts it names. -/
  | held {Γ} {D : Γ → Type} {R : (γ : Γ) ×' D γ → Type} (m : Nat) (t : Code names den .type Γ D) (c : Code names den .parts _ R) :
      Code names den .parts Γ (fun γ => (x : D γ) ×' R ⟨γ, x⟩)
  | free {Γ D R} (m : Nat) (t : Code names den .type Γ D) (c : Code names den .parts Γ R) : Code names den .parts Γ (fun γ => D γ × R γ)
  /-- A part that is a proof, which `Γ` always holds. -/
  | proof {Γ} {P : Γ → Prop} {R : (γ : Γ) ×' P γ → Type} (m : Nat) (c : Code names den .parts _ R) :
      Code names den .parts Γ (fun γ => (h : P γ) ×' R ⟨γ, h⟩)

@[reducible] def Tag.Exact : Tag → Type 1
  | .type => ExactType
  | .args | .parts => List ExactType

/-- What `exactTerm` gives: a type's exact type, and those of a list. -/
def Code.exact {names den} : {t : Tag} → {Γ : Type} → {D : Γ → t.Of} → Code names den t Γ D → t.Exact
  | _, _, _, .named n ns _ _ c => (ns.map ExactType.name ++ c.exact).foldl .apply (.name n)
  | _, _, _, .logical A form =>
    .apply (.apply (.name ExactHead.logical.number) (.value A (fun _ => PUnit) (fun _ => ⟨⟩))) form
  | _, _, _, .tuple c => c.exact.foldl .apply (.name ExactHead.tuple.number)
  | _, _, _, .nil | _, _, _, .done => []
  | _, _, _, .typeArg t c => t.exact :: c.exact
  | _, Γ, _, .valueArg A v c => .value Γ A v :: c.exact
  | _, _, _, .constArg n c => .value PUnit (fun _ => Nat) (fun _ => n) :: c.exact
  | _, _, _, .held m t c => .name (2 * m + 1) :: t.exact :: c.exact
  | _, _, _, .free m t c => .name (2 * m) :: t.exact :: c.exact
  | _, Γ, _, .proof (P := P) m c =>
    .name (2 * m + 1) :: .apply (.name ExactHead.proof.number) (.value Γ (fun _ => Prop) P) :: c.exact

/-- A name applied to arguments says which name and which arguments. -/
theorem applied_inj {n m : Nat} {xs ys : List ExactType} (h : xs.foldl ExactType.apply (.name n) = ys.foldl ExactType.apply (.name m)) :
    n = m ∧ xs = ys := by
  rcases xs.eq_nil_or_concat with rfl | ⟨xs, x, rfl⟩ <;> rcases ys.eq_nil_or_concat with rfl | ⟨ys, y, rfl⟩
  · simpa using h
  · simp at h
  · simp at h
  · simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ExactType.apply.injEq] at h
    obtain ⟨rfl, rfl⟩ := applied_inj h.1
    simp [h.2]
termination_by xs.length

/-- A type is an application, or no more than its name: no value, and no
proposition of a part that is a proof. -/
theorem Code.exact_ne {names den} {Γ : Type} {D : Γ → Type} (c : Code names den .type Γ D) :
    (∀ {Δ : Type} {A : Δ → Type} {v}, c.exact ≠ .value Δ A v) ∧
      ∀ x, c.exact ≠ .apply (.name ExactHead.proof.number) x := by
  have key (n : Nat) (xs : List ExactType) {Δ : Type} {A : Δ → Type} {v} :
      xs.foldl ExactType.apply (.name n) ≠ .value Δ A v := by
    rcases xs.eq_nil_or_concat with rfl | ⟨xs, x, rfl⟩ <;> simp
  cases c with
  | named n ns hn h => exact ⟨fun e => key _ _ e, fun x e => h.2.2 (applied_inj (ys := [x]) e).1⟩
  | logical => exact ⟨by simp [exact], fun x e => absurd (applied_inj (xs := [_, _]) (ys := [x]) e).1 (by decide)⟩
  | tuple => exact ⟨fun e => key _ _ e, fun x e => absurd (applied_inj (ys := [x]) e).1 (by decide)⟩

/-- Two types with one exact type are one type, at every value of the parts
around them (`mach.type`). -/
theorem Code.exact_inj {names den t Γ D} (c : Code names den t Γ D) :
    ∀ {D' : Γ → t.Of} (c' : Code names den t Γ D'), c.exact = c'.exact → D = D' := by
  induction c with
  | named n ns hn h c ih =>
    intro D' c' e
    cases c' with
    | named n' ns' hn' h' c' =>
      obtain ⟨rfl, e'⟩ := applied_inj e
      obtain ⟨e1, e2⟩ := List.append_inj e' (by simp [hn, hn'])
      rw [ih c' e2, (List.map_inj_right (by simp)).1 e1]
    | logical A form => exact absurd (applied_inj (ys := [_, _]) e).1 h.2.1
    | tuple c' => exact absurd (applied_inj e).1 h.1
  | logical A form =>
    intro D' c' e
    cases c' with
    | named n' ns' hn' h' c' => exact absurd (applied_inj (xs := [_, _]) e).1.symm h'.2.1
    | logical A' form' => simp only [Code.exact, ExactType.apply.injEq, ExactType.value.injEq] at e; simp_all
    | tuple c' => exact absurd (applied_inj (xs := [_, _]) e).1 (by decide)
  | tuple c ih =>
    intro D' c' e
    cases c' with
    | named n' ns' hn' h' c' => exact absurd (applied_inj e).1.symm h'.1
    | logical A form => exact absurd (applied_inj (ys := [_, _]) e).1 (by decide)
    | tuple c' => exact ih c' (applied_inj e).2
  | nil | done => intro D' c' e; cases c' <;> first | rfl | simp [Code.exact] at e
  | typeArg t c iht ih =>
    intro D' c' e
    cases c' with
    | nil => simp [Code.exact] at e
    | typeArg t' c' =>
      simp only [Code.exact, List.cons.injEq] at e
      rw [iht t' e.1, ih c' e.2]
    | valueArg | constArg => simp only [Code.exact, List.cons.injEq] at e; exact absurd e.1 t.exact_ne.1
  | valueArg A v c ih =>
    intro D' c' e
    cases c' with
    | nil => simp [Code.exact] at e
    | typeArg t' c' => simp only [Code.exact, List.cons.injEq] at e; exact absurd e.1.symm t'.exact_ne.1
    | valueArg A' v' c' =>
      simp only [Code.exact, List.cons.injEq, ExactType.value.injEq] at e
      obtain ⟨⟨-, e1, e2⟩, e3⟩ := e
      cases e1; cases e2; rw [ih c' e3]
    | constArg n c' =>
      simp only [Code.exact, List.cons.injEq, ExactType.value.injEq] at e
      obtain ⟨⟨rfl, e1, e2⟩, e3⟩ := e
      cases e1; cases e2; rw [ih c' e3]
  | constArg n c ih =>
    intro D' c' e
    cases c' with
    | nil => simp [Code.exact] at e
    | typeArg t' c' => simp only [Code.exact, List.cons.injEq] at e; exact absurd e.1.symm t'.exact_ne.1
    | valueArg A' v' c' =>
      simp only [Code.exact, List.cons.injEq, ExactType.value.injEq] at e
      obtain ⟨⟨e0, e1, e2⟩, e3⟩ := e
      subst e0; cases e1; cases e2; rw [ih c' e3]
    | constArg n' c' =>
      simp only [Code.exact, List.cons.injEq, ExactType.value.injEq] at e
      obtain ⟨⟨-, -, e2⟩, e3⟩ := e
      have := congrFun (eq_of_heq e2) ⟨⟩
      rw [ih c' e3, this]
  | held m t c iht ih =>
    intro D' c' e
    cases c' with
    | done => simp [Code.exact] at e
    | held m' t' c' =>
      simp only [Code.exact, List.cons.injEq] at e
      cases iht t' e.2.1
      rw [ih c' e.2.2]
    | free m' t' c' => simp only [Code.exact, List.cons.injEq, ExactType.name.injEq] at e; omega
    | proof m' c' => simp only [Code.exact, List.cons.injEq] at e; exact absurd e.2.1 (t.exact_ne.2 _)
  | free m t c iht ih =>
    intro D' c' e
    cases c' with
    | done => simp [Code.exact] at e
    | held m' t' c' | proof m' c' => simp only [Code.exact, List.cons.injEq, ExactType.name.injEq] at e; omega
    | free m' t' c' =>
      simp only [Code.exact, List.cons.injEq] at e
      rw [iht t' e.2.1, ih c' e.2.2]
  | proof m c ih =>
    intro D' c' e
    cases c' with
    | done => simp [Code.exact] at e
    | held m' t' c' => simp only [Code.exact, List.cons.injEq] at e; exact absurd e.2.1.symm (t'.exact_ne.2 _)
    | free m' t' c' => simp only [Code.exact, List.cons.injEq, ExactType.name.injEq] at e; omega
    | proof m' c' =>
      simp only [Code.exact, List.cons.injEq, ExactType.apply.injEq, ExactType.value.injEq] at e
      obtain ⟨-, ⟨-, -, -, e2⟩, e3⟩ := e
      cases e2
      rw [ih c' e3]

/-- `nameNumber` of a path with the bytes `xs`. -/
def bytesNumber (xs : List UInt8) : Nat := xs.foldl (fun n b => 256 * n + b.toNat) 1

theorem bytesNumber_snoc (xs : List UInt8) (x : UInt8) :
    bytesNumber (xs ++ [x]) = 256 * bytesNumber xs + x.toNat := by simp [bytesNumber]

theorem bytesNumber_pos (xs : List UInt8) : 1 ≤ bytesNumber xs := by
  rcases xs.eq_nil_or_concat with rfl | ⟨xs, x, rfl⟩
  · simp [bytesNumber]
  · have := bytesNumber_pos xs
    simp only [List.concat_eq_append, bytesNumber_snoc]; omega
termination_by xs.length

theorem bytesNumber_inj {xs ys : List UInt8} (h : bytesNumber xs = bytesNumber ys) : xs = ys := by
  rcases xs.eq_nil_or_concat with rfl | ⟨xs, x, rfl⟩ <;> rcases ys.eq_nil_or_concat with rfl | ⟨ys, y, rfl⟩
  · rfl
  · have := bytesNumber_pos ys
    simp only [List.concat_eq_append, bytesNumber_snoc] at h; rw [show bytesNumber [] = 1 from rfl] at h; omega
  · have := bytesNumber_pos xs
    simp only [List.concat_eq_append, bytesNumber_snoc] at h; rw [show bytesNumber [] = 1 from rfl] at h; omega
  · simp only [List.concat_eq_append, bytesNumber_snoc] at h
    have := x.toNat_lt; have := y.toNat_lt
    rw [bytesNumber_inj (xs := xs) (ys := ys) (by omega), UInt8.toNat_inj.1 (show x.toNat = y.toNat by omega)]
termination_by xs.length

/-- Two declarations have two numbers. -/
theorem nameNumber_inj {a b : String} (h : nameNumber a = nameNumber b) : a = b :=
  String.toByteArray_inj.1 (ByteArray.ext_iff.2 (Array.toList_inj.1 (bytesNumber_inj h)))

/-- A declaration's number is none of a built-in form's. -/
theorem ExactHead.number_ne (h : ExactHead) {a : String} (ha : a ≠ "") : nameNumber a ≠ h.number := by
  have hn : h.number < 256 := by cases h <;> decide
  have key : 256 ≤ nameNumber a := by
    show 256 ≤ bytesNumber a.toUTF8.data.toList
    rcases a.toUTF8.data.toList.eq_nil_or_concat with e | ⟨xs, x, e⟩
    · exact absurd (nameNumber_inj (b := "") (congrArg bytesNumber e)) ha
    · have := bytesNumber_pos xs
      rw [e, List.concat_eq_append, bytesNumber_snoc]; omega
  omega

end Proverb.CoreSpec.Kernel.Exact
