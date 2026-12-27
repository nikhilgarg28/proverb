import Reference.Validity.Stage

/-! Reusable proof steps for executable traversals. A successful derivation
accounts for every input in order, including inputs with an empty output.
These combinators do not decide which language constructs are valid. -/
namespace Reference.Validity

variable {I O E : Type}

inductive Each (rel : I → O → Prop) : List I → List O → Prop where
  | nil : Each rel [] []
  | cons : rel x y → Each rel xs ys → Each rel (x :: xs) (y :: ys)

theorem bind_ok (x : Except E I) (f : I → Except E O) (y : O) :
    x >>= f = Except.ok y ↔ ∃ i, x = .ok i ∧ f i = .ok y := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem map_ok (f : I → O) (x : Except E I) (y : O) :
    (f <$> x) = .ok y ↔ ∃ i, x = .ok i ∧ f i = y := by
  cases x <;> simp [Functor.map, Except.map, eq_comm]

theorem traverse (f : I → Except E O) (rel : I → O → Prop) (xs : List I)
    (ih : ∀ x ∈ xs, ∀ y, f x = .ok y ↔ rel x y) (ys : List O) :
    xs.mapM f = .ok ys ↔ Each rel xs ys := by
  induction xs generalizing ys with
  | nil =>
    change (Except.ok [] : Except E (List O)) = .ok ys ↔ _
    rw [Except.ok.injEq]
    exact ⟨fun h => h ▸ Each.nil, fun h => by cases h; rfl⟩
  | cons x xs ind =>
    rw [List.mapM_cons, bind_ok]
    have rest := ind (fun z hz => ih z (by simp [hz]))
    simp only [bind_ok, ih x List.mem_cons_self, rest, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨y, h, zs, g, rfl⟩
      exact .cons h g
    · intro h; cases h with
      | cons a b => exact ⟨_, a, _, b, rfl⟩

end Reference.Validity
