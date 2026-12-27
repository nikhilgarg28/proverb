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

/-- A successful guarded continuation establishes its premise and result. -/
theorem guard_success {c : Prop} [Decidable c] {err : E} {next : Except E O} {o : O} :
    (if c then next else .error err) = .ok o ↔ c ∧ next = .ok o := by
  split <;> simp_all

theorem exclude_success {c : Prop} [Decidable c] {err : E} {next : Except E O} {o : O} :
    (if c then .error err else next) = .ok o ↔ ¬c ∧ next = .ok o := by
  split <;> simp_all

/-- Successful traversal visits every element when the body never
breaks out of the loop. Errors can still terminate the traversal. -/
theorem visits {A E : Type} (xs : List A)
    (step : A → PUnit → Except E (ForInStep PUnit))
    (continues : ∀ x ∈ xs, step x () ≠ .ok (.done ()))
    (ok : forIn xs () step = .ok ()) :
    ∀ x ∈ xs, step x () = .ok (.yield ()) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons, bind_ok] at ok
    obtain ⟨s, head, rest⟩ := ok
    cases s with
    | done => exact (continues x (by simp) head).elim
    | yield => exact List.forall_mem_cons.mpr ⟨head, ih (fun y m => continues y (by simp [m])) rest⟩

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

variable {Label : Type} {label : E → Label} {code : Label}

-- plumbing: retain a chosen observation of an exception
def Stops (project : E → Label) (x : Except E I) (code : Label) : Prop :=
  ∃ e, x = .error e ∧ project e = code

theorem Stops.bind {x : Except E I} {f : I → Except E O} :
    Stops label (x >>= f) code ↔
      Stops label x code ∨ ∃ v, x = .ok v ∧ Stops label (f v) code := by
  cases x <;> simp [Stops, Bind.bind, Except.bind]

theorem Stops.wrap {x : Except E I} {f : I → O} :
    Stops label (x >>= fun a => pure (f a)) code ↔ Stops label x code := by
  rw [Stops.bind]
  simp [Stops, pure, Except.pure]

theorem Stops.fail {e : E} :
    Stops label (throw e : Except E I) code ↔ code = label e := by
  change Stops label (Except.error e : Except E I) code ↔ _
  simp [Stops, eq_comm]

theorem Stops.observed {x : Except E I} :
    x.mapError label = .error code ↔ Stops label x code := by
  cases x <;> simp [Stops, Except.mapError]

theorem observed_ok {x : Except E I} {y : I} :
    x.mapError label = .ok y ↔ x = .ok y := by
  cases x <;> simp [Except.mapError]

end Reference.Validity
