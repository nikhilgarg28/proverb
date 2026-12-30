/-
Two cases that `Values.lean` leaves out (RFC 0213).

- Logic fns that call themselves or each other. A group of them is one
  definition: the kernel has checked that it has a solution, whatever the
  things outside it are.
- A type's argument may be a constant, `Buf<C::BLOCK>`. Two instances are the
  same if the constants have the same value, so what an instance is depends on
  values.

Both follow from one statement about things that name things.
-/
namespace Groups

variable {X V G : Type}

/-- What a program needs, as things `x : X`, each in a group. -/
structure Needs (X V G : Type) where
  need : X → Prop
  group : X → G
  /-- `Names x y`: the definition of `y` names `x` -/
  Names : X → X → Prop
  /-- the definition of `x` holds for these values -/
  Holds : X → (X → V) → Prop
  Fact : X → V → Prop

variable (P : Needs X V G)

/-- Group `g` names a member of another group `h`. -/
def Needs.Below (h g : G) : Prop :=
  h ≠ g ∧ ∃ x y, P.need y ∧ P.Names x y ∧ P.group x = h ∧ P.group y = g

/-- **What a program needs has values that satisfy every definition at once.** -/
theorem needed_have_values [Inhabited V]
    (closed : ∀ x y, P.need y → P.Names x y → P.need x)
    -- the walk has found no circle between groups, and it ends
    (works : ∀ y, P.need y → Acc P.Below (P.group y))
    -- a definition reads only what it names, and itself
    (reads : ∀ y N N', N y = N' y → (∀ x, P.Names x y → N x = N' x) → P.Holds y N → P.Holds y N')
    -- each group has a solution, given anything outside it whose facts are true
    (solved : ∀ g (N : X → V),
      (∀ x y, P.need y → P.group y = g → P.Names x y → P.group x ≠ g → P.Fact x (N x)) →
      ∃ N', (∀ x, P.group x ≠ g → N' x = N x) ∧
        ∀ y, P.need y → P.group y = g → P.Holds y N' ∧ P.Fact y (N' y)) :
    ∃ N : X → V, ∀ y, P.need y → P.Holds y N ∧ P.Fact y (N y) := by
  classical
  -- a solution of one group, given those of the groups below it
  let sol (g : G) (rec : ∀ h, P.Below h g → X → V) : X → V :=
    let N x := if h : P.Below (P.group x) g then rec _ h x else default
    if h : ∃ N', (∀ x, P.group x ≠ g → N' x = N x) ∧
        ∀ y, P.need y → P.group y = g → P.Holds y N' ∧ P.Fact y (N' y)
    then h.choose else default
  let val (g : G) (a : Acc P.Below g) : X → V := a.recOn fun g _ rec => sol g rec
  let N (x : X) : V := if a : Acc P.Below (P.group x) then val _ a x else default
  refine ⟨N, ?_⟩
  suffices ∀ g, Acc P.Below g → ∀ y, P.need y → P.group y = g → P.Holds y N ∧ P.Fact y (N y) from
    fun y hy => this _ (works y hy) y hy rfl
  intro g a
  induction a with
  | intro g h ih =>
    let O (x : X) : V := if P.Below (P.group x) g then N x else default
    have ex := solved g O fun x y hy e nx ne => by
      have b : P.Below (P.group x) g := ⟨ne, x, y, hy, nx, rfl, e⟩
      show P.Fact x (if _ then _ else _)
      rw [ite_eq_left b]
      exact (ih _ b x (closed _ _ hy nx) rfl).2
    have same : ∀ x, (if b : P.Below (P.group x) g then val _ (h _ b) x else default) = O x := by
      intro x
      by_cases b : P.Below (P.group x) g
      · simp only [O, N, dite_eq_left b, ite_eq_left b, dite_eq_left (h _ b)]
      · simp only [O, dite_eq_right b, ite_eq_right b]
    have inside : ∀ x, P.group x = g → N x = ex.choose x := by
      intro x e
      subst e
      show (if a : _ then val _ a x else default) = _
      rw [dite_eq_left ⟨_, h⟩]
      show sol _ (fun h' b => val h' (h _ b)) x = _
      simp only [sol, same]
      rw [dite_eq_left ex]
    intro y hy e
    obtain ⟨out, good⟩ := ex.choose_spec
    obtain ⟨holds, fact⟩ := good y hy e
    refine ⟨reads y _ _ (inside y e).symm (fun x nx => ?_) holds, inside y e ▸ fact⟩
    by_cases ex' : P.group x = g
    · exact (inside x ex').symm
    · have b : P.Below (P.group x) g := ⟨ex', x, y, hy, nx, rfl, e⟩
      rw [out x ex']
      simp only [O, ite_eq_left b]

#print axioms needed_have_values

/-! ## Constants as arguments of types -/

/-- What a definition writes to name something: `Buf<C::BLOCK>` is the head
`Buf<_>`, and what it writes in the hole names a constant. -/
inductive Ref (H : Type) where
  | mk (head : H) (n : Nat) (holes : Fin n → Ref H)

/-- `r` is a constant in an argument of `w`, or in an argument in one. -/
inductive Ref.In {H : Type} : Ref H → Ref H → Prop where
  | hole {holes : Fin n → Ref H} (i : Fin n) : In (holes i) (.mk h n holes)
  | deeper {holes : Fin n → Ref H} (i : Fin n) : In r (holes i) → In r (.mk h n holes)

/-- Which thing `w` names, if constants have the values `N`. `close` puts values
in the holes, so `Buf<_>` with 5 can be the same as `Buf<5>`. -/
def Ref.at {H : Type} (close : H → (n : Nat) → (Fin n → V) → X) (N : X → V) : Ref H → X
  | .mk h n holes => close h n fun i => N ((holes i).at close N)

structure Program (X V G H : Type) where
  need : X → Prop
  group : X → G
  close : H → (n : Nat) → (Fin n → V) → X
  /-- what the definition of `x` writes -/
  writes : X → Ref H → Prop
  /-- the definition of `x`: for these values of what it writes, `x` may be `v` -/
  Def : X → (Ref H → V) → V → Prop
  Fact : X → V → Prop
  /-- the values that the compiler hands over, and for which constants -/
  table : X → V
  tabled : X → Prop

variable {H : Type} (Q : Program X V G H)

/-- What `w` names, by the table. -/
def Program.at (w : Ref H) : X := w.at Q.close Q.table

/-- The walk works with the table: the definition of `y` names what it writes and
every constant in an argument there. -/
def Program.needs : Needs X V G where
  need := Q.need
  group := Q.group
  Names x y := ∃ w, Q.writes y w ∧ (x = Q.at w ∨ ∃ r, r.In w ∧ x = Q.at r)
  Holds y N := Q.Def y (fun w => N (Q.at w)) (N y)
  Fact := Q.Fact

/-- **The same with constants as arguments**, where each argument has the value
that its constant has. The table is not trusted: `checked` says that the
kernel has worked each entry out from the definitions, reading other entries
only below it. -/
theorem have_values_with_arguments [Inhabited V]
    (closed : ∀ x y, Q.need y → Q.needs.Names x y → Q.need x)
    (works : ∀ y, Q.need y → Acc Q.needs.Below (Q.group y))
    (reads : ∀ y f f' v, (∀ w, Q.writes y w → f w = f' w) → Q.Def y f v → Q.Def y f' v)
    (solved : ∀ g (N : X → V),
      (∀ x y, Q.need y → Q.group y = g → Q.needs.Names x y → Q.group x ≠ g → Q.Fact x (N x)) →
      ∃ N', (∀ x, Q.group x ≠ g → N' x = N x) ∧
        ∀ y, Q.need y → Q.group y = g → Q.needs.Holds y N' ∧ Q.Fact y (N' y))
    -- an instance is known only if the constants in its arguments are in the table
    (known : ∀ y w r, Q.need y → Q.writes y w → r.In w → Q.tabled (Q.at r))
    (checked : ∀ c, Q.need c → Q.tabled c → ∀ N, (∀ y, Q.need y → Q.needs.Holds y N) →
      (∀ x, Q.need x → Q.tabled x → Q.needs.Below (Q.group x) (Q.group c) → N x = Q.table x) →
      N c = Q.table c) :
    ∃ N : X → V, ∀ y, Q.need y →
      Q.Def y (fun w => N (w.at Q.close N)) (N y) ∧ Q.Fact y (N y) := by
  obtain ⟨N, good⟩ := needed_have_values Q.needs closed works
    (fun y N N' e names h => by
      have h' := reads y _ _ _ (fun w hw => names _ ⟨w, hw, .inl rfl⟩) h
      show Q.Def y _ (N' y)
      rw [← e]; exact h')
    solved
  have right : ∀ g, Acc Q.needs.Below g → ∀ c, Q.need c → Q.tabled c → Q.group c = g →
      N c = Q.table c := by
    intro g a
    induction a with
    | intro g _ ih =>
      rintro c hc tc rfl
      exact checked c hc tc N (fun y hy => (good y hy).1) fun x hx tx b => ih _ b x hx tx rfl
  refine ⟨N, fun y hy => ⟨?_, (good y hy).2⟩⟩
  refine reads y _ _ _ (fun w hw => ?_) (good y hy).1
  suffices ∀ w : Ref H, (∀ r, r.In w → N (Q.at r) = Q.table (Q.at r)) → Q.at w = w.at Q.close N by
    show N (Q.at w) = _
    rw [this w fun r hr => right _ (works _ (closed _ y hy ⟨w, hw, .inr ⟨r, hr, rfl⟩⟩)) _
      (closed _ y hy ⟨w, hw, .inr ⟨r, hr, rfl⟩⟩) (known y w r hy hw hr) rfl]
  intro w
  induction w with
  | mk h n holes ih =>
    intro hr
    show Q.close h n _ = Q.close h n _
    congr 1
    funext i
    rw [← ih i fun r h => hr r (.deeper i h)]
    exact (hr _ (.hole i)).symm

#print axioms have_values_with_arguments

end Groups
