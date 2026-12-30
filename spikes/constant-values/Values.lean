/-
When does every constant of a program have a value (RFC 0138)?

A constant of a type is found by its number `m`. The model has one trait: a
trait of a real program is a part of its numbers. So a supertrait's constants
are more numbers of the same type. The size of a type is one more number, which
uses the sizes of its fields, and so is a logic fn, which uses what its body names.
-/
namespace ConstantValues

/-- A type in a body: a constructor with its arguments, or `T_i::j1::j2..`, an
associated type of a parameter, which is unknown there (`T_i` itself when the
path is empty). -/
inductive Ty where
  | unknown (param : Nat) (path : List Nat)
  | con (c : Nat) (args : Nat → Ty)

/-- The right side of `type N = ..;` in the implementation for a constructor.
It names a parameter or an associated type of one, and no longer path
(RFC 0099, `core.check.impl.founded.assoc`). -/
inductive Assoc where
  | param (i : Nat)
  | proj (i j : Nat)
  | con (c : Nat) (args : Nat → Assoc)

/-- One implementation for each constructor `c`. -/
structure Program where
  /-- its associated type `j`, which the trait bounds by the trait itself -/
  assoc : Nat → Nat → Assoc
  /-- the constants that its constant `m` names, each with its type -/
  uses : Nat → Nat → List (Ty × Nat)
  /-- its constant `m`, from the values of those -/
  value : Nat → Nat → List Nat → Nat

def Assoc.fill (arg : Nat → Ty) (next : Nat → Nat → Ty) : Assoc → Ty
  | param i => arg i
  | proj i j => next i j
  | con c args => .con c fun i => (args i).fill arg next

variable (P : Program)

/-- `<t>::j`, worked out. -/
def next : Ty → Nat → Ty
  | .unknown i path, j => .unknown i (path ++ [j])
  | .con c args, j => (P.assoc c j).fill args fun i k => next (args i) k

/-- `<t>::j1::j2..` -/
def walk (t : Ty) (path : List Nat) : Ty := path.foldl (next P) t

/-- `t` with the arguments `a` in place. -/
def inst (a : Nat → Ty) : Ty → Ty
  | .unknown i path => walk P (a i) path
  | .con c args => .con c fun i => inst a (args i)

/-- Constant `m` of `t` can be worked out: nothing on the way leads back or goes
on forever. An unknown type's constant stays as it is. -/
inductive Works : Ty → Nat → Prop where
  | unknown : Works (.unknown i path) m
  | con : (∀ u ∈ P.uses c m, Works (inst P args u.1) u.2) → Works (.con c args) m

/-- `x` is named by the value of `y`. -/
def Names (x y : Ty × Nat) : Prop :=
  match y with
  | (.unknown _ _, _) => False
  | (.con c args, m) => ∃ u ∈ P.uses c m, x = (inst P args u.1, u.2)

theorem Works.acc (w : Works P t m) : Acc (Names P) (t, m) := by
  induction w with
  | unknown => exact ⟨_, fun _ h => h.elim⟩
  | con _ ih => exact ⟨_, fun _ ⟨u, hu, e⟩ => e ▸ ih u hu⟩

/-- **What a program needs has values that satisfy every definition at once**, if
all of it works out. `need` is what the program needs: with a constant also what
that names (`closed`). `Fact x v` is what is proved of constant `x`, such as that it
fits its type. The proof for one constant may use the facts of those that it
names, and no others (`proved`). Then all the facts are true. -/
theorem needed_have_values
    (need : Ty × Nat → Prop) (closed : ∀ x y, need y → Names P x y → need x)
    (works : ∀ t m, need (t, m) → Works P t m)
    (unknown : Nat → List Nat → Nat → Nat)
    (Fact : Ty × Nat → Nat → Prop) (known : ∀ i path m, Fact (.unknown i path, m) (unknown i path m))
    (proved : ∀ c args m (N : Ty → Nat → Nat),
      (∀ u ∈ P.uses c m, Fact (inst P args u.1, u.2) (N (inst P args u.1) u.2)) →
      Fact (.con c args, m) (P.value c m ((P.uses c m).map fun u => N (inst P args u.1) u.2))) :
    ∃ N : Ty → Nat → Nat, ∀ t m, need (t, m) → Fact (t, m) (N t m) ∧
      match t with
      | .unknown i path => N t m = unknown i path m
      | .con c args =>
        N t m = P.value c m ((P.uses c m).map fun u => N (inst P args u.1) u.2) := by
  classical
  let step (y : Ty × Nat) (rec : ∀ x, Names P x y → Nat) : Nat :=
    match y, rec with
    | (.unknown i path, m), _ => unknown i path m
    | (.con c args, m), rec =>
      P.value c m ((P.uses c m).attach.map fun u =>
        rec (inst P args u.1.1, u.1.2) ⟨u.1, u.2, rfl⟩)
  let val (x : Ty × Nat) (a : Acc (Names P) x) : Nat := a.recOn fun y _ rec => step y rec
  let N (t : Ty) (m : Nat) : Nat := if a : Acc (Names P) (t, m) then val (t, m) a else 0
  have eq : ∀ c args m, Acc (Names P) (.con c args, m) →
      N (.con c args) m = P.value c m ((P.uses c m).map fun u => N (inst P args u.1) u.2) := by
    intro c args m a
    have below : ∀ u ∈ P.uses c m, Acc (Names P) (inst P args u.1, u.2) :=
      fun u hu => a.inv ⟨u, hu, rfl⟩
    show (if a : _ then val _ a else 0) = _
    rw [dite_eq_left a]
    cases a with
    | intro _ h =>
      show P.value c m ((P.uses c m).attach.map fun u => val _ (h _ ⟨u.1, u.2, rfl⟩)) = _
      congr 1
      rw [← List.attach_map_val (l := P.uses c m) (f := fun u => N (inst P args u.1) u.2)]
      refine List.map_congr_left fun u _ => ?_
      show _ = if a : _ then val _ a else 0
      rw [dite_eq_left (below u.1 u.2)]
  refine ⟨N, fun t m h => ?_⟩
  have a := (works t m h).acc
  suffices ∀ x, Acc (Names P) x → need x → Fact x (N x.1 x.2) by
    refine ⟨this _ a h, ?_⟩
    cases t with
    | unknown i path =>
      show (if a : _ then val _ a else 0) = _
      rw [dite_eq_left a]; cases a; rfl
    | con c args => exact eq c args m a
  intro x a
  induction a with
  | intro x h ih =>
    intro hx
    obtain ⟨t, m⟩ := x
    cases t with
    | unknown i path =>
      have e : N (.unknown i path) m = unknown i path m := by
        show (if a : _ then val _ a else 0) = _
        rw [dite_eq_left ⟨_, h⟩]
      simpa [e] using known i path m
    | con c args =>
      show Fact _ (N (.con c args) m)
      rw [eq c args m ⟨_, h⟩]
      exact proved c args m N fun u hu =>
        ih _ ⟨u, hu, rfl⟩ (closed _ _ hx ⟨u, hu, rfl⟩)

#print axioms needed_have_values

/-! ## Why the arguments that a program gives must be followed

`trait Tr { const N; type Next: Tr; }` with

    impl Tr for Unit        { const N = 1;                 type Next = D<Unit>; }
    impl<T: Tr> Tr for D<T> { const N = 1;                 type Next = E<T>; }
    impl<T: Tr> Tr for E<T> { const N = T::Next::Next::N + 1;  type Next = Unit; }

`E<Unit>::N` is one more than itself. -/

def far : Program where
  assoc
    | 0, _ => .con 1 fun _ => .con 0 fun _ => .param 0
    | 1, _ => .con 2 fun _ => .param 0
    | _, _ => .con 0 fun _ => .param 0
  uses
    | 2, _ => [(.unknown 0 [0, 0], 0)]
    | _, _ => []
  value _ _ vs := vs.sum + 1

/-- With their parameters unknown, all three implementations work, and so do
the constants of the type that each gives for `Next`. -/
theorem near_passes (c : Nat) :
    ∀ path, path.length ≤ 1 → ∀ m, Works far (walk far (.con c fun i => .unknown i []) path) m := by
  have two : ∀ (args : Nat → Ty) (path : List Nat), args 0 = .unknown 0 path →
      ∀ m, Works far (.con 2 args) m := by
    intro args path h m
    refine .con fun u hu => ?_
    simp only [far, List.mem_singleton] at hu
    subst hu
    simp only [inst, h, walk, List.foldl, next]
    exact .unknown
  have rest : ∀ (c : Nat) (args : Nat → Ty), c ≠ 2 → ∀ m, Works far (.con c args) m := by
    intro c args h m
    refine .con fun u hu => ?_
    simp [far] at hu
  intro path len m
  match path, len with
  | [], _ =>
    by_cases h : c = 2
    · subst h; exact two _ [] rfl m
    · exact rest c _ h m
  | [j], _ =>
    simp only [walk, List.foldl, next, far]
    match c with
    | 0 => exact rest 1 _ (by decide) m
    | 1 => exact two _ [] rfl m
    | n + 2 => exact rest 0 _ (by decide) m

/-- No values satisfy the equations of that program. -/
theorem far_has_no_values :
    ¬ ∃ N : Ty → Nat → Nat, ∀ c args m, N (.con c args) m
        = far.value c m ((far.uses c m).map fun u => N (inst far args u.1) u.2) := by
  rintro ⟨N, h⟩
  let loop : Ty := .con 2 fun _ => .con 0 fun _ => .unknown 0 []
  have := h 2 (fun _ => .con 0 fun _ => .unknown 0 []) 0
  have e : inst far (fun _ => .con 0 fun _ => .unknown 0 []) (.unknown 0 [0, 0])
      = .con 2 fun _ => .con 0 fun _ => .unknown 0 [] := by
    simp [inst, walk, next, far, Assoc.fill]
  simp only [far, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have e' := e
  simp only [far] at e'
  rw [e'] at this
  omega

/-- A program that needs `E<Unit>::N` is refused. -/
theorem far_is_refused : ¬ Works far (.con 2 fun _ => .con 0 fun _ => .unknown 0 []) 0 := by
  intro w
  have self : Names far (.con 2 fun _ => .con 0 fun _ => .unknown 0 [], 0)
      (.con 2 fun _ => .con 0 fun _ => .unknown 0 [], 0) := by
    refine ⟨(.unknown 0 [0, 0], 0), by simp [far], ?_⟩
    simp [inst, walk, next, far, Assoc.fill]
  have irr : ∀ x, Acc (Names far) x → ¬ Names far x x := by
    intro x a
    induction a with
    | intro x _ ih => exact fun h => ih x h h
  exact irr _ w.acc self

/-! ## Two programs that must pass

    trait Int { const BITS: u32; type Unsigned: Int; }
    impl Int for u32 { const BITS = 32; type Unsigned = u32; }

    impl Cipher for Aes { const BLOCK = 16; const PADDED = Pad<Aes>::SIZE; }
    impl<C: Cipher> Sized for Pad<C> { const SIZE = C::BLOCK * 2; }

Taken as a graph of declarations, both go in a circle: `u32: Int` needs
`u32: Int`, and `PADDED` needs the implementation that it is in. -/

def int : Program where
  assoc _ _ := .con 0 fun _ => .param 0
  uses _ _ := []
  value _ _ _ := 32

theorem int_works (args : Nat → Ty) (m : Nat) : Works int (.con 0 args) m :=
  .con fun u hu => by simp [int] at hu

/-- `Aes` is 0, `Pad` 1; `BLOCK` is 0, `PADDED` 1, `SIZE` 2. -/
def cipher : Program where
  assoc _ _ := .con 0 fun _ => .param 0
  uses
    | 0, 1 => [(.con 1 fun _ => .con 0 fun _ => .unknown 0 [], 2)]
    | 1, 2 => [(.unknown 0 [], 0)]
    | _, _ => []
  value
    | 0, 0, _ => 16
    | 1, 2, vs => vs.sum * 2
    | _, _, vs => vs.sum

theorem cipher_works : Works cipher (.con 0 fun i => .unknown i []) 1 := by
  refine .con fun u hu => ?_
  simp only [cipher, List.mem_singleton] at hu
  subst hu
  refine .con fun u hu => ?_
  simp only [cipher, List.mem_singleton] at hu
  subst hu
  refine .con fun u hu => ?_
  simp [cipher] at hu

end ConstantValues
