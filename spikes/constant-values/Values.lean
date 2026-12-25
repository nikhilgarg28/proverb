/-
Does every constant of a checked program have a value (RFC 0138)?

A constant of a type is found by its number `m`. The model has one trait: a
trait of a real program is a part of its numbers. So a supertrait's constants
are more numbers of the same type, and the size of a type is one more number,
which uses the sizes of its fields.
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

/-- Every constant works out of `t` and of all that its bounds reach. -/
def Good (t : Ty) : Prop := ∀ path m, Works P (walk P t path) m

/-- The check made where an implementation is declared, with its own parameters
unknown. -/
def Checked (c : Nat) : Prop := Good P (.con c fun i => .unknown i [])

theorem inst_fill (a : Nat → Ty) (arg : Nat → Ty) (nx : Nat → Nat → Ty) (d : Assoc) :
    inst P a (d.fill arg nx)
      = d.fill (fun i => inst P a (arg i)) (fun i j => inst P a (nx i j)) := by
  induction d with
  | param i => rfl
  | proj i j => rfl
  | con c args ih => simp only [Assoc.fill, inst]; congr 1; funext i; exact ih i

theorem next_inst (a : Nat → Ty) (t : Ty) (j : Nat) :
    next P (inst P a t) j = inst P a (next P t j) := by
  induction t generalizing j with
  | unknown i path => simp [inst, next, walk, List.foldl_append]
  | con c args ih =>
    simp only [inst, next, inst_fill]
    congr 1
    funext i k
    exact ih i k

theorem walk_inst (a : Nat → Ty) (t : Ty) (path : List Nat) :
    walk P (inst P a t) path = inst P a (walk P t path) := by
  induction path generalizing t with
  | nil => rfl
  | cons j path ih => simp only [walk, List.foldl_cons, next_inst] at *; exact ih _

theorem inst_inst (a b : Nat → Ty) (t : Ty) :
    inst P a (inst P b t) = inst P (fun i => inst P a (b i)) t := by
  induction t with
  | unknown i path => simp only [inst, walk_inst]
  | con c args ih => simp only [inst]; congr 1; funext i; exact ih i

/-- What works with a parameter unknown works for every argument that is good. -/
theorem Works.inst (a : Nat → Ty) (good : ∀ i, Good P (a i)) (w : Works P t m) :
    Works P (ConstantValues.inst P a t) m := by
  induction w with
  | unknown => exact good _ _ _
  | con _ ih =>
    refine .con fun u hu => ?_
    have := ih u hu
    rwa [inst_inst] at this

/-- **If every implementation passes its check, every constant of every type
works out**, whatever types a program goes on to form. -/
theorem all_good (ok : ∀ c, Checked P c) (t : Ty) : Good P t := by
  induction t with
  | unknown i path =>
    intro q m
    have : walk P (.unknown i path) q = .unknown i (path ++ q) := by
      induction q generalizing path with
      | nil => simp [walk]
      | cons j q ih => simp only [walk, List.foldl_cons, next] at *; rw [ih]; simp
    rw [this]; exact .unknown
  | con c args ih =>
    intro q m
    have : Ty.con c args = inst P args (.con c fun i => .unknown i []) := by
      simp [inst, walk]
    rw [this, walk_inst]
    exact (ok c q m).inst P args ih

/-- `x` is named by the value of `y`. -/
def Names (x y : Ty × Nat) : Prop :=
  match y with
  | (.unknown _ _, _) => False
  | (.con c args, m) => ∃ u ∈ P.uses c m, x = (inst P args u.1, u.2)

theorem Works.acc (w : Works P t m) : Acc (Names P) (t, m) := by
  induction w with
  | unknown => exact ⟨_, fun _ h => h.elim⟩
  | con _ ih => exact ⟨_, fun _ ⟨u, hu, e⟩ => e ▸ ih u hu⟩

/-- So there are values for which every constant equals its definition, for
all types at once and for any choice of the unknown ones. Whatever is proved from
those equations is true of these values: they prove nothing false. -/
theorem has_values (ok : ∀ c, Checked P c) (unknown : Nat → List Nat → Nat → Nat) :
    ∃ N : Ty → Nat → Nat,
      (∀ i path m, N (.unknown i path) m = unknown i path m) ∧
      ∀ c args m, N (.con c args) m
        = P.value c m ((P.uses c m).map fun u => N (inst P args u.1) u.2) := by
  have wf : WellFounded (Names P) := ⟨fun (t, m) => (all_good P ok t [] m).acc⟩
  let step (y : Ty × Nat) (rec : ∀ x, Names P x y → Nat) : Nat :=
    match y, rec with
    | (.unknown i path, m), _ => unknown i path m
    | (.con c args, m), rec =>
      P.value c m ((P.uses c m).attach.map fun u =>
        rec (inst P args u.1.1, u.1.2) ⟨u.1, u.2, rfl⟩)
  refine ⟨fun t m => wf.fix step (t, m), fun i path m => ?_, fun c args m => ?_⟩
  · show wf.fix step _ = _
    rw [wf.fix_eq]
  · show wf.fix step _ = _
    rw [wf.fix_eq]
    show P.value c m _ = _
    congr 1
    exact List.attach_map_val (l := P.uses c m)
      (f := fun u => wf.fix step (inst P args u.1, u.2))

#print axioms all_good
#print axioms has_values

/-! ## The check must follow the bounds to the end

`trait Tr { const N; type Next: Tr; }` with

    impl Tr for Unit        { const N = 1;                 type Next = D<Unit>; }
    impl<T: Tr> Tr for D<T> { const N = 1;                 type Next = E<T>; }
    impl<T: Tr> Tr for E<T> { const N = T::Next::Next::N + 1;  type Next = Unit; }

`E<Unit>::N` is one more than itself. -/

def unit : Ty := .con 0 fun _ => .unknown 0 []

def far : Program where
  assoc
    | 0, _ => .con 1 fun _ => .con 0 fun _ => .param 0
    | 1, _ => .con 2 fun _ => .param 0
    | _, _ => .con 0 fun _ => .param 0
  uses
    | 2, _ => [(.unknown 0 [0, 0], 0)]
    | _, _ => []
  value _ _ vs := vs.sum + 1

/-- Each implementation works by itself, and so do the constants of the type
that it gives for `Next`. -/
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

/-- The whole check refuses it, at `Unit`. -/
theorem far_is_refused : ¬ ∀ c, Checked far c := fun ok =>
  far_has_no_values <|
    let ⟨N, _, h⟩ := has_values far ok fun _ _ _ => 0
    ⟨N, h⟩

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

theorem int_passes (c : Nat) : Checked int c := by
  have one : ∀ (c : Nat) args m, Works int (.con c args) m :=
    fun c args m => .con fun u hu => by simp [int] at hu
  have all : ∀ path c args m, Works int (walk int (.con c args) path) m := by
    intro path
    induction path with
    | nil => exact one
    | cons j path ih => intro c args m; exact ih 0 _ m
  exact fun path m => all path c _ m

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
