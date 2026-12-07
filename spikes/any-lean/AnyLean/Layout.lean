/-
`gen.any.layout` and `gen.any.layout.marker`.

Question: if every `#[derive(LayoutIndependent(P))]` is checked against the
declaration's own fields, is the size of a body that mentions a binder only
in declared positions really the same for every hidden type?

Declarations take two type parameters (0 and 1) to keep the syntax small.
Size is computed with fuel, since declarations may refer to each other.
`ptr` is the built-in `Ptr`; `erased` is a proof, permission or logical
field, which has no runtime size.
-/

namespace AnyLean.Layout

inductive LTy where
  | word
  | param (p : Nat)
  | ptr (t : LTy)
  | erased (t : LTy)
  | app (d : Nat) (a b : LTy)

structure Decl where
  fields : List LTy
  li : Nat → Prop     -- parameters the declaration says are layout independent

abbrev Decls := Nat → Decl

def sumOpt : List (Option Nat) → Option Nat
  | [] => some 0
  | x :: xs => match x, sumOpt xs with
    | some a, some b => some (a + b)
    | _, _ => none

/-- Arguments for a declaration's parameters 0 and 1. -/
def args (s0 s1 : Option Nat) : Nat → Option Nat :=
  fun p => if p = 0 then s0 else if p = 1 then s1 else none

def size (D : Decls) : Nat → (Nat → Option Nat) → LTy → Option Nat
  | 0, _, _ => none
  | _ + 1, _, .word => some 1
  | _ + 1, σ, .param p => σ p
  | _ + 1, _, .ptr _ => some 1
  | _ + 1, _, .erased _ => some 0
  | n + 1, σ, .app d a b =>
    sumOpt ((D d).fields.map (size D n (args (size D n σ a) (size D n σ b))))

/-- `j` occurs only in positions a declaration marks layout independent
(or under `Ptr`, or in erased fields). -/
def OnlyLI (D : Decls) (j : Nat) : LTy → Prop
  | .word => True
  | .param p => p ≠ j
  | .ptr _ => True
  | .erased _ => True
  | .app d a b => (OnlyLI D j a ∨ (D d).li 0) ∧ (OnlyLI D j b ∨ (D d).li 1)

/-- `gen.any.layout.marker`: every declared marker is checked against the
declaration's own fields. -/
def WellMarked (D : Decls) : Prop :=
  ∀ d i, (D d).li i → ∀ f, f ∈ (D d).fields → OnlyLI D i f

theorem size_indep (D : Decls) (hD : WellMarked D) :
    ∀ (n : Nat) (S : Nat → Prop) (t : LTy) (σ σ' : Nat → Option Nat),
      (∀ j, S j → OnlyLI D j t) → (∀ p, ¬ S p → σ p = σ' p) →
      size D n σ t = size D n σ' t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; rfl
  | succ n ih =>
    intro S t σ σ' ht hσ
    cases t with
    | word => rfl
    | ptr _ => rfl
    | erased _ => rfl
    | param p =>
      simp only [size]
      apply hσ
      intro hs
      exact (ht p hs) rfl
    | app d a b =>
      simp only [size]
      congr 1
      apply List.map_congr_left
      intro f hf
      classical
      let S' : Nat → Prop := fun i =>
        (i = 0 ∧ ¬ ∀ j, S j → OnlyLI D j a) ∨ (i = 1 ∧ ¬ ∀ j, S j → OnlyLI D j b)
      apply ih S' f
      · intro i hi
        apply hD d i _ f hf
        rcases hi with ⟨rfl, hna⟩ | ⟨rfl, hnb⟩
        · obtain ⟨j, hj⟩ := Classical.not_forall.mp hna
          obtain ⟨hs, hn⟩ := Classical.not_imp.mp hj
          exact (ht j hs).1.resolve_left hn
        · obtain ⟨j, hj⟩ := Classical.not_forall.mp hnb
          obtain ⟨hs, hn⟩ := Classical.not_imp.mp hj
          exact (ht j hs).2.resolve_left hn
      · intro p hp
        simp only [S', not_or, not_and, Decidable.not_not] at hp
        obtain ⟨h0, h1⟩ := hp
        simp only [args]
        split
        · rename_i hp0
          exact ih S a σ σ' (h0 hp0) hσ
        · split
          · rename_i hp1
            exact ih S b σ σ' (h1 hp1) hσ
          · rfl

/-- `gen.any.layout`: a body that mentions the binder `j` only in declared
positions has one size whatever the hidden type is. -/
theorem body_layout_independent {D : Decls} (hD : WellMarked D) {j : Nat} {t : LTy}
    (ht : OnlyLI D j t) (n : Nat) (s s' : Option Nat) (σ : Nat → Option Nat) :
    size D n (fun p => if p = j then s else σ p) t =
      size D n (fun p => if p = j then s' else σ p) t := by
  apply size_indep D hD n (· = j) t
  · intro i hi; subst hi; exact ht
  · intro p hp; simp [hp]

/-- A declared marker means what it says: the argument in that position
does not change the size. -/
theorem marker_sound {D : Decls} (hD : WellMarked D) {d : Nat} (h0 : (D d).li 0)
    (n : Nat) (σ : Nat → Option Nat) (a a' b : LTy) :
    size D n σ (.app d a b) = size D n σ (.app d a' b) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [size]
    congr 1
    apply List.map_congr_left
    intro f hf
    apply size_indep D hD n (· = 0) f
    · intro i hi; subst hi; exact hD d 0 h0 f hf
    · intro p hp; simp [args, hp]

/-! ## Examples -/

def emptyDecl : Decl := ⟨[], fun _ => False⟩

/-- `Vec<T>` (pointer, length, capacity), `Handle<T>` (an address and an
erased points-to), and `Wrap<T> { v: Vec<T> }`, all declaring parameter 0. -/
def good : Decls
  | 0 => ⟨[.ptr (.param 0), .word, .word], (· = 0)⟩
  | 1 => ⟨[.word, .erased (.param 0)], (· = 0)⟩
  | 2 => ⟨[.app 0 (.param 0) .word], (· = 0)⟩
  | _ => emptyDecl

theorem good_wellMarked : WellMarked good := by
  intro d i hli f hf
  match d with
  | 0 => simp [good] at hli hf; subst hli; rcases hf with rfl | rfl | rfl <;> simp [OnlyLI]
  | 1 => simp [good] at hli hf; subst hli; rcases hf with rfl | rfl <;> simp [OnlyLI]
  | 2 => simp [good] at hli hf; subst hli; subst hf; simp [OnlyLI, good]
  | _ + 3 => simp [good, emptyDecl] at hli

/-- `Any<|S: Show| Wrap<S>>`: the body is accepted. -/
example : OnlyLI good 0 (.app 2 (.param 0) .word) := by simp [OnlyLI, good]

/-- `struct Inline<T> { x: T }` with a false `LayoutIndependent(T)`. -/
def bad : Decls
  | 0 => ⟨[.ptr (.param 0), .word, .word], (· = 0)⟩
  | 1 => ⟨[.param 0], (· = 0)⟩
  | _ => emptyDecl

theorem bad_rejected : ¬ WellMarked bad := by
  intro h
  exact (h 1 0 rfl (.param 0) (by simp [bad])) rfl

/-- Unchecked, the false marker would let `Any<|S| Inline<S>>` hold values
of different sizes: `Inline<word>` is one word, `Inline<Vec<word>>` three. -/
example : size bad 3 (fun _ => none) (.app 1 .word .word) = some 1 ∧
    size bad 3 (fun _ => none) (.app 1 (.app 0 .word .word) .word) = some 3 := by
  constructor <;> rfl

end AnyLean.Layout
