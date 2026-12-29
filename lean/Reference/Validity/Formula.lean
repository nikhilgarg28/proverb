import Proverb.CoreSpec.Kernel

/-! An interpretation of the Core proof-parameter vocabulary, directly
on the term constructors. A missing operand, the wrong variable type, or
an unsupported term has no interpretation. The judgment concerns the
meaning of generated terms on snapshots. It does not check proof terms
or assume the kernel's conversion procedure succeeds. -/
namespace Reference.Validity.Formula
open Proverb.CoreSpec.Kernel

-- spec: core.check.prim ops.by.prop
inductive Snapshot where
  | unsigned (width value : Nat)
  | signed (width : Nat) (value : Int)

-- spec: core.check.prim ops.by.prop
abbrev Env := String → Option Snapshot

-- spec: core.check.prim ops.by.prop
inductive N (σ : Env) : KTm → Nat → Prop where
  | lit : N σ (.nat n) n
  | read : σ x = some (.unsigned w v) → name = s!"u{w}.fits" →
      N σ (.app (.app (.app (.const "PSigma.fst" [1, 0]) (.const "Nat" []))
        (.const name [])) (.var x)) v
  | succ : N σ t n → N σ (.app (.const "Nat.succ" []) t) (n + 1)
  | add : N σ a x → N σ b y → N σ (.app (.app (.const "Nat.add" []) a) b) (x + y)
  | mul : N σ a x → N σ b y → N σ (.app (.app (.const "Nat.mul" []) a) b) (x * y)
  | pow : N σ a x → N σ (.app (.const "pow2" []) a) (2 ^ x)

-- spec: core.check.prim ops.by.prop
inductive Z (σ : Env) : KTm → Int → Prop where
  | ofNat : N σ t n → Z σ (.app (.const "Int.ofNat" []) t) n
  | negSucc : N σ t n → Z σ (.app (.const "Int.negSucc" []) t) (.negSucc n)
  | read : σ x = some (.signed w v) → name = s!"i{w}.fits" →
      Z σ (.app (.app (.app (.const "PSigma.fst" [1, 0]) (.const "Int" []))
        (.const name [])) (.var x)) v
  | add : Z σ a x → Z σ b y → Z σ (.app (.app (.const "Int.add" []) a) b) (x + y)
  | sub : Z σ a x → Z σ b y → Z σ (.app (.app (.const "Int.sub" []) a) b) (x - y)
  | mul : Z σ a x → Z σ b y → Z σ (.app (.app (.const "Int.mul" []) a) b) (x * y)

-- spec: core.check.prim ops.by.prop
inductive Denotes (σ : Env) : KTm → Prop → Prop where
  | le : N σ a x → N σ b y → Denotes σ (.app (.app (.const "Nat.le" []) a) b) (x ≤ y)
  | ile : Z σ a x → Z σ b y → Denotes σ (.app (.app (.const "Int.le" []) a) b) (x ≤ y)
  | ilt : Z σ a x → Z σ b y → Denotes σ (.app (.app (.const "Int.lt" []) a) b) (x < y)
  | eqN : N σ a x → N σ b y →
      Denotes σ (.app (.app (.app (.const "Eq" [1]) (.const "Nat" [])) a) b) (x = y)
  | eqZ : Z σ a x → Z σ b y →
      Denotes σ (.app (.app (.app (.const "Eq" [1]) (.const "Int" [])) a) b) (x = y)
  | and : Denotes σ a P → Denotes σ b Q →
      Denotes σ (.app (.app (.const "And" []) a) b) (P ∧ Q)
  | or : Denotes σ a P → Denotes σ b Q →
      Denotes σ (.app (.app (.const "Or" []) a) b) (P ∨ Q)
  | not : Denotes σ a P → Denotes σ (.pi a (.const "False" [])) (¬ P)

variable {σ : Env} {t u : KTm} {m n : Nat} {x y : Int} {P Q : Prop}

-- spec: core.check.prim ops.by.prop
theorem nat_unique (h : N σ t m) (g : N σ t n) : m = n := by
  generalize e : t = v at g
  induction h generalizing v n <;> cases g <;> simp_all <;> grind

-- spec: core.check.prim ops.by.prop
theorem int_unique (h : Z σ t x) (g : Z σ t y) : x = y := by
  generalize e : t = v at g
  induction h generalizing v y <;> cases g <;> simp_all <;> grind [nat_unique]

-- spec: core.check.prim ops.by.prop
theorem unique (h : Denotes σ t P) (g : Denotes σ t Q) : P ↔ Q := by
  generalize e : t = v at g
  induction h generalizing v Q <;> cases g <;> simp_all <;> grind [nat_unique, int_unique]

/-- A missing term cannot serve as a proof parameter, even for a true
proposition. A primitive needing no proof is a separate case. -/
-- spec: core.check.prim ops.by.prop
def Holds (σ : Env) (bound : Option KTm) : Prop :=
  ∃ t P, bound = some t ∧ Denotes σ t P ∧ P

-- spec: core.check.prim ops.by.prop
theorem holds_iff (h : Denotes σ t P) : Holds σ (some t) ↔ P := by
  constructor
  · rintro ⟨_, _, eq, g, ok⟩
    cases eq
    exact (unique g h).mp ok
  · exact fun ok => ⟨_, _, rfl, h, ok⟩

-- spec: core.check.prim ops.by.prop
theorem integer (σ : Env) (x : Int) : Z σ (intLit x) x := by
  cases x
  · exact .ofNat .lit
  · exact .negSucc .lit

-- spec: core.check.prim ops.by.prop
theorem read_nat {a : String} {w : Nat} (h : σ a = some (.unsigned w n)) :
    N σ (intModel w false a) n := .read h rfl

-- spec: core.check.prim ops.by.prop
theorem read_int {a : String} {w : Nat} (h : σ a = some (.signed w x)) :
    Z σ (intModel w true a) x := .read h rfl

end Reference.Validity.Formula
