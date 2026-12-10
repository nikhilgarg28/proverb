/-!
# Spike: can the model of a trait value be transparent?

`Any<|S: Gauge| Box<S>>` where

    trait Gauge { logic fn level(m: ModelOf<Self>) -> Nat; fn read(&self) -> (n: u32) gives(@(n === Self::level(self))); }

Three questions, each answered by what Lean accepts or rejects below.
The kernel facts this mirrors (chapter 13 kernel, branch q5jiel):
a type variable is `a : Sort 1` with `a::model : Sort 1`; a declared
inductive type must end in `Sort 1`, and each constructor field must have
sort at most 1 (`proof_kernel/inductive.rs`).
-/

/-- A logical container as the kernel admits one: parameter and result in `Type`. -/
inductive MList (A : Type) : Type
  | nil
  | cons (head : A) (tail : MList A)

/-- The logic members of `Gauge` at a model type. -/
structure GaugeLogic (Mt : Type) where
  level : Mt → Nat

/-! ## 1. The direct reading: a pair of a model type, its members and the body -/

/-- The model of `Any<|S: Gauge| Box<S>>` as a dependent pair. It is forced one universe up. -/
structure PairModel : Type 1 where
  Mt : Type
  dict : GaugeLogic Mt
  body : Mt

/--
error: Invalid universe level for field `Mt`: Field has type
  Type
at universe level
  2
which is not less than or equal to the structure's resulting universe level
  1
-/
#guard_msgs in
structure PairModelInType : Type where
  Mt : Type
  dict : GaugeLogic Mt
  body : Mt

-- 1a. `Vec<AnyGauge>`: the model is a list of such pairs. A container over `Type` rejects it.
#check_failure (MList PairModel)

-- 1b. A decorator, `struct Gauges(AnyGauge)` hidden in another `AnyGauge`
--     (RFC 0012's `Logged<AnyHandler>`): its model is in `Type 1`, a binder ranges over `Type`.
structure GaugesPairModel : Type 1 where
  inner : PairModel
#check_failure (PairModel.mk GaugesPairModel ⟨fun _ => 0⟩ ⟨⟨Nat, ⟨id⟩, 0⟩⟩)

/-! ## 2. The closed-world reading: one case per type that is ever hidden

For a fixed program the hidden types are finitely many closed types. Here:
`Point` (model `Nat`), `Logger` (model `Nat × Nat`) and the decorator
`Gauges`, whose model is the model of the trait value it wraps. The sum
over them is an ordinary inductive type in `Type`. -/

inductive AnyGauge : Type
  | point (m : Nat)
  | logger (m : Nat × Nat)
  | gauges (m : AnyGauge)

namespace AnyGauge

/-- `impl Gauge for Gauges { logic fn level(m) { let Gauges(Any::<S>(b)) = m; S::level(b) } }`,
    together with the two base implementations. -/
def level : AnyGauge → Nat
  | point m => m
  | logger m => m.1
  | gauges m => level m

-- 2a. It fits in a container, and an invariant over stored trait values can be stated.
def allAtMost (n : Nat) : MList AnyGauge → Prop
  | .nil => True
  | .cons g rest => level g ≤ n ∧ allAtMost n rest

-- 2b. The destructure as an eliminator: the body is checked for an unknown
--     model type with its members, exactly as code under `let Any::<S>(b) = m` is.
def elim {R : Type} (f : (Mt : Type) → GaugeLogic Mt → Mt → R) : AnyGauge → R
  | point m => f Nat ⟨fun m => m⟩ m
  | logger m => f (Nat × Nat) ⟨fun m => m.1⟩ m
  | gauges m => f AnyGauge ⟨level⟩ m

/-- The forwarding implementation's `level` is the destructure followed by the hidden type's `level`. -/
theorem level_is_destructure (m : AnyGauge) : level m = elim (fun _ d b => d.level b) m := by
  cases m <;> rfl

/-- The forwarding `read` contract: what the hidden `read` returns is `level` of the wrapper. -/
theorem forwarded_read (m : AnyGauge) (n : Nat) (h : n = elim (fun _ d b => d.level b) m) :
    n = level (gauges m) := by
  rw [h, ← level_is_destructure]; rfl

end AnyGauge

/-! ## 3. Why the kernel cannot simply be given the pair in `Type`

If the members are stored in the value (as section 1 does) and the pair is
forced into `Type`, a decorator puts a function *from* the type inside the
type. Lean rejects it; no set can interpret it (Cantor). So the members
must be determined by the hidden type, not carried beside the value. -/

/-- error: (kernel) arg #1 of 'StoredDict.gauges' has a non positive occurrence of the datatypes being declared -/
#guard_msgs in
inductive StoredDict : Type
  | point (level : Nat → Nat) (m : Nat)
  | gauges (level : StoredDict → Nat) (m : StoredDict)
