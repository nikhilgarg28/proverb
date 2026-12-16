import Std

/- The machine has no dependency on the logic. One fresh block is one
   naturally aligned u32. A pointer is an opaque block identity. -/
namespace Native
abbrev Word := UInt32
structure Ptr where
  block : Nat
  deriving DecidableEq, Repr

inductive Mode where | plain | atomic
  deriving DecidableEq, Repr
inductive Cell where
  | vacant
  | value (kind : Mode) (v : Word)
  deriving DecidableEq, Repr

structure Memory where
  next : Nat
  get : Ptr → Option Cell
  fresh : ∀ p, next ≤ p.block → get p = none

def initial : Memory := ⟨0, fun _ => none, fun _ _ => rfl⟩

/-- Only allocation writes at the high-water mark. Free does not recycle
    an identity. Ordinary updates of existing cells leave next unchanged. -/
def Memory.put (m : Memory) (p : Ptr) (v : Option Cell) : Memory where
  next := max m.next (p.block + 1)
  get j := if j = p then v else m.get j
  fresh j h := by
    have diff : j ≠ p := by intro e; subst j; omega
    simp [diff, m.fresh j (by omega)]

inductive Op where
  | alloc
  | init (p : Ptr) (kind : Mode) (v : Word)
  | load (p : Ptr) (kind : Mode)
  | store (p : Ptr) (kind : Mode) (v : Word)
  | take (p : Ptr) (kind : Mode)
  | free (p : Ptr)
  | fetchAdd (p : Ptr) (delta : Word)
  | cas (p : Ptr) (expected desired : Word)
  deriving Repr

/-- A load, take or RMW returns a word. CAS returns the observed word.
    There is no fabricated pointer result on instructions other than alloc. -/
abbrev Reply : Op → Type
  | .alloc => Ptr
  | .init .. | .store .. | .free .. => Unit
  | _ => Word

/-- One SC step. None is a fault. The hardware can perform conflicting
    ordinary stores. A separate proof must exclude such programs. -/
def exec (m : Memory) : (op : Op) → Option (Reply op × Memory)
  | .alloc =>
    let p := Ptr.mk m.next
    some (p, m.put p (some .vacant))
  | .init p k w =>
    if m.get p = some .vacant then some ((), m.put p (some (.value k w))) else none
  | .load p k => do
    let some (.value kind w) := m.get p | none
    if kind = k then some (w,m) else none
  | .store p k w => do
    let some (.value kind _) := m.get p | none
    if kind = k then some ((),m.put p (some (.value k w))) else none
  | .take p k => do
    let some (.value kind w) := m.get p | none
    if kind = k then some (w,m.put p (some .vacant)) else none
  | .free p =>
    if m.get p = some .vacant then some ((),m.put p none) else none
  | .fetchAdd p d => do
    let some (.value .atomic v) := m.get p | none
    some (v,m.put p (some (.value .atomic (v + d))))
  | .cas p e d => do
    let some (.value .atomic v) := m.get p | none
    some (v,if v = e then m.put p (some (.value .atomic d)) else m)

/-- A thread's continuation holds its local values. Both children of a
    fork can step independently until the join consumes both results. -/
inductive Code where
  | done (v : Word)
  | fault
  | call (op : Op) (next : Reply op → Code)
  | fork (left right : Code) (join : Word → Word → Code)

structure MachineState where
  mem : Memory
  threads : Code

def resume (m : Memory) (op : Op) (k : Reply op → Code) : MachineState :=
  match exec m op with
  | some (v,m') => ⟨m',k v⟩
  | none => ⟨m,.fault⟩

/-- Interleaving semantics, including nested forks. No per-thread
    permissions or checks occur during execution. -/
inductive Step : MachineState → MachineState → Prop where
  | instr (m op k) : Step ⟨m,.call op k⟩ (resume m op k)
  | left {m m' l l' r k} : Step ⟨m,l⟩ ⟨m',l'⟩ →
      Step ⟨m,.fork l r k⟩ ⟨m',.fork l' r k⟩
  | right {m m' l r r' k} : Step ⟨m,r⟩ ⟨m',r'⟩ →
      Step ⟨m,.fork l r k⟩ ⟨m',.fork l r' k⟩
  | join (m a b k) : Step ⟨m,.fork (.done a) (.done b) k⟩ ⟨m,k a b⟩

inductive Steps : MachineState → MachineState → Prop where
  | refl (s) : Steps s s
  | next {s t u} : Step s t → Steps t u → Steps s u

end Native

namespace Native

/-- Conflicts matter even if the written bits do not change. A fresh
    allocation cannot target an existing cell. take/free need solitude. -/
inductive Access where | read | exclusive | atomic
  deriving DecidableEq, Repr

def Access.together (a b : Access) : Prop :=
  (a = .read ∧ b = .read) ∨ (a = .atomic ∧ b = .atomic)

def touch : Op → Option (Ptr × Access)
  | .alloc => none
  | .load p .plain => some (p,.read)
  | .load p .atomic | .store p .atomic _ | .fetchAdd p _ | .cas p _ _ => some (p,.atomic)
  | .init p .. | .take p .. | .free p | .store p .plain _ => some (p,.exclusive)

/-- An instruction that could be scheduled next in this subtree. -/
inductive Ready : Code → Ptr → Access → Prop where
  | call {op k p a} : touch op = some (p,a) → Ready (.call op k) p a
  | left {x y k p a} : Ready x p a → Ready (.fork x y k) p a
  | right {x y k p a} : Ready y p a → Ready (.fork x y k) p a

def RaceFree : Code → Prop
  | .fork x y _ => RaceFree x ∧ RaceFree y ∧
      ∀ p a b, Ready x p a → Ready y p b → Access.together a b
  | _ => True

end Native
