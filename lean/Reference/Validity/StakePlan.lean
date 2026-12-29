import Reference.Validity.StakeStore
import Reference.Validity.Traversal

/-! Semantic operands are resolved in the current ownership context.
Offsets index live occurrences at one asset. Every command belongs
to one charter. The candidate result is private until the required
proof has been supplied. No operation tests equality on the carrier. -/
namespace Reference.Validity.StakePlan
open Proverb Proverb.Charter StakeStore

variable {R : Type}

-- spec: perm.rules
structure Ref where
  key : Nat
  slot : Nat
  deriving DecidableEq

-- spec: perm.rules
inductive Call (R : Type) where
  | create (v : R)
  | split (whole : Ref) (a b : R)
  | join (left right : Ref)
  | validate (share : Ref)
  | update (old : Ref) (v : R)
  | oneOrTwo (left right : Ref)

-- spec: perm.rules
inductive Need (R : Type) where
  | free
  | valid (v : R)
  | whole (old a b : R)
  | frame (old new : R)

-- spec: perm.rules
inductive Result (R : Type) where
  | created (atKey : Nat) (v : R)
  | split (key : Nat) (left right : R)
  | joined (key : Nat) (a b result : R)
  | validated (v : R)
  | updated (key : Nat) (v : R)
  | alternatives (a b : R)

-- spec: perm.rules
structure Outcome (R : Type) where
  store : State R
  value : Result R

-- spec: perm.rules
structure Plan (R : Type) where
  need : Need R
  out : Outcome R

-- spec: perm.rules
def read (s : State R) (p : Ref) : Except Unit R :=
  match (s.pool p.key)[p.slot]? with
  | some x => .ok x
  | none => .error ()

-- spec: perm.rules
theorem found (s : State R) (p : Ref) (v : R) :
    read s p = .ok v ↔ (s.pool p.key)[p.slot]? = some v := by
  unfold read; cases (s.pool p.key)[p.slot]? <;> simp

variable [Charter R]

-- spec: perm.charter.empty perm.rules
def Holds : Need R → Prop
  | .free => True
  | .valid v => valid v
  | .whole old a b => old = join a b
  | .frame a b => ∀ f, valid (join a f) → valid (join b f)

-- spec: perm.rules
def prepare (s : State R) : Call R → Except Unit (Plan R)
  | .create v => .ok ⟨.valid v,issue s v,.created s.next v⟩
  | .split p a b => do
    let v ← read s p
    let xs := (s.pool p.key).eraseIdx p.slot
    .ok ⟨.whole v a b,replace s p.key (a :: b :: xs),.split p.key a b⟩
  | .join p q => do
    if p.key = q.key ∧ p.slot ≠ q.slot then
      let x ← read s p
      let y ← read s q
      let xs := StakeOccurrence.rest (s.pool p.key) p.slot q.slot
      .ok ⟨.free,replace s p.key (join x y :: xs),.joined p.key x y (join x y)⟩
    else .error ()
  | .validate p => do
    let v ← read s p
    .ok ⟨.free,s,.validated v⟩
  | .update p v => do
    let old ← read s p
    let xs := (s.pool p.key).eraseIdx p.slot
    .ok ⟨.frame old v,replace s p.key (v :: xs),.updated p.key v⟩
  | .oneOrTwo p q => do
    if p.key = q.key then
      let x ← read s p
      let y ← read s q
      .ok ⟨.free,s,.alternatives x y⟩
    else .error ()

-- spec: perm.rules
inductive Rule (s : State R) : Call R → Plan R → Prop where
  | create : Rule s (.create v) ⟨.valid v,issue s v,.created s.next v⟩
  | split : (s.pool k)[i]? = some x →
      Rule s (.split ⟨k,i⟩ a b)
        ⟨.whole x a b,replace s k (a :: b :: (s.pool k).eraseIdx i),.split k a b⟩
  | join : (s.pool k)[i]? = some x → (s.pool k)[j]? = some y → i ≠ j →
      Rule s (.join ⟨k,i⟩ ⟨k,j⟩)
        ⟨.free,replace s k (Charter.join x y :: StakeOccurrence.rest (s.pool k) i j),
          .joined k x y (Charter.join x y)⟩
  | validate : (s.pool k)[i]? = some x →
      Rule s (.validate ⟨k,i⟩) ⟨.free,s,.validated x⟩
  | update : (s.pool k)[i]? = some x →
      Rule s (.update ⟨k,i⟩ v)
        ⟨.frame x v,replace s k (v :: (s.pool k).eraseIdx i),.updated k v⟩
  | oneOrTwo : (s.pool k)[i]? = some x → (s.pool k)[j]? = some y →
      Rule s (.oneOrTwo ⟨k,i⟩ ⟨k,j⟩) ⟨.free,s,.alternatives x y⟩

end Reference.Validity.StakePlan
