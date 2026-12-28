import Proverb.Ledger
import Reference.Validity.ScopeTupleCoexists

/-! Project the two checked shared operands at a fixed Charter. A membership
proof for each operand permits aliasing. Recover their multiplicity from
list positions, without deciding equality of stakes. The ledger remains
unchanged. Only a proof of inequality can remove the equality alternative
in the derived borrowed validation call. -/
namespace Reference.Validity.ScopeTupleShares
open Proverb Proverb.Charter

variable {R : Type} {ledger : Ledger R} {asset : Nat} {a b : R}

-- spec: perm.rules.validate-two.borrowed
structure Borrow (R : Type) where
  key : Nat
  stake : R

-- spec: perm.rules.validate-two.borrowed
inductive Result (R : Type) where
  | alternative (a b : R)

-- spec: perm.rules.validate-two.borrowed
inductive Valid : Borrow R × Borrow R → Result R → Prop where
  | sameAsset : Valid (⟨k,x⟩,⟨k,y⟩) (.alternative x y)

-- spec: perm.rules.validate-two.borrowed
def propose (args : Borrow R × Borrow R) : Except Unit (Result R) :=
  if args.1.key = args.2.key then .ok (.alternative args.1.stake args.2.stake)
  else .error ()

-- spec: perm.rules.validate-two.borrowed
theorem proposed (args : Borrow R × Borrow R) (out : Result R) :
    propose args = .ok out ↔ Valid args out := by
  rw [propose,guard_success,Except.ok.injEq]
  constructor
  · rcases args with ⟨⟨k,x⟩,⟨j,y⟩⟩
    change k = j ∧ _ → _
    rintro ⟨rfl,rfl⟩; exact .sameAsset
  · intro h; cases h; exact ⟨rfl,rfl⟩

-- spec: perm.rules.validate-two.borrowed
def stage (R : Type) := Stage.ofDecision (propose (R := R)) Valid proposed

-- spec: perm.rules.validate-two.borrowed
def Present (ledger : Ledger R) (p : Borrow R) := p.stake ∈ ledger p.key

-- spec: perm.rules.validate-two.borrowed
def Denotes [Charter R] : Result R → Prop
  | .alternative x y => x = y ∨ valid (join x y)

-- spec: perm.rules.validate-two.borrowed
theorem count (left : a ∈ ledger asset) (right : b ∈ ledger asset) :
    a = b ∨ ∃ rest, (ledger asset).Perm (a :: b :: rest) := by
  obtain ⟨xs,ys,h⟩ := List.mem_iff_append.mp left
  have first : (ledger asset).Perm (a :: (xs ++ ys)) := h ▸ List.perm_middle
  rcases List.mem_cons.mp (first.mem_iff.mp right) with same|later
  · exact .inl same.symm
  obtain ⟨us,vs,q⟩ := List.mem_iff_append.mp later
  have second : (xs ++ ys).Perm (b :: (us ++ vs)) := q ▸ List.perm_middle
  exact .inr ⟨_,first.trans (second.cons a)⟩

variable [Charter R]

-- spec: perm.rules.validate-two.borrowed perm.fungible.held
theorem alternatives (inv : Inv ledger) (left : a ∈ ledger asset) (right : b ∈ ledger asset) :
    a = b ∨ valid (join a b) := by
  rcases count left right with eq|⟨rest,p⟩
  · exact .inl eq
  · exact .inr (validate_two inv p)

-- spec: perm.rules.validate-two.borrowed
theorem sound (inv : Inv ledger) {x y : Borrow R} (left : Present ledger x)
    (right : Present ledger y) (h : (stage R).check (x,y) = .ok out) :
    Denotes out ∧ Inv ledger ∧ Present ledger x ∧ Present ledger y := by
  obtain v := (Stage.accepts ..).mp h
  change Valid _ _ at v
  cases v
  exact ⟨alternatives inv left right,inv,left,right⟩

-- spec: perm.rules.validate-two.borrowed
theorem validate (inv : Inv ledger) (left : a ∈ ledger asset) (right : b ∈ ledger asset)
    (different : a ≠ b) : valid (join a b) :=
  (alternatives inv left right).resolve_left different

-- spec: perm.rules.validate-two.borrowed perm.fungible.held
theorem apart (inv : Inv ledger) (left : a ∈ ledger asset) (right : b ∈ ledger asset)
    (noJoin : ¬ valid (join a b)) : a = b :=
  (alternatives inv left right).resolve_right noJoin

-- spec: perm.rules.validate-two.borrowed
theorem by_value (inv : Inv ledger) (pair : (ledger asset).Perm (a :: a :: rest)) :
    valid (join a a) := validate_two inv pair

-- spec: perm.rules.validate-two.borrowed perm.fungible.held perm.fungible
theorem agreement {V : Type} {x y : V} (inv : Inv ledger) (left : a ∈ ledger asset)
    (right : b ∈ ledger asset) (one : a = b → x = y) (two : valid (join a b) → x = y) :
    x = y :=
  (alternatives inv left right).elim one two

omit [Charter R] in
-- spec: perm.rules.validate-two.borrowed
theorem mismatch (h : k ≠ j) (a b : R) :
    (stage R).check (⟨k,a⟩,⟨j,b⟩) = .error () := by
  rw [Stage.errors]; rintro ⟨_,v⟩
  change Valid _ _ at v
  cases v; exact h rfl

end Reference.Validity.ScopeTupleShares
