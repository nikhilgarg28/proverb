import Reference.Validity.LoanShape

/-! Lower interleaved source operands to separate parts and
proof lists. A proof name and a compound proof term have the same
form here, and a hole is an empty term slot. Neither can arise
from a place. The check for a place applies independently at each
tuple boundary and never to a mere suffix. -/
namespace Reference.Validity.LoanSource
open LoanShape
open PermissionPlan (Mode)

variable (m : Mode)

-- spec: values.place.tuple.proofs
inductive Lowers : Rows → Source → Group (Option Nat) → Prop where
  | nil : Lowers .nil .nil empty
  | place : Lowers xs s g → Lowers (.place k t xs) (.place m i s) (one i g)
  | whole : Lowers xs s g → Lowers (.nested t ys xs) (.place m i s) (one i g)
  | term : m = .read → Lowers xs s g →
      Lowers (.proof t xs) (.term a s) (attach a g)
  | nested : 0 < places ys → Lowers ys q c → Lowers xs s g →
      Lowers (.nested t ys xs) (.nested q s) (nest c g)

-- spec: values.place.tuple.proofs
def lower : Rows → Source → Except Unit (Group (Option Nat))
  | .nil,.nil => .ok empty
  | .place _ _ xs,.place b i s | .nested _ _ xs,.place b i s =>
    if b = m then one i <$> lower xs s else .error ()
  | .proof _ xs,.term a s =>
    if m = .read then attach a <$> lower xs s else .error ()
  | .nested _ ys xs,.nested q s =>
    if 0 < places ys then do
      let c ← lower ys q
      return nest c (← lower xs s)
    else .error ()
  | _,_ => .error ()

-- spec: values.place.tuple.proofs
theorem lowered (xs : Rows) (s : Source) (g : Group (Option Nat)) :
    lower m xs s = .ok g ↔ Lowers m xs s g := by
  constructor
  · induction xs generalizing s g with
    | nil => cases s <;> intro h <;> cases h; exact .nil
    | logical => cases s <;> intro h <;> cases h
    | place k t xs ih =>
      cases s <;> try intro h; cases h; done
      rw [lower,guard_success,map_ok]
      rintro ⟨rfl,_,p,rfl⟩; exact .place (ih _ _ p)
    | proof t xs ih =>
      cases s <;> try intro h; cases h; done
      rw [lower,guard_success,map_ok]
      rintro ⟨b,_,p,rfl⟩; exact .term b (ih _ _ p)
    | nested t ys xs child ih =>
      cases s with
      | nil | term => intro h; cases h
      | place =>
        rw [lower,guard_success,map_ok]
        rintro ⟨rfl,_,p,rfl⟩; exact .whole (ih _ _ p)
      | nested =>
        simp only [lower,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq]
        rintro ⟨a,_,p,_,r,rfl⟩; exact .nested a (child _ _ p) (ih _ _ r)
  · intro h
    induction h with
    | nil => rfl
    | place _ ih | whole _ ih => rw [lower,ite_eq_left rfl,ih]; rfl
    | term b _ ih => rw [lower,ite_eq_left b,ih]; rfl
    | nested a _ _ left right =>
      simp only [lower,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq]
      exact ⟨a,_,left,_,right,rfl⟩

-- spec: values.place.tuple.proofs
theorem sized (h : Lowers m xs s g) :
    count g.parts = places xs ∧ g.terms.length = (proofs xs).length ∧
    ghost xs = false ∧ (m ≠ .read → proofs xs = []) := by
  induction h <;> simp_all [empty,one,nest,attach,places,proofs,count,ghost]

-- spec: values.place.tuple.proofs
def Valid (xs : Rows) (s : Source) (g : Group (Option Nat)) :=
  m ≠ .take ∧ 0 < places xs ∧ Lowers m xs s g

-- spec: values.place.tuple.proofs
def split (xs : Rows) (s : Source) :=
  if m ≠ .take ∧ 0 < places xs then lower m xs s else .error ()

-- spec: values.place.tuple.proofs
theorem separated (xs : Rows) (s : Source) (g : Group (Option Nat)) :
    split m xs s = .ok g ↔ Valid m xs s g := by
  rw [split,guard_success,lowered,Valid,and_assoc]

-- spec: values.place.tuple.proofs
def stage (xs : Rows) := Stage.ofDecision (split m xs) (Valid m xs) (separated m xs)

-- spec: values.place.tuple.proofs
theorem no_loan (none : places xs = 0) (s : Source) :
    (stage m xs).check s = .error () := by
  rw [Stage.errors]; rintro ⟨_,_,h,_⟩; exact (Nat.ne_of_gt h) none

-- spec: values.place.tuple.proofs
theorem borrowed (s : Source) (b : Mode) (i : Nat) (xs : Rows) (t : Ty) :
    (stage m (.proof t xs)).check (.place b i s) = .error () := by
  rw [Stage.errors]; rintro ⟨_,_,_,h⟩; cases h

end Reference.Validity.LoanSource
