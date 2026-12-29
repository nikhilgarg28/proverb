import Reference.Validity.TupleAlpha

/-! The anonymous struct representation uses positional keys. A
binder for a dependency never becomes a field name. The same
representation carries declarations, snapshots and ordinary values. -/
namespace Reference.Validity.TupleFields
open SignatureRows TupleBoundary

-- spec: types.tuple
inductive Key where
  | position (index : Nat)
  | named (name : Nat)
  deriving DecidableEq

-- spec: types.tuple
structure Record (A : Type) where
  owner : Option Nat
  fields : List (Key × A)

variable {A : Type}

-- spec: types.tuple
def fields (i : Nat) : List A → List (Key × A)
  | [] => []
  | a :: xs => (.position i,a) :: fields (i+1) xs

-- spec: types.tuple
def pack (xs : List A) : Record A := ⟨none,fields 0 xs⟩

-- spec: types.tuple
inductive Indexed : Nat → List A → List (Key × A) → Prop where
  | empty : Indexed i [] []
  | cons : Indexed (i+1) xs ys → Indexed i (x :: xs) ((.position i,x) :: ys)

-- spec: types.tuple
def Valid (xs : List A) (r : Record A) := r.owner = none ∧ Indexed 0 xs r.fields

-- spec: types.tuple
theorem indexed (i : Nat) (xs : List A) (ys : List (Key × A)) :
    fields i xs = ys ↔ Indexed i xs ys := by
  constructor
  · rintro rfl
    induction xs generalizing i with
    | nil => exact .empty
    | cons _ _ ih => exact .cons (ih _)
  · intro h
    induction h with
    | empty => rfl
    | cons _ ih => rw [fields,ih]

-- spec: types.tuple
theorem packed (xs : List A) (r : Record A) :
    pack xs = r ↔ Valid xs r := by
  cases r
  simp only [pack,Record.mk.injEq,Valid,← indexed,eq_comm (a := none)]

-- spec: types.tuple
def stage (A : Type) : Stage (List A) (Record A) Unit where
  valid := Valid
  rejects _ _ := False
  check xs := .ok (pack xs)
  accepts xs r := by rw [Except.ok.injEq,packed]
  errors _ _ := by simp

-- spec: types.tuple
def get (k : Key) : List (Key × A) → Option A
  | [] => none
  | (j,a) :: ys => if k = j then some a else get k ys

-- spec: types.tuple
theorem read (i j : Nat) (xs : List A) :
    get (.position (i+j)) (fields i xs) = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [fields,get]
  | cons x xs ih =>
    cases j with
    | zero => simp [fields,get]
    | succ j =>
      have ne : Key.position (i+j.succ) ≠ .position i := by
        intro e; have := Key.position.inj e; omega
      rw [fields,get,ite_eq_right ne,Nat.add_succ,← Nat.succ_add,List.getElem?_cons_succ,ih]

-- spec: types.tuple types.tuple.dependent
theorem positional {xs : List A} (h : Valid xs r) (j : Nat) :
    get (.position j) r.fields = xs[j]? ∧ get (.named j) r.fields = none := by
  rw [← (packed ..).mpr h]
  constructor
  · simpa only [Nat.zero_add,pack] using read 0 j xs
  · change get (.named j) (fields 0 xs) = none
    clear h
    generalize 0 = i
    induction xs generalizing i with
    | nil => rfl
    | cons a xs ih => simp [fields,get,ih]

-- spec: types.tuple
theorem lossless (xs ys : List A) : pack xs = pack ys ↔ xs = ys := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    exact ((positional ((packed ..).mp h) j).1).symm.trans
      (positional ((packed ..).mp rfl) j).1
  · exact congrArg pack

-- spec: types.tuple types.tuple.dependent
def projection : Stage Boundary (Record Slot) Unit where
  valid x := Valid x.fields
  rejects _ _ := False
  check x := .ok (pack x.fields)
  accepts b r := by rw [Except.ok.injEq,packed]
  errors _ _ := by simp

-- spec: types.tuple types.tuple.dependent syntax.type.tuple.dependent
def pipeline (s : SignatureRefs.Scope) (i : Nat) :=
  (TupleBoundary.pipeline .type s i).thenDo projection

-- spec: types.tuple types.tuple.dependent syntax.type.tuple.dependent
theorem source (s : SignatureRefs.Scope) (i : Nat) (x : TupleSyntax.Group) (r : Record Slot) :
    (pipeline s i).check x = .ok r ↔ ∃ b, (TupleBoundary.pipeline .type s i).valid x b ∧
      Valid b.fields r := Stage.accepts ..

-- spec: types.tuple types.tuple.dependent
theorem canonical (a : TupleAlpha.Renames s t i xs ys) :
    ∃ r, (pipeline s i).check ⟨xs.map TupleSyntax.write,!xs.isEmpty⟩ = .ok r ∧
      (pipeline t i).check ⟨ys.map TupleSyntax.write,!ys.isEmpty⟩ = .ok r := by
  obtain ⟨zs,b,c⟩ := (TupleAlpha.canonical ..).mp a
  refine ⟨pack zs,(source ..).mpr ⟨⟨zs,s⟩,?_,(packed ..).mp rfl⟩,
    (source ..).mpr ⟨⟨zs,t⟩,?_,(packed ..).mp rfl⟩⟩
  · exact ⟨_,(Stage.accepts ..).mp (TupleSyntax.roundtrip xs),_,rfl,trivial,b,rfl⟩
  · exact ⟨_,(Stage.accepts ..).mp (TupleSyntax.roundtrip ys),_,rfl,trivial,c,rfl⟩

end Reference.Validity.TupleFields
