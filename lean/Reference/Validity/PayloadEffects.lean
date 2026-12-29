import Reference.Validity.HomeHistory
import Reference.Validity.EmptyLayout

/-! Erase empty payload writes in an already checked trace. Separate
the evaluation of a constructor, destructor or call from the write
of its result. Even a failing evaluation must be preserved. -/
namespace Reference.Validity.PayloadEffects
open LinearHome

-- spec: types.zero-size
inductive Kind where
  | construct | destroy | call

-- spec: types.zero-size core.ghost.linear
inductive Op where
  | effect (kind : Kind) (site : Nat)
  | write (base : Nat) (bytes : List UInt8)

-- spec: types.zero-size core.ghost.linear
def lower : List Op → List Op
  | [] => []
  | .write _ [] :: xs => lower xs
  | x :: xs => x :: lower xs

-- spec: types.zero-size core.ghost.linear
inductive Keeps : List Op → List Op → Prop where
  | nil : Keeps [] []
  | empty : Keeps xs ys → Keeps (.write n [] :: xs) ys
  | data : Keeps xs ys → Keeps (.write n (b::bs) :: xs) (.write n (b::bs) :: ys)
  | effect : Keeps xs ys → Keeps (.effect k site :: xs) (.effect k site :: ys)

-- spec: types.zero-size core.ghost.linear
theorem lowered (xs ys : List Op) : lower xs = ys ↔ Keeps xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases x with
      | effect => exact .effect ih
      | write n bs =>
        cases bs with
        | nil => exact .empty ih
        | cons => exact .data ih
  · intro h
    induction h <;> simp [lower, *]

-- spec: types.zero-size core.ghost.linear
def stage : Stage (List Op) (List Op) Empty where
  check xs := .ok (lower xs)
  valid := Keeps
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq]; exact lowered ..
  errors _ e := nomatch e

variable {S E : Type} (effect : Kind → Nat → S → Except E S)
  (byte : Nat → UInt8 → S → S)

-- spec: types.zero-size
def write : Nat → List UInt8 → S → S
  | _, [], s => s
  | n, b :: bs, s => write (n+1) bs (byte n b s)

-- spec: types.zero-size
def run : List Op → S → Except E S
  | [], s => .ok s
  | .write n bs :: xs, s => run xs (write byte n bs s)
  | .effect k site :: xs, s =>
    match effect k site s with
    | .error e => .error e
    | .ok t => run xs t

-- spec: types.zero-size
theorem execution (xs ys : List Op) (ok : Keeps xs ys) (s : S) :
    run effect byte ys s = run effect byte xs s := by
  induction ok generalizing s with
  | nil => rfl
  | empty _ ih => exact ih _
  | data _ ih => exact ih _
  | effect _ ih =>
    simp only [run]
    split
    · rfl
    · exact ih _

-- spec: types.zero-size
theorem observable (k : Kind) (site n : Nat) (s : S) :
    let program := [.effect k site,.write n []]
    lower program = [.effect k site] ∧ run effect byte (lower program) s = effect k site s := by
  refine ⟨rfl,?_⟩
  simp only [lower,run]
  cases effect k site s <;> rfl

-- spec: types.zero-size core.ghost.linear
def emit (n : Nat) (data : List UInt8) (_home : Place F) := lower [.write n data]

-- spec: core.ghost.linear types.zero-size
theorem erased (n : Nat) (data : List UInt8) (p : Place F) (q : Place G) :
    emit n data p = emit n data q ∧ emit n [] p = [] := ⟨rfl,rfl⟩

-- spec: core.ghost.linear types.zero-size
theorem checked_move (n : Nat) (data : List UInt8) (v : Bundle F)
    (l : RecordLayout.Field) (size : data.length = l.bytes) (empty : l.bytes = 0) :
    emit n data (.whole v) = [] ∧ move (.whole v) = .ok (.moved,v) ∧
    held (.whole v) = tickets v.parent ++ v.fields.flatMap Prod.snd ∧
    move (F := F) .moved = .error () := by
  have gone := List.eq_nil_of_length_eq_zero (size.trans empty)
  subst data
  exact ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.PayloadEffects
