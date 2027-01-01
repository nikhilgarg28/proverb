/-
What `coerce` rests on (RFC 0111, `coerce.match`). Two types are one in
memory where their parts have one type and are as many. The rows of the
rule's table and the laws that code may name are proved here from that
meaning.

A type is given by its values and by the parts of each. The model has the
ways to build one that the rule looks into: arrays, slices, and structs
with one field with bytes and proofs. Any other type is `base`: also a
struct with a `Drop`, one that is `!Discard`, or one with a permission.
-/
namespace Proverb.Coerce

/-- The types that are one part, with their values and layouts. -/
structure Basis where
  B : Type
  Val : B → Type
  size : B → Nat
  align : B → Nat

/-- The type of a part. `none p` is that of an array without elements, whose
    elements would have parts of type `p`. -/
inductive Part (S : Basis) where
  | base (b : S.B)
  | none (p : Part S)

namespace Part
variable {S : Basis}
def Val : Part S → Type
  | base b => S.Val b
  | none _ => Unit
def size : Part S → Nat
  | base b => S.size b
  | none _ => 0
def align : Part S → Nat
  | base b => S.align b
  | none _ => 1
end Part

/-- A part of a value, with its type. -/
abbrev Cell (S : Basis) := (p : Part S) × p.Val

/-- A type, sized or not: its values, and the parts of each in order. -/
structure Shape (S : Basis) where
  Val : Type
  part : Part S
  parts : Val → List (Cell S)
  tags : ∀ v, ∀ c ∈ parts v, c.1 = part
  inj : ∀ v w, parts v = parts w → v = w

/-- A sized type: each value has the same number of parts, one or more. -/
structure Ty (S : Basis) extends Shape S where
  count : Nat
  pos : 0 < count
  len : ∀ v, (parts v).length = count
  size : Nat
  align : Nat
  size_eq : size = count * part.size
  align_eq : align = part.align

variable {S : Basis}

/-- `same_parts(a, b)`. -/
def Same (A B : Shape S) (a : A.Val) (b : B.Val) : Prop := A.parts a = B.parts b
/-- `takes(a)`: some `B` has the parts of `a`. -/
def Takes (A B : Shape S) (a : A.Val) : Prop := ∃ b, Same A B a b
/-- `returns`, for sized types: every `B` has the parts of some `A`. -/
def Returns (A B : Shape S) : Prop := ∀ b, ∃ a, Same A B a b
/-- `coerces` of sized types. -/
def Coerces (A B : Ty S) : Prop := A.part = B.part ∧ A.count = B.count

/-! ### The laws that code may name -/

theorem coerces_layout {A B : Ty S} (h : Coerces A B) : A.size = B.size ∧ A.align = B.align := by
  rw [A.size_eq, B.size_eq, A.align_eq, B.align_eq, h.1, h.2]; exact ⟨rfl, rfl⟩

theorem coerces_back {A B : Ty S} (h : Coerces A B) : Coerces B A := ⟨h.1.symm, h.2.symm⟩

theorem parts_back {A B : Shape S} {a : A.Val} {b : B.Val} (h : Same A B a b) : Same B A b a := h.symm

theorem parts_one {A B : Shape S} {a : A.Val} {b c : B.Val} (h : Same A B a b) (k : Same A B a c) :
    b = c := B.inj _ _ (h.symm.trans k)

/-- What matters for soundness beside the layout: a sized value whose parts
    are those of another has a type that is one with it in memory. -/
theorem coerces_of_same {A B : Ty S} {a : A.Val} {b : B.Val} (h : Same A.toShape B.toShape a b) :
    Coerces A B := by
  have l := congrArg List.length h
  rw [A.len, B.len] at l
  refine ⟨?_, l⟩
  have p : 0 < (A.parts a).length := by rw [A.len]; exact A.pos
  have m := List.getElem_mem p
  rw [← A.tags _ _ m]
  have h : A.parts a = B.parts b := h
  exact B.tags b _ (by rw [← h]; exact m)

/-! ### Values one after another -/

def flat (A : Shape S) (l : List A.Val) : List (Cell S) := l.flatMap A.parts

/-- `same_parts` of the elements at each index, and equal lengths. -/
def Each (A B : Shape S) (l : List A.Val) (r : List B.Val) : Prop :=
  l.length = r.length ∧ ∀ i (h : i < l.length) (k : i < r.length), Same A B l[i] r[i]

theorem flat_length (A : Ty S) (l : List A.Val) : (flat A.toShape l).length = l.length * A.count := by
  induction l with
  | nil => simp [flat]
  | cons a l ih =>
    simp only [flat, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, A.len, Nat.succ_mul, Nat.add_comm]

theorem each_nil (A B : Shape S) : Each A B [] [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem each_cons {A B : Shape S} {a : A.Val} {b : B.Val} {l : List A.Val} {r : List B.Val} :
    Each A B (a :: l) (b :: r) ↔ Same A B a b ∧ Each A B l r := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨h 0 (by simp) (by simp), by simpa using n, fun i hi hk => ?_⟩
    have := h (i + 1) (by simpa using hi) (by simpa using hk)
    simpa using this
  · rintro ⟨s, n, h⟩
    refine ⟨by simpa using n, fun i hi hk => ?_⟩
    cases i with
    | zero => exact s
    | succ i => simpa using h i (by simpa using hi) (by simpa using hk)

/-- Where the elements have as many parts, equal parts are equal lengths and
    equal parts of each element. -/
theorem flat_eq {A B : Ty S} (c : A.count = B.count) :
    ∀ (l : List A.Val) (r : List B.Val),
      flat A.toShape l = flat B.toShape r ↔ Each A.toShape B.toShape l r
  | [], [] => ⟨fun _ => each_nil _ _, fun _ => rfl⟩
  | [], b :: r => by
    constructor
    · intro h
      have := congrArg List.length h
      rw [flat_length, flat_length, List.length_nil, Nat.zero_mul, List.length_cons, Nat.succ_mul] at this
      have := B.pos; omega
    · intro h; simp [Each] at h
  | a :: l, [] => by
    constructor
    · intro h
      have := congrArg List.length h
      rw [flat_length, flat_length, List.length_nil, Nat.zero_mul, List.length_cons, Nat.succ_mul] at this
      have := A.pos; omega
    · intro h; simp [Each] at h
  | a :: l, b :: r => by
    rw [each_cons, ← flat_eq c l r]
    simp only [flat, List.flatMap_cons]
    constructor
    · intro h
      exact List.append_inj h (by rw [A.len, B.len, c])
    · rintro ⟨h, k⟩
      have h : A.parts a = B.parts b := h
      rw [h, k]

theorem flat_tags (A : Shape S) (l : List A.Val) : ∀ c ∈ flat A l, c.1 = A.part := by
  intro c h
  obtain ⟨a, _, m⟩ := List.mem_flatMap.mp h
  exact A.tags _ _ m

theorem flat_inj (A : Ty S) {l r : List A.Val} (h : flat A.toShape l = flat A.toShape r) : l = r := by
  obtain ⟨n, e⟩ := (flat_eq rfl l r).mp h
  exact List.ext_getElem n fun i a b => A.inj _ _ (e i a b)

theorem each_takes {A B : Shape S} : ∀ (l : List A.Val),
    (∃ r, Each A B l r) ↔ ∀ i (h : i < l.length), Takes A B l[i]
  | [] => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨[], each_nil _ _⟩⟩
  | a :: l => by
    constructor
    · rintro ⟨r, n, h⟩ i hi
      exact ⟨r[i]'(n ▸ hi), h i hi (n ▸ hi)⟩
    · intro h
      obtain ⟨b, hb⟩ := h 0 (by simp)
      obtain ⟨r, hr⟩ := (each_takes l).mpr fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
      exact ⟨b :: r, each_cons.mpr ⟨hb, hr⟩⟩

theorem each_returns {A B : Shape S} (t : Returns A B) : ∀ (r : List B.Val), ∃ l, Each A B l r
  | [] => ⟨[], each_nil _ _⟩
  | b :: r => by
    obtain ⟨a, ha⟩ := t b
    obtain ⟨l, hl⟩ := each_returns t r
    exact ⟨a :: l, each_cons.mpr ⟨ha, hl⟩⟩

/-! ### The types that the steps look into -/

/-- `[A; n]`. With no element it is one part, whatever `A`'s number of parts. -/
def arr (A : Ty S) : Nat → Ty S
  | 0 => {
      Val := { l : List A.Val // l.length = 0 }
      part := .none A.part
      parts := fun _ => [⟨.none A.part, ()⟩]
      tags := by simp
      inj := fun v w _ => Subtype.ext (by
        rw [List.eq_nil_of_length_eq_zero v.2, List.eq_nil_of_length_eq_zero w.2])
      count := 1, pos := Nat.one_pos, len := fun _ => rfl
      size := 0 * A.size, align := 1
      size_eq := by simp [Part.size]
      align_eq := rfl }
  | n + 1 => {
      Val := { l : List A.Val // l.length = n + 1 }
      part := A.part
      parts := fun v => flat A.toShape v.1
      tags := fun v => flat_tags _ v.1
      inj := fun _ _ h => Subtype.ext (flat_inj A h)
      count := (n + 1) * A.count
      pos := Nat.mul_pos (Nat.succ_pos _) A.pos
      len := fun v => by rw [flat_length, v.2]
      size := (n + 1) * A.size, align := A.align
      size_eq := by rw [A.size_eq, Nat.mul_assoc]
      align_eq := A.align_eq }

/-- An array without elements is aligned to 1, whatever its elements are
    (`mach.value.size`). -/
theorem arr_zero_align (A : Ty S) : (arr A 0).align = 1 ∧ (arr A 0).size = 0 := ⟨rfl, Nat.zero_mul _⟩

/-- The elements of an array, and the array of `n` elements. -/
def elems {A : Ty S} : {n : Nat} → (arr A n).Val → List A.Val
  | 0, v => v.1
  | _ + 1, v => v.1

def mk {A : Ty S} : {n : Nat} → (l : List A.Val) → l.length = n → (arr A n).Val
  | 0, l, h => ⟨l, h⟩
  | _ + 1, l, h => ⟨l, h⟩

theorem elems_mk {A : Ty S} : ∀ {n : Nat} (l : List A.Val) (h : l.length = n), elems (mk l h) = l
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem elems_length {A : Ty S} : ∀ {n : Nat} (v : (arr A n).Val), (elems v).length = n
  | 0, v => v.2
  | _ + 1, v => v.2

theorem arr_part {A : Ty S} : ∀ {n : Nat}, 0 < n → (arr A n).part = A.part
  | _ + 1, _ => rfl

theorem arr_count {A : Ty S} : ∀ {n : Nat}, 0 < n → (arr A n).count = n * A.count
  | _ + 1, _ => rfl

theorem arr_parts {A : Ty S} : ∀ {n : Nat}, 0 < n → ∀ v : (arr A n).Val,
    (arr A n).parts v = flat A.toShape (elems v)
  | _ + 1, _, _ => rfl

/-- `[A]`, whose length is at most `max`. -/
def slice (max : Nat) (A : Ty S) : Shape S where
  Val := { l : List A.Val // l.length ≤ max }
  part := A.part
  parts v := flat A.toShape v.1
  tags v := flat_tags _ v.1
  inj _ _ h := Subtype.ext (flat_inj A h)

/-- A `#[repr(transparent)]` struct with proofs that together say `P`. -/
def wrap (A : Shape S) (P : A.Val → Prop) : Shape S where
  Val := { v : A.Val // P v }
  part := A.part
  parts v := A.parts v.1
  tags v := A.tags v.1
  inj _ _ h := Subtype.ext (A.inj _ _ h)

/-- The same, sized. -/
def wrapTy (A : Ty S) (P : A.Val → Prop) : Ty S :=
  { wrap A.toShape P with
    count := A.count, pos := A.pos, len := fun v => A.len v.1
    size := A.size, align := A.align, size_eq := A.size_eq, align_eq := A.align_eq }

/-! ### What occupies the place

The compiler stops at a nominal type that it cannot open, including a
type that owns a permission. Give each such type its own encoding. Run
the construction once for machine bytes and once for logical fields.
An empty array still distinguishes part types but contributes neither
bytes nor fields. No field of a base value is discarded. -/

def atom (b : S.B) : Ty S where
  Val := S.Val b
  part := .base b
  parts x := [⟨.base b, x⟩]
  tags := by simp
  inj _ _ h := eq_of_heq (Sigma.mk.inj (List.cons.inj h).1).2
  count := 1
  pos := Nat.one_pos
  len _ := rfl
  size := S.size b
  align := S.align b
  size_eq := by simp [Part.size]
  align_eq := rfl

variable {F : Type}

def fieldsOf (f : (b : S.B) → S.Val b → List F) : Cell S → List F
  | ⟨.base b, x⟩ => f b x
  | ⟨.none _, _⟩ => []

def fields (f : (b : S.B) → S.Val b → List F) (A : Shape S) (a : A.Val) : List F :=
  (A.parts a).flatMap (fieldsOf f)

section
variable (f : (b : S.B) → S.Val b → List F)

theorem fields_atom (b : S.B) (a : S.Val b) :
    fields f (atom b).toShape a = f b a := by
  simp [fields, atom, fieldsOf]

theorem fields_wrap (A : Shape S) (P : A.Val → Prop) (a : (wrap A P).Val) :
    fields f (wrap A P) a = fields f A a.1 := rfl

theorem fields_array (A : Ty S) (n : Nat) (a : (arr A n).Val) :
    fields f (arr A n).toShape a = (elems a).flatMap (fields f A.toShape) := by
  cases n with
  | zero =>
    have h : elems a = [] := List.eq_nil_of_length_eq_zero a.2
    rw [h]
    rfl
  | succ n =>
    change (a.1.flatMap A.parts).flatMap _ = a.1.flatMap _
    rw [List.flatMap_assoc]
    rfl

theorem fields_slice (A : Ty S) (max : Nat) (a : (slice max A).Val) :
    fields f (slice max A) a = a.1.flatMap (fields f A.toShape) := by
  change (a.1.flatMap A.parts).flatMap _ = a.1.flatMap _
  rw [List.flatMap_assoc]
  rfl

theorem same_fields {A B : Shape S} {a : A.Val} {b : B.Val} (h : Same A B a b) :
    fields f A a = fields f B b :=
  congrArg (List.flatMap (fieldsOf f)) h

end

/-! ### Steps 1 and 4 -/

theorem self_coerces (A : Ty S) : Coerces A A := ⟨rfl, rfl⟩
theorem self_same (A : Shape S) (a b : A.Val) : Same A A a b ↔ a = b := ⟨A.inj _ _, fun h => h ▸ rfl⟩
theorem self_takes (A : Shape S) (a : A.Val) : Takes A A a := ⟨a, rfl⟩
theorem self_returns (A : Shape S) : Returns A A := fun a => ⟨a, rfl⟩

theorem source_coerces {A B : Ty S} {P} (h : Coerces A B) : Coerces (wrapTy A P) B := h
theorem target_coerces {A B : Ty S} {P} (h : Coerces A B) : Coerces A (wrapTy B P) := h

theorem source_same {A B : Shape S} {P} (a : (wrap A P).Val) (b : B.Val) :
    Same (wrap A P) B a b ↔ Same A B a.1 b := Iff.rfl
theorem target_same {A B : Shape S} {P} (a : A.Val) (b : (wrap B P).Val) :
    Same A (wrap B P) a b ↔ Same A B a b.1 := Iff.rfl

theorem source_takes {A B : Shape S} {P} (a : (wrap A P).Val) :
    Takes (wrap A P) B a ↔ Takes A B a.1 := Iff.rfl

/-- The propositions of the target may be asked of the value that the
    constructors build, or of every one with the parts of `a`. -/
theorem target_takes {A B : Shape S} {P} (a : A.Val) :
    Takes A (wrap B P) a ↔ Takes A B a ∧ ∀ b, Same A B a b → P b :=
  ⟨fun ⟨b, h⟩ => ⟨⟨b.1, h⟩, fun _ k => parts_one (B := B) (b := b.1) h k ▸ b.2⟩, fun ⟨⟨b, h⟩, p⟩ => ⟨⟨b, p b h⟩, h⟩⟩

theorem target_takes_at {A B : Shape S} {P} {a : A.Val} {b : B.Val} (h : Same A B a b) :
    Takes A (wrap B P) a ↔ P b :=
  ⟨fun ⟨c, k⟩ => parts_one (B := B) (b := c.1) k h ▸ c.2, fun p => ⟨⟨b, p⟩, h⟩⟩

/-- Off the source, a struct without a proof only. -/
theorem source_returns {A B : Shape S} {P} (none : ∀ a, P a) (h : Returns A B) :
    Returns (wrap A P) B := fun b => let ⟨a, s⟩ := h b; ⟨⟨a, none a⟩, s⟩
theorem target_returns {A B : Shape S} {P} (h : Returns A B) : Returns A (wrap B P) := fun b => h b.1

/-! ### Step 3 -/

theorem array_coerces {A B : Ty S} (h : Coerces A B) : ∀ n, Coerces (arr A n) (arr B n)
  | 0 => ⟨congrArg Part.none h.1, rfl⟩
  | n + 1 => ⟨h.1, congrArg ((n + 1) * ·) h.2⟩

theorem array_same {A B : Ty S} (h : Coerces A B) : ∀ {n : Nat} (a : (arr A n).Val) (b : (arr B n).Val),
    Same (arr A n).toShape (arr B n).toShape a b ↔ Each A.toShape B.toShape (elems a) (elems b)
  | 0, a, b => by
    have ea : elems a = [] := List.eq_nil_of_length_eq_zero (elems_length a)
    have eb : elems b = [] := List.eq_nil_of_length_eq_zero (elems_length b)
    rw [ea, eb]
    refine ⟨fun _ => each_nil _ _, fun _ => ?_⟩
    show [(⟨.none A.part, ()⟩ : Cell S)] = [⟨.none B.part, ()⟩]
    rw [h.1]
  | _ + 1, a, b => flat_eq h.2 a.1 b.1

theorem array_takes {A B : Ty S} (h : Coerces A B) {n : Nat} (a : (arr A n).Val) :
    Takes (arr A n).toShape (arr B n).toShape a ↔
      ∀ i (k : i < (elems a).length), Takes A.toShape B.toShape (elems a)[i] := by
  rw [← each_takes]
  constructor
  · rintro ⟨b, s⟩; exact ⟨_, (array_same h a b).mp s⟩
  · rintro ⟨r, e⟩
    refine ⟨mk r (e.1 ▸ elems_length a), (array_same h _ _).mpr ?_⟩
    rw [elems_mk]; exact e

theorem array_returns {A B : Ty S} (h : Coerces A B) (t : Returns A.toShape B.toShape) (n : Nat) :
    Returns (arr A n).toShape (arr B n).toShape := by
  intro b
  obtain ⟨l, e⟩ := each_returns t (elems b)
  refine ⟨mk l (e.1.trans (elems_length b)), (array_same h _ _).mpr ?_⟩
  rw [elems_mk]; exact e

/-- `returns` of slices speaks of a `B` with as many parts as some `A` has. -/
def ReturnsAt (A B : Shape S) : Prop :=
  ∀ b, (∃ a, (A.parts a).length = (B.parts b).length) → ∃ a, Same A B a b

/-- `parts_each`. -/
theorem slice_same {A B : Ty S} (h : Coerces A B) {max : Nat} (a : (slice max A).Val)
    (b : (slice max B).Val) :
    Same (slice max A) (slice max B) a b ↔ Each A.toShape B.toShape a.1 b.1 := flat_eq h.2 _ _

/-- `takes_each`. -/
theorem slice_takes {A B : Ty S} (h : Coerces A B) {max : Nat} (a : (slice max A).Val) :
    Takes (slice max A) (slice max B) a ↔
      ∀ i (k : i < a.1.length), Takes A.toShape B.toShape a.1[i] := by
  rw [← each_takes]
  constructor
  · rintro ⟨b, s⟩; exact ⟨_, (slice_same h a b).mp s⟩
  · rintro ⟨r, e⟩
    exact ⟨⟨r, e.1 ▸ a.2⟩, (slice_same h a ⟨r, e.1 ▸ a.2⟩).mpr e⟩

theorem slice_returns {A B : Ty S} (h : Coerces A B) (t : Returns A.toShape B.toShape) (max : Nat) :
    ReturnsAt (slice max A) (slice max B) := by
  intro b _
  obtain ⟨l, e⟩ := each_returns t b.1
  exact ⟨⟨l, e.1.symm ▸ b.2⟩, (slice_same h ⟨l, e.1.symm ▸ b.2⟩ b).mpr e⟩

/-! ### Step 5: arrays joined and cut -/

/-- The elements of the elements, in order: `b[i * n + j]` is `a[i][j]`. -/
def join {A : Ty S} {n : Nat} (l : List (arr A n).Val) : List A.Val := l.flatMap elems

theorem join_length {A : Ty S} {n : Nat} : ∀ l : List (arr A n).Val, (join l).length = l.length * n
  | [] => by simp [join]
  | a :: l => by
    have := join_length l
    simp only [join, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    rw [this, elems_length, Nat.succ_mul, Nat.add_comm]

theorem join_get {A : Ty S} {n : Nat} : ∀ (l : List (arr A n).Val) (i j : Nat) (hi : i < l.length)
    (_hj : j < n), (join l)[i * n + j]? = (elems l[i])[j]?
  | a :: l, 0, j, _, hj => by
    simp only [join, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    exact List.getElem?_append_left (by rw [elems_length]; exact hj)
  | a :: l, i + 1, j, hi, hj => by
    have := join_get l i j (by simpa using hi) hj
    simp only [join, List.flatMap_cons, List.getElem_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by rw [elems_length, Nat.succ_mul]; omega), elems_length,
      ← this]
    congr 1; rw [Nat.succ_mul]; omega

theorem flat_join {A : Ty S} {n : Nat} (hn : 0 < n) : ∀ l : List (arr A n).Val,
    flat (arr A n).toShape l = flat A.toShape (join l)
  | [] => rfl
  | a :: l => by
    have := flat_join hn l
    simp only [flat, join, List.flatMap_cons, List.flatMap_append] at this ⊢
    rw [this, arr_parts hn a]; rfl

/-- Any list of `k * n` elements is cut into `k` arrays. -/
theorem cut {A : Ty S} {n : Nat} : ∀ (k : Nat) (r : List A.Val), r.length = k * n →
    ∃ l : List (arr A n).Val, l.length = k ∧ join l = r
  | 0, r, h => ⟨[], rfl, (List.eq_nil_of_length_eq_zero (by simpa using h)).symm⟩
  | k + 1, r, h => by
    rw [Nat.succ_mul] at h
    obtain ⟨l, hl, e⟩ := cut (A := A) (n := n) k (r.drop n) (by rw [List.length_drop]; omega)
    refine ⟨mk (r.take n) (by rw [List.length_take]; omega) :: l, by simp [hl], ?_⟩
    simp only [join, List.flatMap_cons, elems_mk] at e ⊢
    rw [e, List.take_append_drop]

theorem array_join_coerces {T U : Ty S} (h : Coerces T U) {m n k : Nat} (hn : 0 < n) (e : m * n = k) :
    Coerces (arr (arr T n) m) (arr U k) := by
  subst e
  cases m with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨congrArg Part.none ((arr_part hn).trans h.1), rfl⟩
  | succ m =>
    have p : 0 < (m + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
    refine ⟨(arr_part (Nat.succ_pos m)).trans ((arr_part hn).trans (h.1.trans (arr_part p).symm)), ?_⟩
    rw [arr_count (Nat.succ_pos m), arr_count hn, arr_count p, h.2, Nat.mul_assoc]

theorem array_join_same {T U : Ty S} (h : Coerces T U) {m n k : Nat} (hn : 0 < n) (e : m * n = k)
    (a : (arr (arr T n) m).Val) (b : (arr U k).Val) :
    Same (arr (arr T n) m).toShape (arr U k).toShape a b ↔
      Each T.toShape U.toShape (join (elems a)) (elems b) := by
  subst e
  cases m with
  | zero =>
    have ea : elems a = [] := List.eq_nil_of_length_eq_zero (elems_length a)
    have eb : elems b = [] := List.eq_nil_of_length_eq_zero (by rw [elems_length]; exact Nat.zero_mul n)
    rw [ea, eb]
    refine ⟨fun _ => each_nil _ _, fun _ => ?_⟩
    have c := array_join_coerces h hn (rfl : 0 * n = 0 * n)
    generalize hk : 0 * n = k at b c
    have : k = 0 := by omega
    subst this
    show [(⟨.none (arr T n).part, ()⟩ : Cell S)] = [⟨.none U.part, ()⟩]
    rw [arr_part hn, h.1]
  | succ m =>
    have p : 0 < (m + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
    unfold Same
    rw [arr_parts (Nat.succ_pos m) a, arr_parts p b, flat_join hn]
    exact flat_eq h.2 _ _

theorem slice_join_same {T U : Ty S} (h : Coerces T U) {n max : Nat} (hn : 0 < n)
    (a : (slice max (arr T n)).Val) (b : (slice max U).Val) :
    Same (slice max (arr T n)) (slice max U) a b ↔ Each T.toShape U.toShape (join a.1) b.1 := by
  show flat _ _ = flat _ _ ↔ _
  rw [flat_join hn]; exact flat_eq h.2 _ _

/-- Joined slices ask for the bound on the new length, and nothing else asks
    for it. -/
theorem slice_join_takes {T U : Ty S} (h : Coerces T U) {n max : Nat} (hn : 0 < n)
    (a : (slice max (arr T n)).Val) :
    Takes (slice max (arr T n)) (slice max U) a ↔
      a.1.length * n ≤ max ∧ ∀ i (k : i < (join a.1).length), Takes T.toShape U.toShape (join a.1)[i] := by
  rw [← each_takes, ← join_length]
  constructor
  · rintro ⟨b, s⟩
    have e := (slice_join_same h hn a b).mp s
    exact ⟨e.1 ▸ b.2, _, e⟩
  · rintro ⟨l, r, e⟩
    exact ⟨⟨r, e.1 ▸ l⟩, (slice_join_same h hn a ⟨r, e.1 ▸ l⟩).mpr e⟩

/-- Cut slices ask that the length can be divided. -/
theorem slice_cut_takes {T U : Ty S} (h : Coerces T U) {n max : Nat} (hn : 0 < n)
    (a : (slice max T).Val) :
    Takes (slice max T) (slice max (arr U n)) a ↔
      a.1.length % n = 0 ∧ ∀ i (k : i < a.1.length), Takes T.toShape U.toShape a.1[i] := by
  have back : ∀ b, Same (slice max T) (slice max (arr U n)) a b ↔
      Each T.toShape U.toShape a.1 (join b.1) := by
    intro b
    show flat _ _ = flat _ _ ↔ _
    rw [flat_join hn]; exact flat_eq h.2 _ _
  rw [← each_takes]
  constructor
  · rintro ⟨b, s⟩
    have e := (back b).mp s
    exact ⟨by rw [e.1, join_length]; exact Nat.mul_mod_left _ _, _, e⟩
  · rintro ⟨d, r, e⟩
    have l : r.length = (a.1.length / n) * n := by
      rw [← e.1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero d)]
    obtain ⟨c, hc, j⟩ := cut (A := U) (n := n) _ r l
    have bound : c.length ≤ max := by
      rw [hc]; exact Nat.le_trans (Nat.div_le_self _ _) a.2
    exact ⟨⟨c, bound⟩, (back ⟨c, bound⟩).mpr (j ▸ e)⟩

theorem slice_join_returns {T U : Ty S} (h : Coerces T U) (t : Returns T.toShape U.toShape) {n max : Nat}
    (hn : 0 < n) : ReturnsAt (slice max (arr T n)) (slice max U) := by
  rintro b ⟨a, la⟩
  have la : (flat (arr T n).toShape a.1).length = (flat U.toShape b.1).length := la
  rw [flat_length, flat_length, arr_count hn, h.2, ← Nat.mul_assoc] at la
  have lb := Nat.eq_of_mul_eq_mul_right U.pos la
  obtain ⟨r, e⟩ := each_returns t b.1
  obtain ⟨c, hc, j⟩ := cut (A := T) (n := n) a.1.length r (e.1.trans lb.symm)
  have bound : c.length ≤ max := hc ▸ a.2
  exact ⟨⟨c, bound⟩, (slice_join_same h hn ⟨c, bound⟩ b).mpr (j ▸ e)⟩

theorem slice_cut_returns {T U : Ty S} (h : Coerces T U) (t : Returns T.toShape U.toShape) {n max : Nat}
    (hn : 0 < n) : ReturnsAt (slice max T) (slice max (arr U n)) := by
  rintro b ⟨a, la⟩
  have la : (flat T.toShape a.1).length = (flat (arr U n).toShape b.1).length := la
  rw [flat_length, flat_length, arr_count hn, h.2, ← Nat.mul_assoc] at la
  have lb := Nat.eq_of_mul_eq_mul_right U.pos la
  obtain ⟨r, e⟩ := each_returns t (join b.1)
  have bound : r.length ≤ max := by rw [e.1, join_length, ← lb]; exact a.2
  refine ⟨⟨r, bound⟩, ?_⟩
  show flat _ _ = flat _ _
  rw [flat_join hn]; exact (flat_eq h.2 _ _).mpr e

theorem array_join_takes {T U : Ty S} (h : Coerces T U) {m n k : Nat} (hn : 0 < n) (e : m * n = k)
    (a : (arr (arr T n) m).Val) :
    Takes (arr (arr T n) m).toShape (arr U k).toShape a ↔
      ∀ i (l : i < (join (elems a)).length), Takes T.toShape U.toShape (join (elems a))[i] := by
  rw [← each_takes]
  constructor
  · rintro ⟨b, s⟩; exact ⟨_, (array_join_same h hn e a b).mp s⟩
  · rintro ⟨r, x⟩
    refine ⟨mk r (by rw [← x.1, join_length, elems_length, e]), (array_join_same h hn e _ _).mpr ?_⟩
    rw [elems_mk]; exact x

theorem array_cut_takes {T U : Ty S} (h : Coerces T U) {m n k : Nat} (hn : 0 < n) (e : m * n = k)
    (a : (arr T k).Val) :
    Takes (arr T k).toShape (arr (arr U n) m).toShape a ↔
      ∀ i (l : i < (elems a).length), Takes T.toShape U.toShape (elems a)[i] := by
  have back : ∀ b, Same (arr T k).toShape (arr (arr U n) m).toShape a b ↔
      Each T.toShape U.toShape (elems a) (join (elems b)) := by
    intro b
    have x := array_join_same (coerces_back h) hn e b a
    refine ⟨fun s => ?_, fun s => (x.mpr ⟨s.1.symm, fun i p q => (s.2 i q p).symm⟩).symm⟩
    have y := x.mp s.symm
    exact ⟨y.1.symm, fun i p q => (y.2 i q p).symm⟩
  rw [← each_takes]
  constructor
  · rintro ⟨b, s⟩; exact ⟨_, (back b).mp s⟩
  · rintro ⟨r, x⟩
    obtain ⟨c, hc, j⟩ := cut (A := U) (n := n) m r (by rw [← x.1, elems_length, e])
    refine ⟨mk c hc, (back _).mpr ?_⟩
    rw [elems_mk, j]; exact x

theorem array_join_returns {T U : Ty S} (h : Coerces T U) (t : Returns T.toShape U.toShape) {m n k : Nat}
    (hn : 0 < n) (e : m * n = k) : Returns (arr (arr T n) m).toShape (arr U k).toShape := by
  intro b
  obtain ⟨r, x⟩ := each_returns t (elems b)
  obtain ⟨c, hc, j⟩ := cut (A := T) (n := n) m r (by rw [x.1, elems_length, e])
  refine ⟨mk c hc, (array_join_same h hn e _ _).mpr ?_⟩
  rw [elems_mk, j]; exact x

theorem array_cut_returns {T U : Ty S} (h : Coerces T U) (t : Returns T.toShape U.toShape) {m n k : Nat}
    (hn : 0 < n) (e : m * n = k) : Returns (arr T k).toShape (arr (arr U n) m).toShape := by
  intro b
  obtain ⟨r, x⟩ := each_returns t (join (elems b))
  refine ⟨mk r (by rw [x.1, join_length, elems_length, e]), ?_⟩
  refine ((array_join_same (coerces_back h) hn e b _).mpr ?_).symm
  rw [elems_mk]
  exact ⟨x.1.symm, fun i p q => (x.2 i q p).symm⟩

/-! ### What must not hold -/

/-- Two empty arrays that match say nothing of their elements, so the
    column of `coerces` is read in one direction only. -/
theorem empty_says_nothing (A : Ty S) :
    Coerces (arr (arr A 2) 0) (arr (arr A 3) 0) ∧ ¬ Coerces (arr A 2) (arr A 3) := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  have := h.2
  rw [arr_count (by omega), arr_count (by omega)] at this
  have := A.pos; omega

/-- An array of empty arrays is no empty array: without `0 < n`, step 5
    would prove something false. -/
theorem inner_empty (A : Ty S) : ¬ Coerces (arr (arr A 0) 2) (arr A 0) := by
  intro h
  have := h.2
  rw [arr_count (by omega)] at this
  change 2 * 1 = 1 at this
  omega

/-- A struct with a proof that can fail gives no `returns`. -/
theorem proof_kept (A : Shape S) (P : A.Val → Prop) (a : A.Val) (bad : ¬ P a) :
    ¬ Returns (wrap A P) A := fun h =>
  let ⟨b, s⟩ := h a
  bad (A.inj _ _ s ▸ b.2)

end Proverb.Coerce
