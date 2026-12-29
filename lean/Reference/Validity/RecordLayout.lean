import Reference.Validity.ArrayLayout

/-! A declaration-ordered sequence of field layouts. The target fixes
each field's size and alignment. Omitted entries have no run-time
representation. A zero-sized run-time entry still has a position. -/
namespace Reference.Validity.RecordLayout
open ArrayLayout

-- spec: mem.layout trust.layout types.zero-size mach.value.size
structure Field where
  bytes : Nat
  align : Nat
  positive : 0 < align
  empty : bytes = 0 → align = 1

-- spec: mem.layout trust.layout mach.value.size
def roundUp (n a : Nat) := (n + a - 1) / a * a

-- spec: mem.layout trust.layout mach.value.size
def Least (n a x : Nat) :=
  n ≤ x ∧ a ∣ x ∧ ∀ y, n ≤ y → a ∣ y → x ≤ y

-- spec: mem.layout trust.layout mach.value.size
theorem rounded (n a x : Nat) (pos : 0 < a) : roundUp n a = x ↔ Least n a x := by
  have least : Least n a (roundUp n a) := by
    unfold roundUp
    refine ⟨?_,Nat.dvd_mul_left _ _,?_⟩
    · have h := Nat.lt_mul_div_succ (n+a-1) pos
      rw [Nat.mul_succ,Nat.mul_comm a] at h
      omega
    · rintro _ low ⟨k,rfl⟩
      rw [Nat.mul_comm a] at low ⊢
      apply Nat.mul_le_mul_right
      apply Nat.le_of_not_lt
      intro bad
      have high := Nat.le_trans (Nat.mul_le_mul_right a bad) (Nat.div_mul_le_self _ _)
      rw [Nat.succ_mul] at high
      omega
  constructor
  · rintro rfl; exact least
  · exact fun h => Nat.le_antisymm (least.2.2 _ h.1 h.2.1) (h.2.2 _ least.1 least.2.1)

-- spec: mem.layout trust.layout types.zero-size mach.value.size
structure Plan where
  offsets : List Nat
  layout : Layout
  deriving DecidableEq

-- spec: mem.layout trust.layout mach.value.size
def alignmentOf : List Field → Nat
  | [] => 1
  | f :: fs => max f.align (alignmentOf fs)

-- spec: mem.layout trust.layout mach.value.size
theorem alignment_pos (fs : List Field) : 0 < alignmentOf fs := by
  cases fs with
  | nil => exact Nat.zero_lt_one
  | cons f fs => exact Nat.lt_of_lt_of_le f.positive (Nat.le_max_left ..)

-- spec: mem.layout trust.layout types.zero-size mach.value.size
def place (endAlign : Nat) : Nat → List Field → Plan
  | n, [] => ⟨[],⟨roundUp n endAlign,endAlign⟩⟩
  | n, f :: fs =>
    let index := roundUp n f.align
    let rest := place endAlign (index + f.bytes) fs
    ⟨index :: rest.offsets,rest.layout⟩

-- spec: mem.layout trust.layout mach.value.size
inductive Ordered (a : Nat) : Nat → List Field → Plan → Prop where
  | done : Least n a size → Ordered a n [] ⟨[],⟨size,a⟩⟩
  | field : Least n f.align index → Ordered a (index + f.bytes) fs ⟨xs,layout⟩ →
      Ordered a n (f :: fs) ⟨index :: xs,layout⟩

-- spec: mem.layout trust.layout mach.value.size
theorem placed (a : Nat) (positive : 0 < a) (n : Nat) (fs : List Field) (p : Plan) :
    place a n fs = p ↔ Ordered a n fs p := by
  constructor
  · rintro rfl
    induction fs generalizing n with
    | nil => exact .done ((rounded _ _ _ positive).mp rfl)
    | cons f fs ih => exact .field ((rounded _ _ _ f.positive).mp rfl) (ih _)
  · intro ok
    induction ok with
    | done h => simp [place,(rounded _ _ _ positive).mpr h]
    | @field _ _ _ _ _ f h _ ih =>
      simp [place,(rounded _ _ _ f.positive).mpr h,ih]

-- spec: mem.layout trust.layout types.zero-size mach.value.size
def pack (fs : List Field) := place (alignmentOf fs) 0 fs

-- spec: mem.layout trust.layout mach.value.size
theorem packed (fs : List Field) (p : Plan) :
    pack fs = p ↔ Ordered (alignmentOf fs) 0 fs p :=
  placed _ (alignment_pos _) ..

-- spec: mem.layout trust.layout mach.value.size
def stage : Stage (List Field) Plan Empty where
  valid fs p := Ordered (alignmentOf fs) 0 fs p
  rejects _ _ := False
  check fs := .ok (pack fs)
  accepts _ _ := by rw [Except.ok.injEq]; exact packed ..
  errors _ e := nomatch e

-- spec: mem.layout trust.layout mach.value.size
theorem footprint {a n fs p} (h : Ordered a n fs p) :
    n ≤ p.layout.bytes ∧ p.layout.align = a ∧
      p.offsets.length = fs.length ∧
      ∀ f ∈ fs, n + f.bytes ≤ p.layout.bytes := by
  induction h with
  | done h => exact ⟨h.1,rfl,rfl,by simp⟩
  | @field _ _ _ _ _ f h _ ih =>
    obtain ⟨size,align,len,inside⟩ := ih
    refine ⟨Nat.le_trans (Nat.le_trans h.1 (Nat.le_add_right ..)) size,align,
      congrArg Nat.succ len,?_⟩
    intro g mem
    cases List.mem_cons.mp mem with
    | inl eq => subst g; exact Nat.le_trans (Nat.add_le_add_right h.1 _) size
    | inr tail =>
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h.1
        (Nat.le_add_right ..)) _) (inside _ tail)

end Reference.Validity.RecordLayout
