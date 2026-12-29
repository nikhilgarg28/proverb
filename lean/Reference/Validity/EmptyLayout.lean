import Reference.Validity.RecordLayout

/-! Bottom-up layout of a runtime struct. A logical field erases.
A runtime field with no payload contributes a slot and no bytes.
The overflow fallback is applied separately by the enclosing build. -/
namespace Reference.Validity.EmptyLayout
open RecordLayout

-- spec: types.zero-size mem.layout mach.value.size
def empty : Field := ⟨0,1,by decide,fun _ => rfl⟩

-- spec: types.zero-size mem.layout mach.value.size
theorem zero_iff (fs : List Field) :
    (pack fs).layout.bytes = 0 ↔ ∀ f ∈ fs, f.bytes = 0 := by
  constructor
  · intro zero f mem
    have h := (footprint ((packed fs _).mp rfl)).2.2.2 f mem
    rw [zero,Nat.zero_add] at h
    exact Nat.eq_zero_of_le_zero h
  · intro all
    suffices ∀ a : Nat, (place a 0 fs).layout.bytes = 0 by exact this _
    induction fs with
    | nil =>
      intro a
      cases a with
      | zero => rfl
      | succ a => simp [place,roundUp,Nat.div_eq_of_lt (Nat.lt_succ_self a)]
    | cons f fs ih =>
      intro a
      have z := all f (.head _)
      simpa [place,z,f.empty z,roundUp] using ih (fun g h => all g (.tail _ h)) a

-- spec: types.zero-size mem.layout mach.value.size
theorem alignment (fs : List Field) (z : (pack fs).layout.bytes = 0) :
    (pack fs).layout.align = 1 := by
  rw [(footprint ((packed fs _).mp rfl)).2.1]
  replace z := (zero_iff fs).mp z
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp [alignmentOf,f.empty (z f (.head _)),ih (fun g h => z g (.tail _ h))]

-- spec: types.zero-size mem.layout mach.value.size types.struct
def aggregate (fields : List (Option Field)) : Field :=
  let fs := fields.filterMap id
  let l := (pack fs).layout
  ⟨l.bytes,l.align,(footprint ((packed fs _).mp rfl)).2.1.symm ▸ alignment_pos fs,
    alignment fs⟩

-- spec: types.zero-size mem.layout mach.value.size types.struct
theorem aggregate_zero (fields : List (Option Field)) :
    (aggregate fields).bytes = 0 ↔ ∀ f, some f ∈ fields → f.bytes = 0 := by
  unfold aggregate
  simp [zero_iff,List.mem_filterMap]

-- spec: types.zero-size mem.layout mach.value.size
theorem exactly (f : Field) : f = empty ↔ f.bytes = 0 := by
  constructor
  · rintro rfl; rfl
  · rcases f with ⟨n,a,p,q⟩
    intro h
    change n = 0 at h
    subst n
    cases q rfl
    rfl

-- spec: types.zero-size mem.layout types.struct
theorem erase (xs ys : List (Option Field)) :
    aggregate (xs ++ none :: ys) = aggregate (xs ++ ys) := by
  unfold aggregate
  simp

-- spec: types.zero-size mem.layout mach.value.size
theorem no_payload (fields : List (Option Field)) :
    aggregate fields = empty ↔ ∀ f, some f ∈ fields → f.bytes = 0 := by
  rw [exactly,aggregate_zero]

-- spec: types.zero-size mem.layout mach.value.size
theorem empty_array (limit n : Nat) (element : Field) (z : element.bytes = 0) :
    ArrayLayout.compute limit (.array n (.base ⟨element.bytes,element.align⟩ true)) =
      ⟨⟨0,1⟩,true⟩ := by
  simp [ArrayLayout.compute,ArrayLayout.finish,z]

-- spec: types.zero-size mem.layout
theorem nested (fields : List (Option Field))
    (z : ∀ f, some f ∈ fields → f.bytes = 0) (limit n : Nat) :
    let t := aggregate fields
    t = empty ∧ ArrayLayout.build limit (.array n (.base ⟨t.bytes,t.align⟩ true)) =
      .ok ⟨0,1⟩ := by
  exact ⟨(no_payload fields).mpr z,by
    simp [ArrayLayout.build,empty_array limit n _ ((aggregate_zero fields).mpr z)]⟩

end Reference.Validity.EmptyLayout
