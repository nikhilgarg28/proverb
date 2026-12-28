import Reference.Validity.PeriodChoice

/-! Give each held component its own position and relate its key to the group list. Equality of period identifiers here is equality proved at the definition site. Specializing the resulting code never reruns grouping on the substituted types. -/
namespace Reference.Validity.PeriodSlots
open AliasKeys

-- spec: ops.using.period.one ops.using.order ops.using.period.key
structure Slot where
  index : Nat
  kind : Component
  deriving DecidableEq

-- spec: ops.using.period.one ops.using.order ops.using.period.key
def key (s : Slot) := owner s.index s.kind

-- spec: ops.using.period.one ops.using.order ops.using.period.key
def slots (i : Nat) : List Component → List Slot
  | [] => []
  | c :: cs => ⟨i,c⟩ :: slots (i+1) cs

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem order (i : Nat) (xs : List Component) :
    (slots i xs).map Slot.kind = xs ∧
    (slots i xs).map key = assign i xs ∧
    (slots i xs).map Slot.index = List.range' i xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (i+1)
    simp [slots,assign,List.range',a,b,c,key] at *

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem used (xs : List Component) (k : Owner) :
    k ∈ groups xs ↔ ∃ s ∈ slots 0 xs, key s = k := by
  have h : Keeps [] (assign 0 xs) (groups xs) := (collected ..).mp rfl
  rw [contains h,← (order 0 xs).2.1,List.mem_map]
  simp

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem held (h : s ∈ slots 0 xs) : key s ∈ groups xs :=
  (used xs _).mpr ⟨s,h,rfl⟩

-- spec: ops.using.period.one ops.using.order ops.using.period.key
def period : Owner → Option Nat
  | .own _ => none
  | .period p => some p

-- spec: ops.using.period.one ops.using.order ops.using.period.key
def periods (xs : List Component) := (groups xs).filterMap period

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem select (ks : List Owner) (p : Nat) :
    p ∈ ks.filterMap period ↔ Owner.period p ∈ ks := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k,h,eq⟩
    cases k <;> cases eq; exact h
  · exact fun h => ⟨_,h,rfl⟩

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem different (ks : List Owner) (h : ks.Nodup) : (ks.filterMap period).Nodup := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    cases k with
    | own => exact ih rest
    | period p => exact List.nodup_cons.mpr ⟨fun m => absent ((select ks p).mp m),ih rest⟩

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem one (xs : List Component) :
    (periods xs).Nodup ∧ ∀ p, p ∈ periods xs ↔
        ∃ s ∈ slots 0 xs, key s = .period p :=
  ⟨different _ (once xs).1,fun _ => (select ..).trans (used ..)⟩

-- spec: ops.using.period.one ops.using.order ops.using.period.key
def instantiate (f : Nat → Nat) (xs : List Component) :=
  (periods xs).map (fun k => (k,f k))

-- spec: ops.using.period.one ops.using.order ops.using.period.key
theorem generic (f : Nat → Nat) (xs : List Component) :
    (instantiate f xs).map Prod.fst = periods xs ∧
    ∀ p q, p ∈ periods xs → q ∈ periods xs → p ≠ q →
      (p,f p) ∈ instantiate f xs ∧ (q,f q) ∈ instantiate f xs ∧
        ((p,f p) : Nat × Nat) ≠ (q,f q) := by
  constructor
  · simp [instantiate,Function.comp_def]
  · intro p q a b ne
    exact ⟨List.mem_map.mpr ⟨p,a,rfl⟩,List.mem_map.mpr ⟨q,b,rfl⟩,
      fun eq => ne (congrArg Prod.fst eq)⟩

end Reference.Validity.PeriodSlots
