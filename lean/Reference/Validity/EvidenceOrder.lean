import Reference.Validity.StrategyCycle

/-! A call edge records ordinary dependency. A use of a checked
body (including a law or witness), a name or a strategy invocation
needs an earlier result. Call-only recursion must still pass the
ordinary totality judgment. Keys identify resolved declarations
and distinguish their signatures from their bodies. -/
namespace Reference.Validity.EvidenceOrder
open StrategyCycle

-- spec: logic.unfold.checked core.check.generic-logic
def strict : Kind → Bool
  | .call => false
  | .opening | .name | .run => true

-- spec: logic.unfold.checked core.check.generic-logic
def Order (ds : List Edge) (rank : Nat → Nat) :=
  ∀ e ∈ ds, rank e.target ≤ rank e.source ∧
    (e.kind ≠ .call → rank e.target < rank e.source)

-- spec: logic.unfold.checked core.check.generic-logic
def Path (ds : List Edge) := Walk ds (ds.map Edge.source)

-- spec: logic.unfold.checked core.check.generic-logic
def Cycle (ds : List Edge) :=
  ∃ e ∈ ds, e.kind ≠ .call ∧ Path ds e.target e.source

-- spec: logic.unfold.checked core.check.generic-logic
def reaches (ds : List Edge) (x y : Nat) :=
  visit ds y ds.length (ds.map Edge.source) x

-- spec: logic.unfold.checked core.check.generic-logic
theorem reached (ds : List Edge) (x y : Nat) : reaches ds x y = true ↔ Path ds x y :=
  visited _ _ _ _ _ (by simp)

-- spec: logic.unfold.checked core.check.generic-logic
theorem earlier (ds : List Edge) (rank : Nat → Nat) (ok : Order ds rank) (x y : Nat)
    (path : Path ds x y) : rank y ≤ rank x := by
  induction path with
  | same => exact Nat.le_refl _
  | step edge _ _ ih => exact Nat.le_trans ih (ok _ edge).1

-- spec: logic.unfold.checked core.check.generic-logic
theorem impossible (ds : List Edge) (cycle : Cycle ds) : ¬ ∃ r, Order ds r := by
  rintro ⟨r,h⟩
  obtain ⟨e,mem,need,path⟩ := cycle
  exact Nat.not_lt_of_ge (earlier _ _ h _ _ path) ((h e mem).2 need)

-- spec: logic.unfold.checked core.check.generic-logic
def waiting (ds : List Edge) (x : Nat) := (ds.map Edge.source).filter (reaches ds x)

-- spec: logic.unfold.checked core.check.generic-logic
theorem subset (ds : List Edge) (e : Edge) (mem : e ∈ ds) (xs : List Nat) :
    (xs.filter (reaches ds e.target)).Sublist (xs.filter (reaches ds e.source)) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    · next h =>
      have yes := (reached ds _ x).mpr (.step mem (List.mem_map_of_mem mem) ((reached ..).mp h))
      rw [ite_eq_left yes]
      exact .cons_cons _ ih
    · split
      · exact .cons _ ih
      · exact ih

-- spec: logic.unfold.checked core.check.generic-logic
theorem ranked (ds : List Edge) (clear : ¬ Cycle ds) :
    Order ds (fun x => (waiting ds x).length) := by
  intro e mem
  refine ⟨(subset ds e mem _).length_le,fun need => ?_⟩
  apply Nat.lt_of_not_ge
  intro le
  have eq : waiting ds e.target = waiting ds e.source := (subset ds e mem _).eq_of_length_le le
  have seen : e.source ∈ waiting ds e.source :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem mem,(reached ..).mpr .same⟩
  rw [← eq] at seen
  exact clear ⟨e,mem,need,(reached ..).mp (List.mem_filter.mp seen).2⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem feasible (ds : List Edge) : (∃ r, Order ds r) ↔ ¬ Cycle ds :=
  ⟨fun h c => impossible ds c h,fun ok => ⟨_,ranked ds ok⟩⟩

-- spec: logic.unfold.checked core.check.generic-logic
def circular (ds : List Edge) :=
  ds.any fun e => strict e.kind && reaches ds e.target e.source

-- spec: logic.unfold.checked core.check.generic-logic
theorem marked (k : Kind) : strict k = true ↔ k ≠ .call := by cases k <;> simp [strict]

-- spec: logic.unfold.checked core.check.generic-logic
theorem detected (ds : List Edge) : circular ds = true ↔ Cycle ds := by
  simp only [circular,List.any_eq_true,Bool.and_eq_true,marked,reached,Cycle]

-- spec: logic.unfold.checked core.check.generic-logic
def stage : Stage (List Edge) (List Edge) Unit :=
  ⟨fun ds out => (∃ r, Order ds r) ∧ ds = out,fun ds _ => Cycle ds,
    fun ds => if circular ds then .error () else .ok ds,
    fun ds out => by rw [feasible,← detected]; cases circular ds <;> simp,
    fun ds _ => by rw [← detected]; cases circular ds <;> simp⟩

end Reference.Validity.EvidenceOrder
