import Reference.Validity.StakeEvent

/-! Complete sequences from a safe ledger. The output records every
intermediate state, so equality of the output covers the identities
chosen for fresh assets, the proof results and the final ledger. -/
namespace Reference.Validity.StakeTrace
open Proverb StakeStore StakeEvent StakePreserve
variable {R : Type} [Charter R]

-- spec: perm.invariant perm.rules
inductive Valid : State R → List (Event R) → List (Record R) → Prop where
  | nil : Valid s [] []
  | cons : Step s c r → Valid r.store cs rs → Valid s (c :: cs) (r :: rs)

-- spec: perm.invariant perm.rules
def run (s : State R) : List (Event R) → Except Unit (List (Record R))
  | [] => .ok []
  | c :: cs => do
    let r ← applyEvent s c
    let rs ← run r.store cs
    .ok (r :: rs)

-- spec: perm.invariant perm.rules
theorem ran (s : State R) (cs : List (Event R)) (rs : List (Record R)) :
    run s cs = .ok rs ↔ Valid s cs rs := by
  constructor
  · induction cs generalizing s rs with
    | nil => rw [run,Except.ok.injEq]; rintro rfl; exact .nil
    | cons c cs ih =>
      simp only [run,bind_ok,applied,Except.ok.injEq]
      rintro ⟨r,step,tail,rest,rfl⟩
      exact .cons step (ih _ _ rest)
  · intro h
    induction h with
    | nil => rfl
    | cons first _ ih =>
      rw [run,bind_ok]
      exact ⟨_,(applied ..).mpr first,(bind_ok ..).mpr ⟨_,ih,rfl⟩⟩

-- spec: perm.invariant perm.rules
def stage (s : State R) := Stage.ofDecision (run s) (Valid s) (ran s)

variable {s : State R} {cs : List (Event R)} {rs : List (Record R)}

-- spec: perm.invariant perm.rules
theorem invariant (inv : Safe s) (path : Valid s cs rs) :
    ∀ r ∈ rs, Safe r.store ∧ ∀ v, r.returned = some v → Returned r.store v := by
  induction path with
  | nil => exact fun _ m => by cases m
  | cons first _ ih =>
    have ok := preserves inv first
    intro r m
    rcases List.mem_cons.mp m with rfl|later
    · exact ok
    · exact ih ok.1 _ later

-- spec: perm.asset perm.invariant perm.rules
theorem increasing (path : Valid s cs rs) :
    (∀ k ∈ rs.filterMap newKey, s.next ≤ k) ∧
    (rs.filterMap newKey).Pairwise (· < ·) := by
  induction path with
  | nil => simp
  | @cons state c r cs rs first rest ih =>
    rw [List.filterMap_cons]
    rcases clock first with ⟨none,eq⟩|⟨emit,eq⟩
    · rw [none,← eq]; exact ih
    · have later : ∀ k ∈ rs.filterMap newKey, state.next < k := by
        intro k m
        have := ih.1 k m
        rw [eq] at this
        exact this
      rw [emit]
      exact ⟨fun k m => by
        rcases List.mem_cons.mp m with rfl|mem
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (later _ mem), List.pairwise_cons.mpr ⟨later,ih.2⟩⟩

-- spec: perm.asset perm.invariant perm.rules
theorem never_reused (path : Valid s cs rs) (old : k < s.next) :
    k ∉ rs.filterMap newKey ∧ (rs.filterMap newKey).Nodup := by
  obtain ⟨bound,sorted⟩ := increasing path
  exact ⟨fun m => Nat.not_le_of_lt old (bound k m),
    sorted.imp (fun h => Nat.ne_of_lt h)⟩

-- spec: perm.asset perm.invariant perm.rules mem.cell.identity
theorem fresh_cell (path : Valid s cs rs) (p q : Pointer)
    (old : p.cell.origin ∈ (world s).issued) (new : q.cell.origin ∈ rs.filterMap newKey) :
    p.cell ≠ q.cell := by
  intro eq
  rw [← eq] at new
  exact (never_reused path ((known ..).mp old)).1 new

-- spec: perm.invariant perm.rules
theorem exact_program (p : Valid s cs rs) (q : Valid s cs other) : rs = other :=
  (stage s).unique p q

-- spec: perm.invariant perm.rules
theorem initial_run (p : (stage (initial : State R)).check cs = .ok rs) :
    (∀ r ∈ rs, Safe r.store) ∧ (rs.filterMap newKey).Nodup := by
  have path : Valid initial cs rs := (Stage.accepts ..).mp p
  exact ⟨fun r m => (invariant start path r m).1,
    (increasing path).2.imp (fun h => Nat.ne_of_lt h)⟩

end Reference.Validity.StakeTrace
