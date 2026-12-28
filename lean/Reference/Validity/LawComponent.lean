import Reference.Validity.LawReview

/-! One report per component containing a strict evidence cycle.
Vertices retain the originating declaration, even in another file.
The order of the plan supplies diagnostic priority only. -/
namespace Reference.Validity.LawComponent
open EvidenceOrder
open StrategyCycle (Edge)

-- spec: core.check.generic-logic
def Related (ds : List Edge) (i j : Nat) := Path ds i j ∧ Path ds j i

-- spec: core.check.generic-logic
theorem trans (ds : List Edge) (i j k : Nat) (l : Path ds i j) (r : Path ds j k) :
    Path ds i k := by
  induction l with
  | same => exact r
  | step mem seen _ ih => exact .step mem seen (ih r)

-- spec: core.check.generic-logic
theorem together (ds : List Edge) (i j k : Nat) (l : Related ds i j) (r : Related ds j k) :
    Related ds i k :=
  ⟨trans _ _ _ _ l.1 r.1,trans _ _ _ _ r.2 l.2⟩

-- spec: core.check.generic-logic
def InCycle (ds : List Edge) (i : Nat) :=
  ∃ e ∈ ds, e.kind ≠ .call ∧ Path ds i e.source ∧ Path ds e.target i

-- spec: core.check.generic-logic
def member (ds : List Edge) (i : Nat) :=
  ds.any fun e => strict e.kind && reaches ds i e.source && reaches ds e.target i

-- spec: core.check.generic-logic
theorem included (ds : List Edge) (i : Nat) : member ds i = true ↔ InCycle ds i := by
  simp [member,InCycle,marked,reached,and_assoc]

-- spec: core.check.generic-logic
theorem shared (ds : List Edge) (i j : Nat) (bad : InCycle ds i) (h : Related ds i j) :
    InCycle ds j := by
  obtain ⟨e,mem,strict,l,r⟩ := bad
  exact ⟨e,mem,strict,trans _ _ _ _ h.2 l,trans _ _ _ _ r h.1⟩

-- spec: core.check.generic-logic
def First (ds : List Edge) (i : Nat) := InCycle ds i ∧ ∀ j, Related ds i j → i ≤ j

-- spec: core.check.generic-logic
def first (ds : List Edge) (i : Nat) :=
  member ds i && !(List.range i).any fun j => reaches ds i j && reaches ds j i

-- spec: core.check.generic-logic
theorem selected (ds : List Edge) (i : Nat) : first ds i = true ↔ First ds i := by
  simp only [first,First,Bool.and_eq_true,included,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,List.mem_range,reached]
  have iff : (¬ ∃ j, j < i ∧ Path ds i j ∧ Path ds j i) ↔ ∀ j, Related ds i j → i ≤ j :=
    ⟨fun no j h => Nat.le_of_not_lt fun lt => no ⟨j,lt,h⟩,
     fun least ⟨j,lt,h⟩ => Nat.not_lt_of_ge (least j h) lt⟩
  exact and_congr_right fun _ => iff

-- spec: core.check.generic-logic
theorem exists_first (ds : List Edge) (i : Nat) (bad : InCycle ds i) :
    ∃ j, Related ds i j ∧ First ds j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases test : (List.range i).any (fun j => reaches ds i j && reaches ds j i) with
    | false =>
      exact ⟨i,⟨.same,.same⟩,(selected ..).mp (by simp [first,included,bad,test])⟩
    | true =>
      obtain ⟨j,lt,h⟩ := List.any_eq_true.mp test
      have rel : Related ds i j := by simpa only [Related,Bool.and_eq_true,reached] using h
      obtain ⟨k,winner,yes⟩ := ih j (List.mem_range.mp lt) (shared _ _ _ bad rel)
      exact ⟨k,together _ _ _ _ rel winner,yes⟩

-- spec: core.check.generic-logic
theorem unique (ds : List Edge) (i j : Nat) (a : First ds i) (b : First ds j)
    (h : Related ds i j) : i = j := Nat.le_antisymm (a.2 j h) (b.2 i ⟨h.2,h.1⟩)

end Reference.Validity.LawComponent
