import Reference.Validity.ViewRange

/-! Track initialization separately from knowledge of a value. Index
bounds, address and frame typing are prior obligations. The footprint
of a dynamic read is the whole array. Dynamic writes add no definite
cell. This projection does not model instruction results. -/
namespace Reference.Validity.PartStack
open ViewRange

-- spec: asm.stack core.check.element
inductive Selection where
  | fixed (r : Span)
  | dynamic

-- spec: asm.stack core.check.element
def contains (r : Span) (i : Nat) := r.lo ≤ i ∧ i < r.hi

-- spec: asm.stack core.check.element
def written (writes : List Selection) (i : Nat) : Bool :=
  writes.any fun x => match x with
    | .fixed r => decide (r.lo ≤ i ∧ i < r.hi)
    | .dynamic => false

-- spec: asm.stack core.check.element
theorem marked (writes : List Selection) (i : Nat) :
    written writes i = true ↔ ∃ r, .fixed r ∈ writes ∧ contains r i := by
  rw [written,List.any_eq_true]
  constructor
  · rintro ⟨r,m,h⟩
    cases r with
    | fixed r => exact ⟨r,m,by simpa [contains] using h⟩
    | dynamic => cases h
  · rintro ⟨r,m,h⟩
    exact ⟨.fixed r,m,by simpa [contains] using h⟩

-- spec: asm.stack core.check.element
def needed (n : Nat) : Selection → Span
  | .fixed r => r
  | .dynamic => ⟨0,n⟩

-- spec: asm.stack core.check.element
def read (n : Nat) (writes : List Selection) (s : Selection) : Except Unit Unit :=
  let r := needed n s
  if (List.range r.hi).all (fun i => decide (i < r.lo) || written writes i) then
    .ok ()
  else .error ()

-- spec: asm.stack core.check.element
def Available (n : Nat) (writes : List Selection) (s : Selection) :=
  ∀ i, contains (needed n s) i → ∃ r, .fixed r ∈ writes ∧ contains r i

-- spec: asm.stack core.check.element
theorem available (n : Nat) (writes : List Selection) (s : Selection) (u : Unit) :
    read n writes s = .ok u ↔ Available n writes s := by
  cases u
  simp only [read,guard_success,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq,marked,and_true,Available,contains]
  constructor
  · exact fun h i b => (h i b.2).resolve_left (Nat.not_lt_of_le b.1)
  · intro h i b
    rcases Nat.lt_or_ge i (needed n s).lo with a|a
    · exact .inl a
    · exact .inr (h i ⟨a,b⟩)

-- spec: asm.stack core.check.element
def stage (n : Nat) (writes : List Selection) : Stage Selection Unit Unit :=
  Stage.ofDecision (read n writes) (fun s _ => Available n writes s) (available n writes)

-- spec: asm.stack core.check.element
theorem both :
    read 4 [.fixed ⟨0,2⟩,.fixed ⟨2,4⟩] .dynamic = .ok () ∧
    read 2 [.fixed ⟨0,1⟩,.fixed ⟨1,2⟩] .dynamic = .ok () ∧
    read 2 [.fixed ⟨0,1⟩] (.fixed ⟨1,2⟩) = .error () ∧
    read 1 [] (.fixed ⟨0,1⟩) = .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: asm.stack core.check.element
theorem unknown (n : Nat) (ws : List Selection) (s : Selection) :
    read n (.dynamic :: ws) s = read n ws s := by
  have e : written (.dynamic :: ws) = written ws := rfl
  simp only [read,e]

-- spec: asm.stack core.check.element
theorem lost :
    read 2 [.dynamic,.fixed ⟨0,1⟩] (.fixed ⟨0,1⟩) = .ok () ∧
    read 2 [.dynamic,.fixed ⟨0,1⟩] .dynamic = .error () ∧
    ∃ i : Nat, i < 2 ∧ ([1,0].set i 9)[0]? ≠ some 1 :=
  ⟨rfl,rfl,0,by decide,by decide⟩

end Reference.Validity.PartStack
