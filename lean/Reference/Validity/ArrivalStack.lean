import Reference.Validity.ArrivalAccess

/-! A label receives one availability state per incoming way per
resolved stack component. The frame-write judgment supplies the
constant fields and elements written since the branch point. -/
namespace Reference.Validity.ArrivalStack
open ArrivalMerge ArrivalShape

-- spec: values.open.join
structure State where
  written : Bool
  available : Bool

-- spec: values.open.join
def Full (pre : Bool) (s : State) := s.available = true ∧ (pre = true ∨ s.written = true)

-- spec: values.open.join
def view (pre : Bool) (s : State) : Shape :=
  if s.available && (pre || s.written) then .whole else .moved

-- spec: values.open.join
theorem viewed (pre : Bool) (s : State) : view pre s = .whole ↔ Full pre s := by
  rcases s with ⟨w,b⟩
  cases pre <;> cases w <;> cases b <;> simp [view,Full]

-- spec: values.open.join
def Every (pre : Bool) (xs : List State) := xs ≠ [] ∧ ∀ s ∈ xs, Full pre s

-- spec: values.open.join
def plain : Policy := ⟨.freeLocal,.plain⟩

-- spec: values.open.join
theorem initialized (pre : Bool) (xs : List State) :
    merge plain (xs.map (view pre)) = .ok (some .whole) ↔ Every pre xs := by
  simp [merged,Rule,Same,Every,viewed]

-- spec: values.open.join
def label (pre : Bool) (xs : List State) : Except Unit Bool :=
  if pre && !(xs.all State.available) then .error ()
  else .ok (!xs.isEmpty && xs.all (fun s => s.available && (pre || s.written)))

-- spec: values.open.join
def Holds (pre : Bool) (xs : List State) (b : Bool) :=
  (pre = true → ∀ s ∈ xs, s.available = true) ∧ (b = true ↔ Every pre xs)

-- spec: values.open.join
theorem joined (pre : Bool) (xs : List State) (b : Bool) :
    label pre xs = .ok b ↔ Holds pre xs b := by
  rw [label,exclude_success,Except.ok.injEq,eq_comm (b := b),Bool.eq_iff_iff (a := b)]
  cases pre <;> simp [Holds,Every,Full,List.all_eq_true,-List.all_eq_false]

-- spec: values.open.join
def stage (pre : Bool) : Stage (List State) Bool Unit :=
  Stage.ofDecision (label pre) (Holds pre) (joined pre)

-- spec: values.open.join
theorem agrees (pre : Bool) (xs : List State) (b : Bool) (ok : label pre xs = .ok b) :
    b = true ↔ merge plain (xs.map (view pre)) = .ok (some .whole) :=
  ((joined ..).mp ok).2.trans (initialized ..).symm

-- spec: values.open.join
def read (pre : Nat → Bool) (xs : List (Nat → State)) (cells : List Nat) : Except Unit Unit :=
  if cells.all (fun n => (label (pre n) (xs.map (· n))).toOption == some true)
  then .ok () else .error ()

-- spec: values.open.join
theorem components (pre : Nat → Bool) (xs : List (Nat → State)) (cells : List Nat) :
    read pre xs cells = .ok () ↔
      ∀ n ∈ cells, xs ≠ [] ∧ ∀ f ∈ xs, Full (pre n) (f n) := by
  have init (b : Bool) (ys : List State) :
      ((label b ys).toOption == some true) = true ↔ Every b ys := by
    have test : ((label b ys).toOption == some true) = true ↔ label b ys = .ok true := by
      cases label b ys <;> simp [Except.toOption]
    simp only [test,joined,Holds,iff_true_left,eq_self]
    exact ⟨And.right,fun h => ⟨fun _ s m => (h.2 s m).1,h⟩⟩
  simp only [read,guard_success,and_true,ne_eq,List.all_eq_true,init,Every,
    List.map_eq_nil_iff,List.forall_mem_map]

end Reference.Validity.ArrivalStack
