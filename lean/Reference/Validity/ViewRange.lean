import Reference.Validity.ViewSnapshot

/-! Bounds are interpreted in the snapshot before the projection.
For the check on content terms see the projection rules separately. -/
namespace Reference.Validity.ViewRange
open ViewSnapshot

variable {w : Nat} {A : Type}

-- spec: types.slice core.check.len core.check.element
structure Span where
  lo : Nat
  hi : Nat

-- spec: types.slice core.check.len core.check.element
def Bounded (s : Snap w A) (r : Span) : Prop :=
  r.lo ≤ r.hi ∧ r.hi ≤ s.items.length

-- spec: types.slice core.check.len core.check.element
def part (xs : List A) (r : Span) := (xs.take r.hi).drop r.lo

-- spec: types.slice core.check.len core.check.element
theorem distance (s : Snap w A) (r : Span) (h : Bounded s r) :
    (part s.items r).length = r.hi - r.lo ∧
    (part s.items r).length ≤ r.hi ∧ r.hi < 2^w := by
  rw [part,List.length_drop,List.length_take_of_le h.2]
  exact ⟨rfl,Nat.sub_le ..,Nat.lt_of_le_of_lt h.2 s.fits⟩

-- spec: types.slice core.check.len core.check.element
def range (s : Snap w A) (r : Span) : Except Unit (Snap w A) :=
  if r.lo ≤ r.hi ∧ r.hi ≤ s.items.length then record w (part s.items r)
  else .error ()

-- spec: types.slice core.check.len core.check.element
theorem taken (s : Snap w A) (r : Span) (t : Snap w A) :
    range s r = .ok t ↔ Bounded s r ∧ t.items = part s.items r := by
  simp only [range,guard_success,Bounded,recorded]

-- spec: types.slice core.check.len core.check.element
def stage (s : Snap w A) : Stage Span (Snap w A) Unit :=
  Stage.ofDecision (range s) (fun r t => Bounded s r ∧ t.items = part s.items r) (taken s)

-- spec: types.slice core.check.len core.check.element
theorem fits (s : Snap w A) (r : Span) :
    (∃ t, range s r = .ok t) ↔ Bounded s r := by
  constructor
  · rintro ⟨t,h⟩; exact ((taken ..).mp h).1
  · intro h
    obtain ⟨_,l,u⟩ := distance s r h
    exact ⟨⟨_,Nat.lt_of_le_of_lt l u⟩,(taken ..).mpr ⟨h,rfl⟩⟩

-- spec: types.slice core.check.len core.check.element
theorem length {s t : Snap w A} {r : Span} (h : range s r = .ok t) :
    (size t).val + r.lo = r.hi ∧ (size t).val ≤ r.hi ∧ r.hi < 2^w := by
  obtain ⟨b,p⟩ := (taken ..).mp h
  obtain ⟨e,l,u⟩ := distance s r b
  simp only [size,p]
  exact ⟨by rw [e,Nat.sub_add_cancel b.1],l,u⟩

-- spec: types.slice core.check.element
theorem content {s t : Snap w A} {r : Span} (h : range s r = .ok t)
    (i : Nat) (inRange : i < (size t).val) : t.items[i]? = s.items[r.lo + i]? := by
  have l := (length h).1
  have upper : r.lo + i < r.hi := by omega
  rw [((taken ..).mp h).2,part,List.getElem?_drop,List.getElem?_take,ite_eq_left upper]

-- spec: types.slice core.check.len
theorem whole (s : Snap w A) : range s ⟨0,(size s).val⟩ = .ok s := by
  apply (taken ..).mpr
  simp [Bounded,part,size]

-- spec: types.slice core.ctx.unsized core.check.call.part
def splice (xs : List A) (r : Span) (ys : List A) : List A :=
  xs.take r.lo ++ ys ++ xs.drop r.hi

-- spec: types.slice core.ctx.unsized core.check.call.part
theorem restored {s t u : Snap w A} {r : Span} {ys : List (List A)}
    (h : range s r = .ok t) (writes : History t ys u) :
    ∃ v, next s (splice s.items r u.items) = .ok v := by
  obtain ⟨⟨a,b⟩,_⟩ := (taken ..).mp h
  have eq := congrArg Fin.val (stable writes).1
  have n := (length h).1
  simp only [size] at eq n
  have same : (splice s.items r u.items).length = s.items.length := by
    simp only [splice,List.length_append,List.length_take_of_le (Nat.le_trans a b),List.length_drop]
    omega
  exact ⟨⟨_,same ▸ s.fits⟩,(changed ..).mpr ⟨rfl,same⟩⟩

-- spec: types.slice core.ctx.unsized core.check.replace
theorem replaced (s : Snap w A) (i : Nat) (x : A) (h : i < s.items.length) :
    ∃ t, next s (s.items.set i x) = .ok t ∧ t.items[i]? = some x := by
  have same : (s.items.set i x).length = s.items.length := by simp
  exact ⟨⟨_,same ▸ s.fits⟩,(changed ..).mpr ⟨rfl,same⟩,by simp [h]⟩

end Reference.Validity.ViewRange
