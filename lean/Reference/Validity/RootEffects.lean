import Reference.Validity.RootDuplicate
import Reference.Validity.RootPower

/-! A duplicate operation may change multiplicities, never the set of roots or the sequence of local and memory rights. The retained receiver and the output may be used independently. -/
namespace Reference.Validity.RootEffects
open RootKind RootDuplicate

-- spec: perm.root.duplicate
def keep : Token → Bool
  | .root _ => false
  | _ => true

-- spec: perm.root.duplicate
def borrowed (s : Store) := s.filterMap fun
  | .root k => some k
  | _ => none

-- spec: perm.root.duplicate
theorem lent (s : Store) (k : Kind) : k ∈ borrowed s ↔ .root k ∈ s := by
  simp only [borrowed,List.mem_filterMap]
  constructor
  · rintro ⟨t,m,h⟩
    cases t <;> simp at h
    subst k
    exact m
  · exact fun m => ⟨.root k,m,rfl⟩

variable {s t : Store}

-- spec: perm.root.duplicate
def Operation (s t : Store) := ∃ i o, Valid ⟨s,i,.duplicateMut⟩ o ∧ t = o.store

-- spec: perm.root perm.root.duplicate
theorem conserves (h : Operation s t) :
    t.filter keep = s.filter keep ∧ (∀ k, (Token.root k ∈ t ↔ Token.root k ∈ s)) := by
  obtain ⟨i,o,⟨_,a,e,_⟩,rfl⟩ := h
  change o.store = s ++ _ at e
  have old : Token.root o.returned ∈ s := List.mem_of_getElem? a
  rw [e]
  constructor
  · simp [keep]
  · intro k
    rw [List.mem_append,List.mem_singleton]
    exact ⟨fun m => m.elim id (fun eq => eq.symm ▸ old),Or.inl⟩

-- spec: perm.root perm.root.duplicate
theorem histories (h : Steps Operation s t) :
    t.filter keep = s.filter keep ∧ (∀ k, (Token.root k ∈ t ↔ Token.root k ∈ s)) := by
  induction h with
  | refl => exact ⟨rfl,fun _ => Iff.rfl⟩
  | next step _ ih =>
    have a := conserves step
    exact ⟨ih.1.trans a.1,fun k => (ih.2 k).trans (a.2 k)⟩

-- spec: perm.root perm.root.duplicate perm.root.spawn perm.root.deadlock
theorem authority (h : Steps Operation s t) (a : RootPower.Act) :
    RootPower.Authorized (borrowed t) a ↔ RootPower.Authorized (borrowed s) a := by
  have eq (k : Kind) : k ∈ borrowed t ↔ k ∈ borrowed s := by
    rw [lent,lent,(histories h).2]
  cases a <;> simp only [RootPower.Authorized,eq]

-- spec: perm.root.duplicate
theorem extend (s : Store) (i : Nat) (k : Kind) (a : s[i]? = some (.root k)) :
    Operation s (s ++ [.root k]) := by
  exact ⟨i,_,(Stage.accepts ..).mp (accepts a),rfl⟩

-- spec: perm.root.duplicate
theorem repeatable (k : Kind) (n : Nat) :
    Steps Operation [.root k] (.root k :: List.replicate n (.root k)) := by
  suffices many : ∀ (s : Store), s[0]? = some (.root k) →
      Steps Operation s (s ++ List.replicate n (.root k)) by
    exact many [.root k] rfl
  induction n with
  | zero => intro s _; simp; exact .refl
  | succ n ih =>
    intro s a
    obtain ⟨ok,_⟩ := List.getElem?_eq_some_iff.mp a
    have more := ih (s ++ [.root k]) (by rw [List.getElem?_append_left ok]; exact a)
    rw [List.replicate_succ]
    exact .next (extend _ _ _ a) (by simpa using more)

end Reference.Validity.RootEffects
