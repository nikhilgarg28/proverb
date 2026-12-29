import Reference.Validity.JoinSaved

/-! A parameter may stand for a historical value, a named kept
entry, or an anonymous fact. Ordering puts every historical name
before the proof that needs it. Use the same positions on all edges. -/
namespace Reference.Validity.JoinParameter
open JoinOrigin JoinSaved JoinFactFresh JoinFrame JoinSubstitute VersionPath VersionRead

-- spec: elab.join
inductive Slot where
  | old (key : Nat) (p : Place)
  | keep (key : Nat)
  | fact (q : Fact)
  deriving DecidableEq

-- spec: elab.join
structure Columns where
  old : List (Nat × Place)
  kept : List Nat
  facts : List Fact
  deriving DecidableEq

-- spec: elab.join
def fields (c : Columns) :=
  c.old.map (fun x => Slot.old x.1 x.2) ++ c.kept.map Slot.keep ++ c.facts.map Slot.fact

-- spec: elab.join
theorem keeps (c : Columns) (k : Nat) :
    Slot.keep k ∈ fields c ↔ k ∈ c.kept := by
  simp [fields]

-- spec: elab.join
theorem fact (c : Columns) (q : Fact) :
    Slot.fact q ∈ fields c ↔ q ∈ c.facts := by
  simp [fields]

-- spec: elab.join
theorem old (c : Columns) (k : Nat) (p : Place) :
    Slot.old k p ∈ fields c ↔ (k,p) ∈ c.old := by
  simp [fields]

-- spec: elab.join
def expand {T : Type} (f : Place → Tree T) : Fact → Tree T
  | .rigid n => .rigid n
  | .ref p => f p
  | .app a b => .app (expand f a) (expand f b)

-- spec: elab.join core.check.join
theorem expansion (t : Fact) (env : Env) (f : Place → Template) (g : Place → Term)
    (h : ∀ p ∈ refs t, Reads env (f p) (g p)) :
    Reads env (expand f t) (expand g t) := by
  induction t with
  | rigid => exact .rigid
  | ref => exact h _ List.mem_cons_self
  | app _ _ a b =>
    rw [refs,List.forall_mem_append] at h
    exact .app (a h.1) (b h.2)

-- spec: elab.join
structure Names where
  now : Place → Template
  snapshot : Place → Template

-- spec: elab.join logic.kept
def position (r : Nat × Place) : List (Nat × Place) → Option Nat
  | [] => none
  | x :: xs => if r = x then some 0 else (position r xs).map Nat.succ

-- spec: elab.join logic.kept
theorem located (r : Nat × Place) (xs : List (Nat × Place)) :
    (∃ i, position r xs = some i) ↔ r ∈ xs := by
  induction xs with
  | nil => simp [position]
  | cons x xs ih =>
    rw [position,List.mem_cons,← ih]
    by_cases eq : r = x
    · simp [eq]
    · cases h : position r xs <;> simp [eq]

-- spec: elab.join core.check.join
theorem correct {xs : List (Nat × Place)} (h : position r xs = some i) :
    xs[i]? = some r := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rw [position] at h
    split at h
    · cases h; simp [*]
    · obtain ⟨_,m,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.getElem?_cons_succ,ih m]

-- spec: elab.join logic.kept
def atProof (c : Columns) (n : Names) (k : Nat) (p : Place) : Template :=
  match position (k,p) c.old with
  | some i => .ref (.arg i)
  | none => n.now p

-- spec: elab.join
def parameter (b : Bindings) (c : Columns) (n : Names) : Slot → Template
  | .old _ p => n.snapshot p
  | .keep k => expand (atProof c n k) (b.type k)
  | .fact q => expand n.now q

-- spec: elab.join
structure Values where
  saved : Nat → Place → Term
  kept : Nat → Term
  fact : Fact → Term

-- spec: elab.join
def supply (v : Values) : Slot → Term
  | .old k p => v.saved k p
  | .keep k => v.kept k
  | .fact q => v.fact q

-- spec: elab.join
def earlier (c : Columns) (v : Values) :=
  c.old.map fun r => v.saved r.1 r.2

-- spec: elab.join core.check.join
theorem first (c : Columns) (v : Values) :
    (fields c).map (supply v) =
      earlier c v ++ (c.kept.map v.kept ++ c.facts.map v.fact) := by
  simp only [fields,List.map_append,List.map_map,List.append_assoc]
  rfl

-- spec: elab.join core.check.join logic.kept
theorem old_value (c : Columns) (v : Values) (n : Names) (vs rest : List Term)
    (m : (k,p) ∈ c.old) :
    Reads ⟨vs,earlier c v ++ rest⟩ (atProof c n k p) (v.saved k p) := by
  obtain ⟨i,h⟩ := (located ..).mpr m
  rw [atProof,h]
  apply Reads.earlier
  have g := correct h
  have lt := (List.getElem?_eq_some_iff.mp g).1
  simp only [earlier,List.getElem?_append_left (by simpa using lt :
    i < (c.old.map (fun r => v.saved r.1 r.2)).length),List.getElem?_map,g,Option.map_some]

-- spec: elab.join core.check.join logic.kept
theorem applied (b : Bindings) (c : Columns) (n : Names) (v : Values) (vs rest : List Term)
    (k : Nat) (now : Place → Term)
    (h : ∀ p ∈ refs (b.type k), (k,p) ∉ c.old →
      Reads ⟨vs,earlier c v ++ rest⟩ (n.now p) (now p)) :
    Reads ⟨vs,earlier c v ++ rest⟩ (parameter b c n (.keep k))
      (expand (fun p => if (position (k,p) c.old).isSome then v.saved k p else now p) (b.type k)) := by
  apply expansion
  intro p m
  cases g : position (k,p) c.old with
  | some i =>
    simp only [Option.isSome_some,ite_true]
    exact old_value c v n vs rest ((located ..).mp ⟨i,g⟩)
  | none =>
    simp only [atProof,g,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact h p m (by rw [← located,g]; simp)

end Reference.Validity.JoinParameter
