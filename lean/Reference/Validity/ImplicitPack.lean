import Reference.Validity.FieldVisits

/-! Whole-use projection. V is the term reconstructed after checking the
field types. Equality obligations on dependent indices are a separate
premise. No whole-use reason authorizes inventing a missing field. -/
namespace Reference.Validity.ImplicitPack
open ScopeEnd FieldVisits

variable {V : Type}

-- spec: values.open.close
inductive Use where
  | pass | borrow | method | result | drop

-- spec: values.open.close values.open.owned values.open.borrowed
inductive Built : Tree V → V → Prop where
  | intact : Built (.whole d v) v
  | record {ps : List (Tree V × V)} {b : List V → V} :
      (∀ p ∈ ps, Built p.1 p.2) →
      Built (.opened d ticket b (ps.map Prod.fst)) (b (ps.map Prod.snd))

-- spec: values.open.close values.open.owned values.open.borrowed
def pack : Tree V → Option V
  | .moved => none
  | .whole _ v => some v
  | .opened _ _ b fs => (gather (fs.map pack)).map b

-- spec: values.open.close values.open.owned values.open.borrowed
theorem built (t : Tree V) (v : V) : pack t = some v ↔ Built t v := by
  induction t using Tree.rec (motive_2 := fun fs =>
      ∀ f ∈ fs, ∀ v, pack f = some v ↔ Built f v) generalizing v with
  | nil _ h => cases h
  | cons f fs hf hs a h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact hf _
    · exact hs _ h _
  | moved =>
    rw [pack]
    exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  | whole d a =>
    rw [pack]
    exact ⟨fun h => Option.some.inj h ▸ Built.intact, by intro h; cases h; rfl⟩
  | opened d p b fs ih =>
    rw [pack, Option.map_eq_some_iff]
    constructor
    · rintro ⟨xs,h,rfl⟩
      obtain ⟨ps,rfl,rfl,hp⟩ := (mapped pack fs Built ih xs).mp h
      exact .record hp
    · intro h
      cases h with
      | record hp =>
        exact ⟨_,(mapped pack _ Built ih _).mpr ⟨_,rfl,rfl,hp⟩,rfl⟩

-- spec: values.open.close values.open.borrowed
theorem initialized (t : Tree V) :
    (∃ v, Built t v) ↔ ¬ Inside .moved t := by
  simp only [← built]
  induction t using Tree.rec (motive_2 := fun fs =>
      ∀ f ∈ fs, (∃ v, pack f = some v) ↔ ¬ Inside .moved f) with
  | nil _ h => cases h
  | cons f fs hf hs a h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact hf
    · exact hs _ h
  | moved =>
    rw [pack]
    exact iff_of_false (by rintro ⟨_,h⟩; cases h) (fun h => h .here)
  | whole _ v => exact ⟨fun _ h => (by cases h),fun _ => ⟨v,by rw [pack]⟩⟩
  | opened d p b fs ih =>
    rw [pack]
    constructor
    · rintro ⟨_,he⟩ path
      obtain ⟨xs,h,_⟩ := Option.map_eq_some_iff.mp he
      cases path with
      | child mem sub =>
        exact (ih _ mem).mp ((total ..).mp ⟨xs,h⟩ _ mem) sub
    · intro no
      obtain ⟨xs,h⟩ := (total pack fs).mpr fun f m =>
        (ih f m).mpr fun s => no (.child m s)
      exact ⟨b xs,by rw [h]; rfl⟩

-- spec: values.open.close values.open.borrowed
def install (t : Tree V) (v : V) : Tree V :=
  match t with
  | .moved => .moved
  | .whole d _ | .opened d .. => .whole d v

-- spec: values.open.close
structure Request (V : Type) where
  use : Use
  place : Tree V

-- spec: values.open.close values.open.borrowed
def close (r : Request V) : Except Unit (Use × Tree V) :=
  match pack r.place with
  | none => .error ()
  | some v => .ok (r.use,install r.place v)

-- spec: values.open.close values.open.borrowed
def Closes (r : Request V) (out : Use × Tree V) :=
  ∃ v, Built r.place v ∧ out = (r.use,install r.place v)

-- spec: values.open.close values.open.borrowed
theorem closed (r : Request V) (out : Use × Tree V) :
    close r = .ok out ↔ Closes r out := by
  unfold close Closes
  simp only [← built]
  cases pack r.place <;> simp [eq_comm]

-- spec: values.open.close values.open.borrowed
def stage (V : Type) : Stage (Request V) (Use × Tree V) Unit :=
  Stage.ofDecision close Closes closed

-- spec: values.open.close values.open.borrowed
theorem restored {t : Tree V} (h : Closes ⟨u,t⟩ out) :
    ∃ d v, out = (u,.whole d v) ∧ Built t v := by
  obtain ⟨v,h,rfl⟩ := h
  change Built t v at h
  cases t with
  | moved => cases h
  | whole d _ | opened d _ _ _ => exact ⟨d,v,rfl,h⟩

-- spec: values.open.close values.open.borrowed
theorem required (t : Tree V) (u : Use) :
    (∃ out, Closes ⟨u,t⟩ out) ↔ ¬ Inside .moved t := by
  rw [← initialized]
  exact ⟨fun ⟨_,v,h,_⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨_,v,h,rfl⟩⟩

end Reference.Validity.ImplicitPack
