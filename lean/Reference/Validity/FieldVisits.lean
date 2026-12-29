import Reference.Validity.ScopeEnd

/-! Positional witnesses for visits to fields. Equal fields have separate
positions. A derivation must account for each occurrence, in order. -/
namespace Reference.Validity.FieldVisits

variable {A B : Type}

-- spec: values.open.close values.open.owned values.drop.fields-out
def gather : List (Option B) → Option (List B)
  | [] => some []
  | none :: _ => none
  | some y :: ys => (gather ys).map (y :: ·)

-- spec: values.open.close values.open.owned values.drop.fields-out
theorem paired (f : A → Option B) (xs : List A) (ys : List B) :
    gather (xs.map f) = some ys ↔
    ∃ ps : List (A × B), ps.map Prod.fst = xs ∧ ps.map Prod.snd = ys ∧
      ∀ p ∈ ps, f p.1 = some p.2 := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h
      exact ⟨[],rfl,Option.some.inj h,fun _ m => by cases m⟩
    · rintro ⟨(_|⟨⟨x,y⟩,ps⟩),h,rfl,_⟩
      · rfl
      · cases h
  | cons x xs ih =>
    constructor
    · simp only [List.map_cons]
      cases he : f x with
      | none => intro h; cases h
      | some y =>
        rw [gather]
        cases ht : gather (xs.map f) with
        | none => intro h; cases h
        | some zs =>
          intro h
          obtain ⟨ps,hx,hy,hp⟩ := (ih zs).mp ht
          refine ⟨(x,y)::ps,congrArg (x :: ·) hx,
            (congrArg (y :: ·) hy).trans (Option.some.inj h),?_⟩
          intro p m
          rcases List.mem_cons.mp m with rfl | m
          · exact he
          · exact hp _ m
    · rintro ⟨(_|⟨⟨a,b⟩,ps⟩),h,rfl,hp⟩
      · cases h
      · obtain ⟨rfl,rfl⟩ := List.cons.inj h
        have tail := (ih (ps.map Prod.snd)).mpr
          ⟨ps,rfl,rfl,fun p m => hp p (List.mem_cons_of_mem _ m)⟩
        have head : f a = some b := hp (a,b) (List.mem_cons_self ..)
        rw [List.map_cons,head,gather,tail]
        rfl

-- spec: values.open.close values.open.owned values.drop.fields-out
theorem total (f : A → Option B) (xs : List A) :
    (∃ ys, gather (xs.map f) = some ys) ↔ ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (by cases m), fun _ => ⟨[],rfl⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨ys,h⟩ a ha
      obtain ⟨ps,hx,_,hp⟩ := (paired ..).mp h
      rw [← hx] at ha
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp ha
      exact ⟨_,hp p m⟩
    · intro h
      obtain ⟨y,hy⟩ := h x (List.mem_cons_self ..)
      obtain ⟨ys,hys⟩ := ih.mpr fun a m => h a (List.mem_cons_of_mem _ m)
      exact ⟨y::ys,by rw [List.map_cons,hy,gather,hys]; rfl⟩

-- spec: values.open.close values.open.owned values.drop.fields-out
theorem mapped (f : A → Option B) (xs : List A) (R : A → B → Prop)
    (ih : ∀ x ∈ xs, ∀ y, f x = some y ↔ R x y) (ys : List B) :
    gather (xs.map f) = some ys ↔
    ∃ ps : List (A × B), ps.map Prod.fst = xs ∧ ps.map Prod.snd = ys ∧
      ∀ p ∈ ps, R p.1 p.2 := by
  rw [paired]
  constructor <;> rintro ⟨ps,rfl,rfl,h⟩ <;> refine ⟨ps,rfl,rfl,fun p m => ?_⟩
  · exact (ih p.1 (List.mem_map_of_mem m) _).mp (h p m)
  · exact (ih p.1 (List.mem_map_of_mem m) _).mpr (h p m)

end Reference.Validity.FieldVisits
