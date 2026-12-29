import Reference.Validity.JoinBoundary

/-! Read a continuation at its declaration, not at any predecessor.
A variable has the address of its unique listed root. Its descendants
are projections of that variable. For an enclosing record retain the
unchanged base and an ordered list of subrecord replacements. -/
namespace Reference.Validity.JoinView
open VersionPath JoinRegion JoinFrame JoinHead

-- spec: core.check.join core.check.loop
inductive Content where
  | original (v : Option Term)
  | projection (root : Place) (suffix : List Nat)
  | patched (original : Option Term) (updates : List Place)
  deriving DecidableEq

-- spec: core.check.join core.check.loop
def observe (old : Store) (ws : List Place) (p : Place) : Content :=
  match ws.find? (fun w => covers w p) with
  | some w => .projection w (p.path.drop w.path.length)
  | none =>
    match ws.filter (covers p) with
    | [] => .original (old.contents p)
    | w::more => .patched (old.contents p) (w::more)

-- spec: core.check.join core.check.loop
def Reads (old : Store) (ws : List Place) (p : Place) : Content → Prop
  | .original v => ¬ Changed ws p ∧ v = old.contents p
  | .projection w suffix => ws.find? (fun x => covers x p) = some w ∧
      p.path = w.path ++ suffix
  | .patched base updates =>
      (∀ w ∈ ws, ¬Covers w p) ∧ base = old.contents p ∧
      updates = ws.filter (covers p) ∧ updates ≠ []

-- spec: core.check.join core.check.loop
theorem no_above (ws : List Place) (p : Place) :
    ws.find? (fun x => covers x p) = none ↔ ∀ w ∈ ws, ¬Covers w p := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    rw [List.find?_cons,List.forall_mem_cons,← covered x p]
    cases covers x p <;> simp [ih]

-- spec: core.check.join core.check.loop
theorem no_below (ws : List Place) (p : Place) :
    ws.filter (covers p) = [] ↔ ∀ w ∈ ws, ¬Covers p w := by
  induction ws with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons w ws ih =>
    rw [List.filter_cons,List.forall_mem_cons,← covered p w]
    cases covers p w <;> simp only [Bool.false_eq_true,ite_false,ite_true,not_true_eq_false,
      not_false_eq_true,ih,true_and,false_and,List.cons_ne_nil]

-- spec: core.check.join core.check.loop
theorem quiet (ws : List Place) (p : Place) :
    ¬Changed ws p ↔ (ws.find? (fun x => covers x p) = none ∧ ws.filter (covers p) = []) := by
  rw [no_above,no_below]
  constructor
  · intro h
    exact ⟨fun w m c => h ⟨_,m,(JoinRegion.split ..).mpr (.inl c)⟩,
      fun w m c => h ⟨_,m,(JoinRegion.split ..).mpr (.inr c)⟩⟩
  · rintro ⟨a,b⟩ ⟨w,m,c⟩
    exact ((JoinRegion.split ..).mp c).elim (a w m) (b w m)

-- spec: core.check.join core.check.loop
theorem equal_suffix {ws : List Place} {w p : Place} (found : ws.find? (fun x => covers x p) = some w) :
    p.path = w.path ++ p.path.drop w.path.length := by
  obtain ⟨xs,h⟩ := ((covered w p).mp (show covers w p = true from List.find?_some (p := fun x => covers x p) found)).2
  rw [← h,List.drop_left]

-- spec: core.check.join core.check.loop
theorem observed (old : Store) (ws : List Place) (p : Place) (v : Content) :
    observe old ws p = v ↔ Reads old ws p v := by
  constructor
  · rintro rfl
    rw [observe]; split
    · next w h => exact ⟨h,equal_suffix h⟩
    · next h =>
      split
      · next e => exact ⟨(quiet ..).mpr ⟨h,e⟩,rfl⟩
      · next e => exact ⟨(no_above ..).mp h,rfl,e.symm,List.cons_ne_nil _ _⟩
  · cases v with
    | original =>
      rintro ⟨u,rfl⟩
      obtain ⟨a,b⟩ := (quiet ..).mp u
      rw [observe,a,b]
    | projection w suffix =>
      rintro ⟨h,s⟩
      have eq := List.append_cancel_left ((equal_suffix h).symm.trans s)
      simp only [observe,h,eq]
    | patched v us =>
      rintro ⟨a,rfl,h,ne⟩
      rw [observe,(no_above ..).mpr a,← h]
      cases us with
      | nil => exact (ne rfl).elim
      | cons => rfl

-- spec: core.check.join core.check.loop
def stage (old : Store) (ws : List Place) : Stage Place Content Unit :=
  Stage.ofDecision (fun p => Except.ok (ε := Unit) (observe old ws p))
    (Reads old ws) (by intro p v; rw [Except.ok.injEq,observed])

-- spec: core.check.join core.check.loop
theorem fresh (m : p ∈ ws) (free : ∀ q ∈ ws, Covers q p → q = p) (old : Store) :
    observe old ws p = .projection p [] := by
  apply (observed ..).mpr
  refine ⟨?_,(List.append_nil _).symm⟩
  cases eq : ws.find? (fun x => covers x p) with
  | none => exact ((no_above ..).mp eq _ m (self _)).elim
  | some w =>
    exact congrArg some (free w (List.mem_of_find?_eq_some eq) ((covered w p).mp (List.find?_some (p := fun x => covers x p) eq)))

-- spec: core.check.join core.check.loop
theorem untouched (old : Store) (p : Place) (ws : List Place) :
    observe old ws p = .original (old.contents p) ↔ ¬Changed ws p := by
  rw [observed,Reads,and_iff_left rfl]

end Reference.Validity.JoinView
