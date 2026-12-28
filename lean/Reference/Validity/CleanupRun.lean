import Reference.Validity.FieldCleanup

/-! Run every required call in the environment left by its predecessor.
The argument is the ordinary call judgment specialized to a destructor
and its value. This projection is parametric in the permission logic.
The returned program retains the list of sites, including pure erasures. -/
namespace Reference.Validity.CleanupRun
open FieldCleanup ScopeEnd

variable {V S : Type}

-- spec: values.drop.call values.drop.fields-out values.open.owned
structure Calls (V S : Type) where
  written : V → Stage S S Unit
  supplied : V → Stage S S Unit

variable (c : Calls V S)

-- spec: values.drop.call values.drop.fields-out values.open.owned
inductive Run : List (Site V) → S → S → Prop where
  | nil : Run [] s s
  | plain : Run xs s t → Run (.plain v :: xs) s t
  | own : (c.written v).valid s u → Run xs u t → Run (.own v :: xs) s t
  | supplied : (c.supplied v).valid s u → Run xs u t → Run (.supplied v :: xs) s t

-- spec: values.drop.call values.drop.fields-out values.open.owned
def run : List (Site V) → S → Except Unit S
  | [], s => .ok s
  | .plain _ :: xs,s => run xs s
  | .own v :: xs,s => (c.written v).check s |>.bind (run xs)
  | .supplied v :: xs,s => (c.supplied v).check s |>.bind (run xs)

-- spec: values.drop.call values.drop.fields-out values.open.owned
theorem stepped (xs : List (Site V)) (s t : S) :
    run c xs s = .ok t ↔ Run c xs s t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => (Except.ok.inj h : s = t) ▸ Run.nil,by intro h; cases h; rfl⟩
  | cons x xs ih =>
    cases x with
    | plain => exact ⟨fun h => .plain ((ih s).mp h),by rintro h; cases h; exact (ih _).mpr ‹_›⟩
    | own v =>
      rw [run]
      constructor
      · cases e : (c.written v).check s with
        | error => intro h; cases h
        | ok u => exact fun h => .own (((c.written v).accepts ..).mp e) ((ih u).mp h)
      · intro h
        cases h with
        | own first tail => rw [((c.written v).accepts ..).mpr first]; exact (ih _).mpr tail
    | supplied v =>
      rw [run]
      constructor
      · cases e : (c.supplied v).check s with
        | error => intro h; cases h
        | ok u => exact fun h => .supplied (((c.supplied v).accepts ..).mp e) ((ih u).mp h)
      · intro h
        cases h with
        | supplied first tail => rw [((c.supplied v).accepts ..).mpr first]; exact (ih _).mpr tail

-- spec: values.drop.call values.drop.fields-out
theorem split_order (xs ys : List (Site V)) (s t : S) :
    Run c (xs ++ ys) s t ↔ ∃ u, Run c xs s u ∧ Run c ys u t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun h => ⟨s,.nil,h⟩,by rintro ⟨_,h,r⟩; cases h; exact r⟩
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | plain rest =>
        obtain ⟨u,hx,hy⟩ := (ih _).mp rest
        exact ⟨u,.plain hx,hy⟩
      | own step rest =>
        obtain ⟨u,hx,hy⟩ := (ih _).mp rest
        exact ⟨u,.own step hx,hy⟩
      | supplied step rest =>
        obtain ⟨u,hx,hy⟩ := (ih _).mp rest
        exact ⟨u,.supplied step hx,hy⟩
    · rintro ⟨u,hx,hy⟩
      cases hx with
      | plain rest => exact .plain ((ih _).mpr ⟨u,rest,hy⟩)
      | own step rest => exact .own step ((ih _).mpr ⟨u,rest,hy⟩)
      | supplied step rest => exact .supplied step ((ih _).mpr ⟨u,rest,hy⟩)

-- spec: values.open.owned values.drop.fields-out values.drop.call
def emit (s : S) (xs : List (Site V)) : Except Unit (List (Site V) × S) :=
  (run c xs s).map (xs,·)

-- spec: values.open.owned values.drop.fields-out values.drop.call
theorem emitted (s : S) (xs : List (Site V)) (out : List (Site V) × S) :
    emit c s xs = .ok out ↔ xs = out.1 ∧ Run c xs s out.2 := by
  rw [← stepped]
  rcases out with ⟨ys,t⟩
  unfold emit
  cases run c xs s <;> simp [Except.map]

-- spec: values.open.owned values.drop.fields-out values.drop.call
def stage (s : S) : Stage (List (Site V)) (List (Site V) × S) Unit :=
  Stage.ofDecision (emit c s) (fun xs out => xs = out.1 ∧ Run c xs s out.2) (emitted c s)

-- spec: values.open.owned values.drop.fields-out values.drop.call
def pipeline (s : S) := (FieldCleanup.stage V).thenDo (stage c s)

-- spec: values.open.owned values.drop.fields-out values.drop.call
theorem elaborated (s : S) (t : Tree V) (out : List (Site V) × S) :
    (pipeline c s).check t = .ok out ↔ Plan t out.1 ∧ Run c out.1 s out.2 := by
  rw [(pipeline c s).accepts]
  change (∃ xs, Plan t xs ∧ xs = out.1 ∧ Run c xs s out.2) ↔ _
  exact ⟨by rintro ⟨_,p,rfl,h⟩; exact ⟨p,h⟩,fun ⟨p,h⟩ => ⟨_,p,rfl,h⟩⟩

-- spec: values.open.owned values.drop.fields-out values.drop.call
theorem missing_need (s : S) (xs ys : List (Site V)) (u : S)
    (prior : Run c xs s u) (bad : (c.written v).rejects u ()) :
    ¬ ∃ t, Run c (xs ++ .own v :: ys) s t := by
  rintro ⟨t,h⟩
  obtain ⟨w,hx,hy⟩ := (split_order c ..).mp h
  have same := Except.ok.inj (((stepped c ..).mpr hx).symm.trans ((stepped c ..).mpr prior))
  subst w
  cases hy with
  | own first => exact (c.written v).exclusive first bad

end Reference.Validity.CleanupRun
