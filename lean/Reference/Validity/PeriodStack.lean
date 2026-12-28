import Reference.Validity.PeriodCleanup

/-! The input is the lexical suffix being left, in declaration order. A scope frame carries the drops still in its direct body at this boundary. Other local or alias frames can occur between nested scopes. The drop services already account for changing availability at each boundary. -/
namespace Reference.Validity.PeriodStack
open PeriodCleanup PeriodSchedule

-- spec: ops.using.order elab.hold
inductive Frame where
  | localVar (index : Nat)
  | alias (name : Nat)
  | scope (entry : Nat) (block : Block)

-- spec: ops.using.order elab.hold
inductive Finish where
  | drop (index : Nat)
  | release (name : Nat)
  | endScope (entry : Nat) (x : Exit)

variable (order : Policy)

-- spec: ops.using.order elab.hold
inductive Ends : Frame → Finish → Prop where
  | localVar : Ends (.localVar n) (.drop n)
  | alias : Ends (.alias n) (.release n)
  | scope : PeriodCleanup.Valid order b x → Ends (.scope n b) (.endScope n x)

-- spec: ops.using.order elab.hold
def finish : Frame → Except Unit Finish
  | .localVar i => .ok (.drop i)
  | .alias n => .ok (.release n)
  | .scope n b => Finish.endScope n <$> close order b

-- spec: ops.using.order elab.hold
theorem finished (f : Frame) (y : Finish) : finish order f = .ok y ↔ Ends order f y := by
  constructor
  · cases f with
    | localVar | alias => rintro ⟨⟩; constructor
    | scope =>
      rw [finish,map_ok]
      rintro ⟨_,h,rfl⟩
      exact .scope ((closed ..).mp h)
  · intro h
    cases h with
    | localVar | alias => rfl
    | scope a => rw [finish,map_ok]; exact ⟨_,(closed ..).mpr a,rfl⟩

-- spec: ops.using.order elab.hold
def unwind (xs : List Frame) := xs.reverse.mapM (finish order)

-- spec: ops.using.order elab.hold
theorem unwound (xs : List Frame) (ys : List Finish) :
    unwind order xs = .ok ys ↔ Each (Ends order) xs.reverse ys :=
  traverse _ _ _ (fun f _ => finished order f) ys

-- spec: ops.using.order elab.hold
def stage := Stage.ofDecision (unwind order) (fun xs => Each (Ends order) xs.reverse)
  (unwound order)

-- spec: ops.using.order elab.hold
theorem latest (xs : List Frame) (f : Frame) (y : Finish) (ys : List Finish) :
    (stage order).check (xs ++ [f]) = .ok (y :: ys) ↔
      Ends order f y ∧ (stage order).check xs = .ok ys := by
  rw [Stage.accepts,Stage.accepts]
  change Each (Ends order) (xs ++ [f]).reverse _ ↔ _ ∧ Each (Ends order) xs.reverse _
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact ⟨fun h => by cases h; exact ⟨by assumption,by assumption⟩,fun h => .cons h.1 h.2⟩

-- spec: ops.using.order elab.hold
theorem failure (xs : List Frame) (f : Frame) (bad : ¬ ∃ y, Ends order f y) (h : f ∈ xs) :
    (stage order).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,p⟩
  change Each (Ends order) xs.reverse _ at p
  have mem := List.mem_reverse.mpr h
  generalize xs.reverse = rs at p mem
  induction p with
  | nil => cases mem
  | cons endAt _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact bad ⟨_,endAt⟩
    · exact ih m

end Reference.Validity.PeriodStack
