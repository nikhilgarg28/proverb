import Reference.Validity.PeriodSchedule

/-! Compare admissible schedules. All have exactly the same component actions, body permissions and period coverage. With zero or one period the entire plan is independent of both policy parameters. -/
namespace Reference.Validity.PeriodLaws
open AliasKeys PeriodSlots PeriodSchedule

-- spec: ops.using.period.one ops.using.order
theorem singleton (o : Order) (ps : List Nat) (h : ps.length ≤ 1) : o.arrange ps = ps := by
  have p := o.permutes ps
  match ps with
  | [] => exact List.Perm.eq_nil p
  | [x] => exact List.perm_singleton.mp p
  | _ :: _ :: _ => simp at h

-- spec: ops.using.period.one ops.using.order
theorem agreement (a b : Policy) (xs : List Component) (h : (periods xs).length ≤ 1) :
    (PeriodSchedule.stage a).check xs = (PeriodSchedule.stage b).check xs := by
  change Except.ok (plan a xs) = Except.ok (plan b xs)
  simp only [plan,singleton _ _ h]

-- spec: ops.using.period.one ops.using.order
theorem all_orders (a b : Policy) (xs : List Component) :
    (plan a xs).before.Perm (plan b xs).before ∧
    (plan a xs).permissions = (plan b xs).permissions ∧
    (plan a xs).after.Perm (plan b xs).after := by
  have between (p q : Order) : (p.arrange (periods xs)).Perm (q.arrange (periods xs)) :=
    (p.permutes _).trans (q.permutes _).symm
  exact ⟨(((between _ _).map Event.start).append_left _).append_right _,rfl,
    (((between _ _).map Event.stop).append_right _).append_right _⟩

-- spec: ops.using.period.one ops.using.order
theorem component (policy : Policy) (xs : List Component) (s : Slot) (mem : s ∈ slots 0 xs) :
    Event.hold s ∈ (plan policy xs).before ∧ enter s ∈ (plan policy xs).before ∧
    key s ∈ (plan policy xs).permissions ∧ leave s ∈ (plan policy xs).after ∧
    Event.release s ∈ (plan policy xs).after := by
  have mapped (f : Slot → Event) : f s ∈ (slots 0 xs).map f := List.mem_map_of_mem mem
  simp only [plan,List.mem_append,List.mem_reverse]
  exact ⟨.inl (.inl (mapped _)),.inr (mapped _),held mem,
    .inl (.inr (mapped _)),.inr (mapped _)⟩

-- spec: ops.using.period.one ops.using.order
theorem paired (policy : Policy) (xs : List Component) (p : Nat) :
    (Event.start p ∈ (plan policy xs).before ↔ Owner.period p ∈ (plan policy xs).permissions) ∧
    (Event.stop p ∈ (plan policy xs).after ↔ Owner.period p ∈ (plan policy xs).permissions) := by
  have a := (unique_periods policy xs policy.beginOrder).2 p
  have b := (unique_periods policy xs policy.endOrder).2 p
  simp [plan,enter,leave] at a b ⊢
  exact ⟨a,b⟩

-- spec: ops.using.period.one ops.using.order
theorem witness :
    (plan ⟨forward,forward⟩ [.during 1,.during 2,.during 1]).after ≠
      (plan ⟨forward,backward⟩ [.during 1,.during 2,.during 1]).after := by
  intro e
  have q := congrArg List.head? e
  change some (Event.stop 1) = some (Event.stop 2) at q
  cases q

end Reference.Validity.PeriodLaws
