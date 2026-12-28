import Reference.Validity.AliasStore

/-! Access through the name has a fresh comparison root. Earlier holds cannot prohibit that route once the binding has been accepted. New holds derived from the name can. The old name continues to reserve the original path. -/
namespace Reference.Validity.AliasReach
open AliasBind AliasStep AliasCell AliasGuard YieldBase SepPair SepPath

variable (solver : SepHoles.Solver)

-- spec: values.alias.exclusive core.check.hold
theorem no_proofs (env : List Use) (x : Use)
    (free : ∀ y ∈ env, Requires (x,y) none) : Clear solver env x := by
  refine ⟨[],[],?_,.nil⟩
  induction env with
  | nil => exact .nil
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp free
    exact SepPlan.Demands.cons a (ih b)

-- spec: values.alias.exclusive core.check.hold
theorem readers (env : List Use) (free : ∀ y ∈ env, y.mode = .read)
    (p : Place) (phase : Time) :
    (AliasGuard.stage solver env).check (.current phase ⟨p,.read⟩) = .ok () := by
  rw [Stage.accepts]
  exact Available.current (no_proofs solver _ _ fun y mem => .shared ⟨rfl,free y mem⟩)

variable {solver} {T : Type} {arg : Arg T} {start : Start T}

-- spec: values.alias core.check.hold values.alias.meaning values.alias.exclusive
theorem through (opened : Opens solver prior env key block m arg start)
    (p : Path) (a : Act V) :
    Clear solver (active start.name prior) (request start.name.key p a) :=
  no_proofs _ _ _ fun _ mem => .separate (.inl ⟨(records opened).2 _ mem,rfl⟩)

-- spec: values.alias core.check.hold values.alias.meaning values.alias.exclusive
theorem permitted (opened : Opens solver prior env key block m arg start)
    (p : Path) (a : Act V) (layout : Layout S V) (s : S) (o : Result S V) :
    (AliasStep.stage solver (active start.name prior) start.name.key m layout s).check
      (.through p a) = .ok o ↔
      ∃ u, Effect m ((layout p).get s) a u ∧ record (layout p) s u = o := by
  rw [Stage.accepts]
  constructor
  · intro h
    change UseAt _ _ _ _ _ _ _ _ at h
    cases h with
    | through _ a => exact ⟨_,a,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact UseAt.through (through opened p a) h

-- spec: values.alias.exclusive core.check.hold
theorem older (opened : Opens solver prior env key block m arg start)
    (younger : List Use) :
    ⟨arg.actual,mode m⟩ ∈ younger ++ active start.name prior := by
  rw [(records opened).1]
  exact List.mem_append_right _ List.mem_cons_self

-- spec: values.alias.exclusive core.check.hold
theorem denied (opened : Opens solver prior env key block m arg start)
    (k : SepProof.Kernel) (recheck : SepHoles.Rechecks solver k)
    (sound : SepProof.Correct k v) (younger : List Use) (phase : Time)
    (x : Use) (meet : SepFootprint.Share v x.place arg.actual)
    (bad : m = .exclusive ∨ x.mode ≠ .read) :
    (AliasGuard.stage solver (younger ++ active start.name prior)).check (.current phase x) =
      .error () := by
  refine AliasGuard.blocked _ _ k recheck sound phase (older opened _) meet ?_
  rcases bad with rfl|d
  · exact .inl rfl
  · exact .inr d

end Reference.Validity.AliasReach
