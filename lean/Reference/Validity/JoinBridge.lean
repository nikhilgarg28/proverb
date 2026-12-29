import Reference.Validity.JoinSource

/-! Source checking, emission and admission of the resulting Core
join. The two errors are disjoint. The program includes the signature
and each ordered jump, not only the interface for the continuation. -/
namespace Reference.Validity.JoinBridge
open JoinOrigin JoinParameter JoinSignature JoinSend JoinArguments JoinRows

-- spec: elab.join
structure Block (S : Type) where
  header : JoinChecked.Decl
  edges : List (JoinState.Edge S)

-- spec: elab.join core.check.join
structure Output (S : Type) where
  program : Block S
  checked : JoinChecked.Output S

variable {S : Type} (d : Setup) (xs : List (Arm (Site S))) (check : Checker S)

-- spec: elab.join
def emit (p : Plan) : Block S := ⟨decl d p,jumps (fields p.columns) xs⟩

-- spec: elab.join core.check.join
def accept (o : JoinSource.Output) : Except Unit (Option (Output S)) :=
  match o.plan with
  | none => .ok none
  | some p => do
    let block := emit d xs p
    let out ← JoinChecked.run check .ordinary block.header block.edges
    return some ⟨block,out⟩

-- spec: elab.join core.check.join
def Valid (o : JoinSource.Output) : Option (Output S) → Prop
  | none => o.plan = none
  | some r => ∃ p, o.plan = some p ∧ r.program = emit d xs p ∧
      JoinChecked.Valid check .ordinary r.program.header r.program.edges r.checked

-- spec: elab.join core.check.join
theorem accepted (o : JoinSource.Output) (r : Option (Output S)) :
    accept d xs check o = .ok r ↔ Valid d xs check o r := by
  cases h : o.plan with
  | none => cases r <;> simp [Valid,accept,h]
  | some p =>
    simp only [accept,h,bind_ok,JoinChecked.checked,pure,Except.pure,Except.ok.injEq]
    cases r with
    | none => simp [Valid,h]
    | some r =>
      simp only [Valid,h,Option.some.injEq]
      constructor
      · rintro ⟨_,g,rfl⟩; exact ⟨_,rfl,rfl,g⟩
      · rcases r with ⟨b,out⟩
        rintro ⟨_,rfl,eq,g⟩
        change b = _ at eq; subst b
        exact ⟨_,g,rfl⟩

-- spec: elab.join core.check.join
def stage : Stage JoinSource.Output (Option (Output S)) Unit :=
  Stage.ofDecision (accept d xs check) (Valid d xs check) (accepted d xs check)

variable (uses : JoinSource.Uses)

-- spec: elab.join core.check.join
def pipeline : Stage (List (Arm (Site S))) (Option (Output S)) (Sum Unit Unit) where
  check as := ((JoinSource.stage d uses).thenDo (stage d as check)).check as
  valid as := ((JoinSource.stage d uses).thenDo (stage d as check)).valid as
  rejects as := ((JoinSource.stage d uses).thenDo (stage d as check)).rejects as
  accepts as := ((JoinSource.stage d uses).thenDo (stage d as check)).accepts as
  errors as := ((JoinSource.stage d uses).thenDo (stage d as check)).errors as

-- spec: elab.join core.check.join
theorem built (r : Option (Output S)) :
    (pipeline d check uses).check xs = .ok r ↔
      ∃ o, JoinSource.Valid d uses xs o ∧ Valid d xs check o r :=
  (pipeline d check uses).accepts xs r

-- spec: elab.join values.open.join
theorem source_error :
    (pipeline d check uses).check xs = .error (.inl ()) ↔
      JoinSource.prepare d uses xs = .error () := by
  rw [(pipeline d check uses).errors]
  change (¬∃ o, JoinSource.Valid d uses xs o) ↔ _
  simp only [← JoinSource.prepared]
  cases JoinSource.prepare d uses xs with
  | error u => cases u; simp
  | ok => simp

-- spec: elab.join core.check.join
theorem same_rows (prep : JoinSource.Valid d uses xs o) (ok : Valid d xs check o (some r)) :
    r.checked.rows = o.rows := by
  obtain ⟨p,_,prog,c⟩ := ok
  rw [prog] at c
  have rows := (JoinSend.rows d xs (fields p.columns) _).mp c.1.1
  have unique (rs : List Row) (good : Each (Class .ordinary (jumps [] xs)) d.locals rs) :
      infer .ordinary d.locals ⟨[],[]⟩ (jumps [] xs) = .ok rs :=
    (inferred ..).mpr ⟨good,by simp⟩
  exact Except.ok.inj ((unique _ rows).symm.trans (unique _ prep.1))

-- spec: elab.join core.check.join
theorem confirmed (ok : (pipeline d check uses).check xs = .ok (some r)) :
    ∃ p, JoinSignature.Valid d.source r.checked.rows xs (some p) ∧
      r.program = emit d xs p ∧
      JoinChecked.Valid check .ordinary (decl d p) (jumps (fields p.columns) xs) r.checked := by
  obtain ⟨o,source,core⟩ := (built ..).mp ok
  rw [same_rows d xs check uses source core]
  obtain ⟨p,eq,prog,valid⟩ := core
  rw [prog] at valid
  exact ⟨p,eq ▸ source.2.2,prog,valid⟩

-- spec: elab.join core.check.join logic.facts.exits
theorem delivered (ok : (pipeline d check uses).check xs = .ok (some r))
    (q : JoinFactFresh.Fact)
    (common : JoinFactMerge.Common d.source.before
      (JoinSignature.visible d.source r.checked.rows) (xs.map path) q) :
    ∃ i : Nat, ∀ a ∈ xs, JoinFactMerge.Arrives a.exit →
      ∃ e ∈ r.program.edges, e.jump.now = a.site.store ∧ e.jump.args[i]? = some (a.site.values.fact q) ∧
        ∃ ty l u, (check ty (a.site.values.fact q)).valid l u := by
  obtain ⟨p,h,prog,valid⟩ := confirmed d xs check uses ok
  have mem := (fact p.columns q).mpr ((JoinCandidates.exactly _ _ h.2.2.2 q).mpr common)
  obtain ⟨i,m⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i,?_⟩
  intro a g live
  rw [prog]
  obtain ⟨_,ty,l,u,_,_,v⟩ := witness d p xs check valid a g live m
  exact ⟨edge (fields p.columns) a.site,(from_arm ..).mpr ⟨a,g,live,rfl⟩,rfl,
    (at_slot d p a.site m).2,ty,l,u,v⟩

end Reference.Validity.JoinBridge
