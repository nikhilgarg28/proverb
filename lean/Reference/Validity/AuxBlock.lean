import Reference.Validity.AuxPins

/-! One resolution before any path. A path cannot choose new loans or different component identities. Unfinished paths retain their pins. Every completed path must agree with the generated calls and have all the required arguments available. -/
namespace Reference.Validity.AuxBlock
open AuxLookup AuxFlow AuxPins PeriodSchedule

-- spec: ops.using.needs elab.hold
structure Block where
  head : List Input
  paths : List Path

-- spec: ops.using.needs elab.hold
structure Output where
  chosen : List Selection
  code : Code × Code
  paths : List Result

variable (e : AuxSignature.Env) (policy : Policy)

-- spec: ops.using.needs elab.hold
def elaborate (b : Block) : Except Unit Output := do
  let os ← AuxHead.resolve e b.head
  let ps ← b.paths.mapM (run policy os)
  return ⟨os,build policy os,ps⟩

-- spec: ops.using.needs elab.hold
def Valid (b : Block) (o : Output) :=
  AuxHead.Valid e b.head o.chosen ∧ Program policy o.chosen o.code ∧
  Each (AuxFlow.Valid policy o.chosen) b.paths o.paths

-- spec: ops.using.needs elab.hold
theorem elaborated (b : Block) (o : Output) : elaborate e policy b = .ok o ↔ Valid e policy b o := by
  have visit (os : List Selection) (ps : List Result) :
      b.paths.mapM (run policy os) = .ok ps ↔ Each (AuxFlow.Valid policy os) b.paths ps :=
    traverse _ _ _ (fun p _ => executed policy os p) _
  simp only [elaborate,bind_ok,AuxHead.resolved,visit,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨os,h,ps,ok,rfl⟩
    exact ⟨h,(built ..).mp rfl,ok⟩
  · rintro ⟨h,p,ok⟩
    exact ⟨_,h,_,ok,by rw [(built ..).mpr p]⟩

-- spec: ops.using.needs elab.hold
def stage := Stage.ofDecision (elaborate e policy) (Valid e policy) (elaborated e policy)

variable {e policy}

-- spec: ops.using.needs elab.hold
theorem path (h : Valid e policy b o) (m : p ∈ b.paths) :
    ∃ r ∈ o.paths, AuxFlow.Valid policy o.chosen p r := by
  have each := h.2.2
  generalize b.paths = ps at each m
  generalize o.paths = rs at each ⊢
  induction each with
  | nil => cases m
  | cons first _ ih =>
    rcases List.mem_cons.mp m with rfl|next
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨_,mem,valid⟩ := ih next
      exact ⟨_,List.mem_cons_of_mem _ mem,valid⟩

-- spec: ops.using.needs elab.hold
theorem rejects {b : Block} (head : AuxHead.Valid e b.head os) (m : p ∈ b.paths)
    (bad : (AuxFlow.stage policy os).check p = .error ()) :
    (stage e policy).check b = .error () := by
  rw [Stage.errors]
  rintro ⟨o,h⟩
  change Valid e policy b o at h
  obtain ⟨_,_,ok⟩ := path h m
  have eq := (AuxHead.stage e).unique head h.1
  exact (AuxFlow.stage policy os).exclusive (eq.symm ▸ ok) ((Stage.errors ..).mp bad)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem consistent (h : Valid e policy b o) :
    (core policy o.chosen).check o.code = .ok () ∧
    (∀ os, AuxHead.Valid e b.head os → os = o.chosen) ∧
    (∀ candidate, (core policy o.chosen).check candidate = .ok () → candidate = o.code) := by
  refine ⟨(Stage.accepts ..).mpr h.2.1,fun _ ok => (AuxHead.stage e).unique ok h.1,?_⟩
  intro candidate ok
  exact (AuxPins.stage policy).unique ((Stage.accepts ..).mp ((roundtrip ..).mp ok)) h.2.1

-- spec: ops.using.needs elab.hold
theorem all_exits (h : Valid e policy b o) (m : p ∈ b.paths)
    (leaves : (BundleExtent.splitAt (.block p.control.block) p.control.events).boundary = some ev) :
    ∃ r ∈ o.paths, r.exits = o.chosen.reverse ∧
      ∀ a ∈ AuxRights.loans o.chosen, AuxExit.Ready p.after a ∧ a ∈ AuxRights.loans r.exits := by
  obtain ⟨r,mem,ok⟩ := path h m
  have eq := (BundleExtent.located ..).mpr ok.2.1.1
  rw [eq] at leaves
  exact ⟨r,mem,replay ok leaves⟩

end Reference.Validity.AuxBlock
