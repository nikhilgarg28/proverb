import Reference.Validity.AuxFlow

/-! Attach the selected places to the scheduled Core calls. Reservation and release carry just the Holds positions. Calls carry all three sets of arguments with their exact paths and modes. A second search at exit would allow a shadowing permission to change the result. -/
namespace Reference.Validity.AuxPins
open AuxLookup BorrowSearch PeriodSchedule PeriodSlots

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
abbrev Operand := BorrowParts.Need × Nat
-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
abbrev Code := List (Event × List Operand)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def args (o : Selection) : List Operand := o.loans.map fun b => (b.need,b.place)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def pins (o : Selection) : List Operand := (args o).filter fun x => decide (x.1.entry = 2)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def atIndex (os : List Selection) (f : Selection → List Operand) (s : Slot) :=
  ((os[s.index]?).map f).getD []

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def attach (os : List Selection) (ev : Event) : Event × List Operand :=
  (ev, match ev with
  | .enter s _ | .leave s _ => atIndex os args s
  | .hold s | .release s => atIndex os pins s
  | _ => [])

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def emit (os : List Selection) (p : Plan) : Code × Code :=
  (p.before.map (attach os),p.after.map (attach os))

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def Program (policy : Policy) (os : List Selection) (out : Code × Code) :=
  ∃ p, PeriodSchedule.Valid policy (os.map Selection.kind) p ∧
    out.1 = p.before.map (attach os) ∧ out.2 = p.after.map (attach os)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def build (policy : Policy) (os : List Selection) := emit os (plan policy (os.map Selection.kind))

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem built (policy : Policy) (os : List Selection) (out : Code × Code) :
    build policy os = out ↔ Program policy os out := by
  constructor
  · rintro rfl; exact ⟨_,(planned ..).mp rfl,rfl,rfl⟩
  · rintro ⟨p,h,x,y⟩
    rw [build,(planned ..).mpr h]
    exact Prod.ext x.symm y.symm

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def stage (policy : Policy) : Stage (List Selection) (Code × Code) Unit where
  check os := .ok (build policy os)
  valid := Program policy
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,built]
  errors _ _ := by simp

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def verify (policy : Policy) (os : List Selection) (out : Code × Code) : Except Unit Unit :=
  if build policy os = out then .ok () else .error ()

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem verified (policy : Policy) (os : List Selection) (out : Code × Code) (u : Unit) :
    verify policy os out = .ok u ↔ Program policy os out := by
  cases u
  simp only [verify,guard_success,built,and_true]

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
def core (policy : Policy) (os : List Selection) :=
  Stage.ofDecision (verify policy os) (fun p _ => Program policy os p) (verified policy os)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem roundtrip (policy : Policy) (os : List Selection) (out : Code × Code) :
    (core policy os).check out = .ok () ↔ (stage policy).check os = .ok out := by
  rw [Stage.accepts,Stage.accepts]; rfl

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem index {os : List Selection} (m : os[i]? = some o) (j : Nat) :
    Slot.mk (j+i) o.kind ∈ slots j (os.map Selection.kind) := by
  induction os generalizing j i with
  | nil => simp at m
  | cons x xs ih =>
    cases i with
    | zero => simp at m; subst x; exact List.mem_cons_self
    | succ i =>
      rw [List.getElem?_cons_succ] at m
      rw [List.map_cons,slots,show j + i.succ = j+1+i by omega]
      exact List.mem_cons_of_mem _ (ih m _)

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem attached {os : List Selection} (h : Program policy os out) (m : os[i]? = some o) :
    let s := Slot.mk i o.kind
    (.hold s,pins o) ∈ out.1 ∧ (enter s,args o) ∈ out.1 ∧
    (leave s,args o) ∈ out.2 ∧ (.release s,pins o) ∈ out.2 := by
  let s := Slot.mk i o.kind
  rw [← (built ..).mpr h]
  have mem : s ∈ slots 0 (os.map Selection.kind) := by simpa [s] using index m 0
  obtain ⟨a,b,_,c,d⟩ := PeriodLaws.component policy _ _ mem
  have before (ev : Event) (h : ev ∈ (plan policy (os.map Selection.kind)).before) :
      attach os ev ∈ (build policy os).1 := List.mem_map_of_mem h
  have after (ev : Event) (h : ev ∈ (plan policy (os.map Selection.kind)).after) :
      attach os ev ∈ (build policy os).2 := List.mem_map_of_mem h
  simpa [s,attach,atIndex,m,enter,leave] using
    And.intro (before _ a) (And.intro (before _ b) (And.intro (after _ c) (after _ d)))

-- spec: ops.using.needs elab.hold core.check.enter core.check.enter.key core.check.enter.pinned
theorem exact_pins {os : List Selection} (m : os[i]? = some o) (operand : Operand) :
    let s : Slot := ⟨i,o.kind⟩
    (operand ∈ (attach os (.hold s)).2 ↔ operand ∈ args o ∧ operand.1.entry = 2) ∧
    (attach os (.release s)).2 = (attach os (.hold s)).2 := by
  simp [attach,atIndex,m,pins]

end Reference.Validity.AuxPins
