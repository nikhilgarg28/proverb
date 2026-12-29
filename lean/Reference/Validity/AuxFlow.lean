import Reference.Validity.AuxExit

/-! Each access event on a resolved path indexes the ambient or Body place it uses. The path also supplies the effects of local drops and the permission store they leave at exit. Check the exact live prefix. A path that has not left the block owes no exit yet. -/
namespace Reference.Validity.AuxFlow
open AuxLookup AuxRights PeriodSchedule

-- spec: ops.using.needs elab.hold
structure Path where
  control : PeriodFlow.Path
  useAt : Nat → Use
  dropUses : List Use
  after : AuxExit.Store

-- spec: ops.using.needs elab.hold
structure Result where
  flow : PeriodFlow.Output
  uses : List Use
  exits : List Selection

-- spec: ops.using.needs elab.hold
def actions (p : Path) (span : BundleExtent.Span) :=
  span.live.filterMap (fun ev => match ev with
    | .usePart n => some (p.useAt n)
    | _ => none) ++ if span.boundary.isSome then p.dropUses else []

-- spec: ops.using.needs elab.hold
def finish (s : AuxExit.Store) (os : List Selection) : Option BundleExtent.Event → Except Unit (List Selection)
  | some _ => AuxExit.pay s os
  | none => .ok []

-- spec: ops.using.needs elab.hold
def Ends (s : AuxExit.Store) (os : List Selection) (event : Option BundleExtent.Event)
    (xs : List Selection) :=
  match event with
  | some _ => AuxExit.Valid s os xs
  | none => xs = []

-- spec: ops.using.needs elab.hold
theorem finished (s : AuxExit.Store) (os : List Selection) (ev : Option BundleExtent.Event)
    (xs : List Selection) : finish s os ev = .ok xs ↔ Ends s os ev xs := by
  cases ev
  · simp only [finish,Ends,Except.ok.injEq]; exact eq_comm
  · exact AuxExit.paid ..

variable (policy : Policy) (os : List Selection)

-- spec: ops.using.needs elab.hold
def run (p : Path) : Except Unit Result :=
  if p.control.frame.head = os.map Selection.kind then do
    let f ← PeriodFlow.walk policy p.control
    let us ← AuxRights.check os (actions p f.span)
    let xs ← finish p.after os f.span.boundary
    return ⟨f,us,xs⟩
  else .error ()

-- spec: ops.using.needs elab.hold
def Valid (p : Path) (r : Result) :=
  p.control.frame.head = os.map Selection.kind ∧
  PeriodFlow.PathValid policy p.control r.flow ∧
  AuxRights.Valid os (actions p r.flow.span) r.uses ∧
  Ends p.after os r.flow.span.boundary r.exits

-- spec: ops.using.needs elab.hold
theorem executed (p : Path) (r : Result) : run policy os p = .ok r ↔ Valid policy os p r := by
  simp only [run,guard_success,bind_ok,PeriodFlow.walked,AuxRights.checked,finished,
    pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨eq,_,f,_,ok,_,ex,rfl⟩; exact ⟨eq,f,ok,ex⟩
  · rintro ⟨eq,f,ok,ex⟩; exact ⟨eq,_,f,_,ok,_,ex,rfl⟩

-- spec: ops.using.needs elab.hold
def stage := Stage.ofDecision (run policy os) (Valid policy os) (executed policy os)

variable {policy os}

-- spec: ops.using.needs elab.hold
theorem replay (h : Valid policy os p r) (leaves : r.flow.span.boundary = some ev) :
    r.exits = os.reverse ∧ ∀ b ∈ loans os, AuxExit.Ready p.after b ∧ b ∈ loans r.exits := by
  have exit := h.2.2.2
  rw [leaves] at exit
  change AuxExit.Valid _ _ _ at exit
  exact ⟨exit.2,fun _ m => AuxExit.same exit m⟩

-- spec: ops.using.needs elab.hold
theorem pinned (h : Valid policy os p r) (m : b ∈ loans os) (held : b.need.entry = 2)
    (act : Use.place b.place a ∈ r.uses) : False := by
  have ok := h.2.2.1
  rw [← ok.2] at act
  exact (ok.1 _ act b m rfl).1 held

-- spec: ops.using.needs elab.hold
theorem no_return (h : Valid policy os p r) (cont : r.flow.span.boundary = none) :
    r.exits = [] := by
  have endOk := h.2.2.2
  rw [cont] at endOk
  exact endOk

-- spec: ops.using.needs elab.hold
theorem prefix_only (p : Path) (tail : List BundleExtent.Event) :
    actions p ⟨[.other,.usePart i],none,tail⟩ = [p.useAt i] := rfl

-- spec: ops.using.needs elab.hold
theorem cleanup_uses (p : Path) (ev : BundleExtent.Event) (tail : List BundleExtent.Event) :
    actions p ⟨[.other,.usePart i],some ev,tail⟩ = p.useAt i :: p.dropUses := rfl

end Reference.Validity.AuxFlow
