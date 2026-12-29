import Reference.Validity.PeriodCleanup
import Reference.Validity.BundleExtent

/-! A path starts just after entry. Cleanup occurs immediately before the first control event that leaves this block. An unfinished prefix carries no exit. Drop contexts are path-specific because permissions can move through the body. -/
namespace Reference.Validity.PeriodFlow
open PeriodCleanup PeriodSchedule BundleExtent

-- spec: ops.using.order ops.using.period.one elab.hold
structure Path where
  block : Nat
  frame : Block
  events : List BundleExtent.Event

-- spec: ops.using.order ops.using.period.one elab.hold
structure Output where
  span : Span
  cleanup : Option Exit

variable (policy : Policy)

-- spec: ops.using.order ops.using.period.one elab.hold
def walk (p : Path) : Except Unit Output :=
  let cut := BundleExtent.splitAt (.block p.block) p.events
  match cut.boundary with
  | none => .ok ⟨cut,none⟩
  | some _ => (fun x => ⟨cut,some x⟩) <$> close policy p.frame

-- spec: ops.using.order ops.using.period.one elab.hold
def PathValid (p : Path) (o : Output) :=
  BundleExtent.Valid (.block p.block) p.events o.span ∧
    match o.span.boundary,o.cleanup with
    | none,none => True
    | some _,some r => PeriodCleanup.Valid policy p.frame r
    | _,_ => False

-- spec: ops.using.order ops.using.period.one elab.hold
theorem walked (p : Path) (o : Output) : walk policy p = .ok o ↔ PathValid policy p o := by
  rcases o with ⟨span,x⟩
  simp only [walk,PathValid,← BundleExtent.located]
  cases eq : (BundleExtent.splitAt (.block p.block) p.events).boundary with
  | none =>
    constructor
    · rintro ⟨⟩; exact ⟨rfl,by rw [eq]; trivial⟩
    · rintro ⟨rfl,h⟩
      rw [eq] at h
      cases x <;> first | rfl | cases h
  | some e =>
    rw [map_ok]
    constructor
    · rintro ⟨_,ok,eq'⟩
      cases eq'
      exact ⟨rfl,by rw [eq]; exact (closed ..).mp ok⟩
    · rintro ⟨rfl,h⟩
      rw [eq] at h
      cases x with
      | none => cases h
      | some r => exact ⟨_,(closed ..).mpr h,rfl⟩

-- spec: ops.using.order ops.using.period.one elab.hold
def stage := Stage.ofDecision (walk policy) (PathValid policy) (walked policy)

-- spec: ops.using.order ops.using.period.one elab.hold
theorem crossing (pre post : List BundleExtent.Event) (b : Nat) (frame : Block)
    (inside : Stays (.block b) pre) (boundary : Crosses (.block b) e)
    (result : PeriodCleanup.Valid policy frame r) :
    (stage policy).check ⟨b,frame,pre ++ e :: post⟩ =
      .ok ⟨⟨pre,some e,post⟩,some r⟩ := by
  rw [Stage.accepts]
  exact ⟨⟨inside,boundary,rfl⟩,result⟩

-- spec: ops.using.order ops.using.period.one elab.hold
theorem missing (pre post : List BundleExtent.Event) (b : Nat) (frame : Block)
    (inside : Stays (.block b) pre) (boundary : Crosses (.block b) e)
    (fail : (PeriodCleanup.stage policy).check frame = .error ()) :
    (stage policy).check ⟨b,frame,pre ++ e :: post⟩ = .error () := by
  have cut : BundleExtent.splitAt (.block b) (pre ++ e :: post) =
      ⟨pre,some e,post⟩ := (located ..).mpr ⟨inside,boundary,rfl⟩
  rw [Stage.errors]
  rintro ⟨o,h,ok⟩
  rw [← cut.symm.trans ((located ..).mpr h)] at ok
  cases hx : o.cleanup <;> simp only [hx] at ok
  exact (PeriodCleanup.stage policy).exclusive ok ((Stage.errors ..).mp fail)

-- spec: ops.using.order ops.using.period.one elab.hold
def paths (ps : List Path) := ps.mapM (walk policy)

-- spec: ops.using.order ops.using.period.one elab.hold
theorem all (ps : List Path) (os : List Output) :
    paths policy ps = .ok os ↔ Each (PathValid policy) ps os :=
  traverse _ _ _ (fun p _ => walked policy p) os

-- spec: ops.using.order ops.using.period.one elab.hold
def every := Stage.ofDecision (paths policy) (Each (PathValid policy)) (all policy)

-- spec: ops.using.order ops.using.period.one elab.hold
theorem one_bad (h : p ∈ ps) (bad : (stage policy).check p = .error ()) :
    (every policy).check ps = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  change Each (PathValid policy) _ _ at ok
  induction ok with
  | nil => cases h
  | cons a _ ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact (stage policy).exclusive a ((Stage.errors ..).mp bad)
    · exact ih m

end Reference.Validity.PeriodFlow
