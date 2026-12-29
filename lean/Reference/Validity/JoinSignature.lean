import Reference.Validity.JoinParameter

/-! A source merge produces a prefix-free list of content parameters
plus a list of logical parameters. A moved or opened local has no
whole content. Treat a retained proof about old values separately
from an unnamed proposition about current contents. -/
namespace Reference.Validity.JoinSignature
open JoinOrigin JoinParameter JoinFactFresh JoinFactMerge JoinRows VersionPath

-- spec: elab.join
structure Context where
  places : List Place
  bindings : JoinSaved.Bindings
  before : Top
  visible : Scope

-- spec: elab.join
structure Plan where
  places : List Place
  columns : Columns
  deriving DecidableEq

variable {A : Type} (c : Context) (rs : List Row) (xs : List (Arm A))

-- spec: elab.join
def targets :=
  (JoinReach.places c.places .merge (xs.map trace)).filter (present rs)

-- spec: elab.join
def visible (k : Nat) :=
  c.visible k && present rs ⟨k,[]⟩

-- spec: elab.join
def signature : Option Plan :=
  (JoinCandidates.issue c.before (visible c rs) (xs.map path)).map fun facts =>
    ⟨targets c rs xs,⟨JoinSaved.snapshots c.bindings xs,JoinSaved.keys c.bindings xs,facts⟩⟩

-- spec: elab.join
def Valid : Option Plan → Prop
  | none => ¬ Live (xs.map path)
  | some p =>
    p.places = targets c rs xs ∧
    p.columns.old = JoinSaved.snapshots c.bindings xs ∧
    p.columns.kept = JoinSaved.keys c.bindings xs ∧
    JoinCandidates.Valid c.before (visible c rs) (xs.map path) (some p.columns.facts)

-- spec: elab.join
theorem decided (p : Option Plan) : signature c rs xs = p ↔ Valid c rs xs p := by
  cases p with
  | none =>
    rw [signature,Option.map_eq_none_iff,JoinCandidates.issued]
    rfl
  | some p =>
    rcases p with ⟨ps,old,kept,facts⟩
    simp only [signature,Option.map_eq_some_iff,JoinCandidates.issued,Plan.mk.injEq,
      Columns.mk.injEq,Valid]
    constructor
    · rintro ⟨_,h,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,rfl,h⟩; exact ⟨_,h,rfl,rfl,rfl,rfl⟩

-- spec: elab.join
def stage : Stage (List (Arm A)) (Option Plan) Unit :=
  Stage.ofDecision (fun paths => Except.ok (ε := Unit) (signature c rs paths))
    (Valid c rs) (by intro _ _; rw [Except.ok.injEq,decided])

-- spec: elab.join logic.facts.exits
theorem none_left :
    signature c rs xs = none ↔ ¬∃ a ∈ xs, Arrives a.exit := by
  simp only [decided,Valid,live,arrival]

variable {c rs xs} {p : Plan}

-- spec: elab.join
theorem target (ok : Valid c rs xs (some p)) (r : Place) :
    r ∈ p.places ↔ (r ∈ c.places ∧ Wrote xs r ∧
      ∀ q, Wrote xs q → JoinRegion.Covers q r → q = r) ∧ Present rs r := by
  simp only [ok.1,targets,List.mem_filter,whole,JoinReach.listed,reached]

-- spec: elab.join core.check.join
theorem unambiguous (ok : Valid c rs xs (some p)) (h : c.places.Nodup) :
    JoinSeparation.Free p.places := by
  rw [ok.1,targets]
  exact List.Pairwise.filter _ ((JoinSeparation.separate _).mp
    (JoinSeparation.from_source _ h _))

-- spec: elab.join logic.kept
theorem named (ok : Valid c rs xs (some p)) (k : Nat) :
    Slot.keep k ∈ fields p.columns ↔ k ∈ c.bindings.order ∧
      ∃ a ∈ xs, Event.assign k ∈ a.events := by
  rw [keeps,ok.2.2.1,JoinSaved.key]

-- spec: elab.join logic.kept
theorem historic (ok : Valid c rs xs (some p)) (k : Nat) (r : Place) :
    Slot.old k r ∈ fields p.columns ↔ Slot.keep k ∈ fields p.columns ∧
      r ∈ VersionRead.refs (c.bindings.type k) ∧ JoinSaved.Historical c.bindings xs k r := by
  rw [old,keeps,ok.2.1,ok.2.2.1,JoinSaved.saved]

-- spec: elab.join logic.facts.exits
theorem unnamed (ok : Valid c rs xs (some p)) (q : Fact) :
    Slot.fact q ∈ fields p.columns ↔ Visible (visible c rs) q ∧
      ∀ a ∈ xs, Arrives a.exit → JoinFactPath.Has c.before (path a).events q := by
  rw [fact,JoinCandidates.exactly _ _ ok.2.2.2,Common,List.forall_mem_map]
  rfl

-- spec: elab.join values.open.join core.check.join
theorem unavailable (ok : Valid c rs xs (some p)) {k : Nat}
    (gone : (k,some ArrivalShape.Shape.moved) ∈ rs) :
    (∀ r ∈ p.places, r.home ≠ k) ∧
      ∀ q, Slot.fact q ∈ fields p.columns → ∀ r ∈ VersionRead.refs q, r.home ≠ k := by
  constructor
  · intro r m eq
    cases ((target ok r).mp m).2 _ gone eq.symm
  · intro q m r ref eq
    have v := ((unnamed ok q).mp m).1 r ref
    rw [visible,Bool.and_eq_true,whole] at v
    cases v.2 _ gone eq.symm

end Reference.Validity.JoinSignature
