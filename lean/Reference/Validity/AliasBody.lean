import Reference.Validity.AliasStep

/-! Parameter behavior over any finite prefix. Each instruction also carries the reservations of still younger bindings at that point. These can restrict access and can never delete a reservation of the enclosing call. -/
namespace Reference.Validity.AliasBody
open AliasStep AliasCell YieldBase SepPair

-- spec: values.alias values.alias.meaning core.check.hold
structure Line (V : Type) where
  younger : List Use
  event : Event V

-- spec: values.alias values.alias.meaning core.check.hold
structure Output (S V : Type) where
  state : S
  observations : List (Option V)

variable {S V : Type}

-- spec: values.alias values.alias.meaning core.check.hold
def prepend (o : Result S V) (r : Output S V) : Output S V :=
  ⟨r.state,o.observed :: r.observations⟩

variable (solver : SepHoles.Solver) (env : List Use) (key : Nat) (m : Loan)
  (layout : Layout S V)

-- spec: values.alias values.alias.meaning core.check.hold
inductive Runs : S → List (Line V) → Output S V → Prop where
  | done : Runs s [] ⟨s,[]⟩
  | next {l : Line V} : UseAt solver (l.younger ++ env) key m layout s l.event o →
      Runs o.state ls r → Runs s (l :: ls) (prepend o r)

-- spec: values.alias values.alias.meaning core.check.hold
def run (s : S) : List (Line V) → Except Unit (Output S V)
  | [] => .ok ⟨s,[]⟩
  | l :: ls => do
    let o ← step solver (l.younger ++ env) key m layout s l.event
    prepend o <$> run o.state ls

-- spec: values.alias values.alias.meaning core.check.hold
theorem computed (s : S) (ls : List (Line V)) (o : Output S V) :
    run solver env key m layout s ls = .ok o ↔ Runs solver env key m layout s ls o := by
  induction ls generalizing s o with
  | nil =>
    exact ⟨fun h => by cases h; exact .done,fun h => by cases h; rfl⟩
  | cons l ls ih =>
    rw [run,bind_ok]
    constructor
    · rintro ⟨_,h,r⟩
      obtain ⟨_,rest,rfl⟩ := (map_ok ..).mp r
      exact .next ((stepped ..).mp h) ((ih ..).mp rest)
    · intro h
      cases h with
      | next a b => exact ⟨_,(stepped ..).mpr a,(map_ok ..).mpr ⟨_,(ih ..).mpr b,rfl⟩⟩

-- spec: values.alias values.alias.meaning core.check.hold
def stage (s : S) := Stage.ofDecision (run solver env key m layout s)
  (Runs solver env key m layout s) (computed solver env key m layout s)

variable {solver env key m layout}

-- spec: values.alias values.alias.meaning core.check.hold
theorem count (h : Runs solver env key m layout s ls o) : o.observations.length = ls.length := by
  induction h <;> simp_all [prepend]

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem same (h : Runs solver env key .shared layout s ls o) : o.state = s := by
  induction h with
  | done => rfl
  | next a _ ih => exact ih.trans (unchanged a)

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem at_use (h : Runs solver env key m layout s ls o) (member : l ∈ ls) :
    ∃ before after, UseAt solver (l.younger ++ env) key m layout before l.event after := by
  induction h with
  | done => cases member
  | next a _ ih =>
    rcases List.mem_cons.mp member with rfl|b
    · exact ⟨_,_,a⟩
    · exact ih b

-- spec: values.alias values.alias.fixed values.alias.meaning
theorem fixed (h : Runs solver env key m layout s ls o) (p : SepPath.Path)
    (q : SepPath.Place) (other : List Use) :
    Line.mk other (.through p (.redirect q)) ∉ ls := by
  intro a
  obtain ⟨_,_,u⟩ := at_use h a
  cases u with
  | through _ r =>
    have ok := (performed ..).mpr r
    cases m <;> cases ok

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem blocked (h : Runs solver env key m layout s ls o)
    (k : SepProof.Kernel) (recheck : SepHoles.Rechecks solver k) (sound : SepProof.Correct k v)
    (member : Line.mk extras (.outside (.current phase x)) ∈ ls)
    (mem : y ∈ env) (meet : SepFootprint.Share v x.place y.place) : SepPair.Shared (x,y) := by
  obtain ⟨_,_,a⟩ := at_use h member
  cases a with
  | outside b =>
    cases b with
    | current p => exact AliasGuard.permits _ _ k recheck sound p _ (List.mem_append_right _ mem) meet

end Reference.Validity.AliasBody
