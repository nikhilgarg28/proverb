import Reference.Validity.EntryPair
import Reference.Validity.EntryReturn

/-! Check every hold acquired on a branch before attempting a return. Projection preserves each parent identity and its frozen backing. Release removes the record, while exit leaves the function and key recorded. The input order is youngest first, including the parents of transferred aliases. -/
namespace Reference.Validity.EntryPaths
open EntryMethod EntryMerge EntryStep YieldColumns

-- spec: core.check.hold.exit
structure History where
  parent : Receiver
  origin : Source
  components : List Receiver
  actions : List Action

-- spec: core.check.hold.exit
def record (h : History) (p : Option (Pin × Bool)) : Record :=
  ⟨h.parent,h.origin,h.components,p⟩

-- spec: core.check.hold.exit
def live (h : History) : Phase → Table
  | .fresh => [record h none]
  | .active p => [record h (some (p,false))]
  | .exited p => [record h (some (p,true))]
  | .released => []

-- spec: core.check.hold.exit
theorem faithful (h : History) (p : Phase) :
    (live h p = [] ↔ p = .released) ∧
    ∀ a ∈ live h p, a.parent = h.parent ∧ a.origin = h.origin ∧
      a.components = h.components ∧ phase a = p := by
  cases p <;> simp [live,record,phase]

variable (e : Env)

-- spec: core.check.hold.exit
inductive Along : List History → Table → Prop where
  | nil : Along [] []
  | cons : EntryTrace.Path e h.parent .fresh h.actions p → Along hs tail →
      Along (h :: hs) (live h p ++ tail)

-- spec: core.check.hold.exit
def collect : List History → Except Unit Table
  | [] => .ok []
  | h :: hs => do
    let p ← EntryTrace.run e h.parent .fresh h.actions
    let t ← collect hs
    return live h p ++ t

-- spec: core.check.hold.exit
theorem collected (hs : List History) (out : Table) : collect e hs = .ok out ↔ Along e hs out := by
  induction hs generalizing out with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons h hs ih =>
    simp only [collect,bind_ok,EntryTrace.checked,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨_,ok,_,tail,rfl⟩; exact .cons ok tail
    · intro ok; cases ok with
      | cons a b => exact ⟨_,a,_,b,rfl⟩

-- spec: core.check.hold.exit
def stage := Stage.ofDecision (collect e) (Along e) (collected e)

-- spec: core.check.hold.exit
def returning (v : View) := (stage e).thenDo (EntryReturn.stage v)

-- spec: core.check.hold.exit
theorem accepted (v : View) (hs : List History) (out : Table) :
    (returning e v).check hs = .ok out ↔ Along e hs out ∧ EntryReturn.Transfers (EntryReturn.roots v) out := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,a,b,rfl⟩; exact ⟨a,b⟩
  · exact fun h => ⟨_,h.1,h.2,rfl⟩

variable {e}

-- spec: core.check.hold.exit
theorem accounted (ok : Along e hs out) (m : h ∈ hs) :
    EntryTrace.Path e h.parent .fresh h.actions .released ∨
      ∃ a ∈ out, a.parent = h.parent ∧ a.origin = h.origin ∧
        a.components = h.components ∧ EntryTrace.Path e h.parent .fresh h.actions (phase a) := by
  induction ok with
  | nil => cases m
  | @cons p xs tail x path _ ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · by_cases gone : live h p = []
      · exact .inl (((faithful h p).1.mp gone) ▸ path)
      obtain ⟨a,i⟩ := List.exists_mem_of_ne_nil _ gone
      obtain ⟨r,s,t,eq⟩ := (faithful h p).2 a i
      exact .inr ⟨a,List.mem_append_left _ i,r,s,t,eq.symm ▸ path⟩
    rcases ih mem with paid|⟨a,i,g⟩
    · exact .inl paid
    · exact .inr ⟨a,List.mem_append_right _ i,g⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem all_paths {branches : List (List History)} {hs : List History} {h : History} {v : View} (normal : v.places = [])
    (ok : ∀ hs ∈ branches, (returning e v).check hs = .ok out) (atPath : hs ∈ branches) (m : h ∈ hs) :
    out = [] ∧ (h.actions = [.release] ∨ ∃ c i a o rem,
      h.actions = [.enter c i,.leave a,.release] ∧ EntryOpen.Valid e h.parent c i o ∧
      EntryClose.Valid e o.pin a rem) := by
  obtain ⟨along,trans⟩ := (accepted ..).mp (ok hs atPath)
  have empty := ((EntryReturn.ordinary (hs := out) (out := out) normal).mp
    ((Stage.accepts ..).mpr ⟨trans,rfl⟩)).1
  refine ⟨empty,(EntryTrace.complete ..).mp ?_⟩
  rcases accounted along m with paid|⟨a,i,_⟩
  · exact paid
  · rw [empty] at i; cases i

end Reference.Validity.EntryPaths
