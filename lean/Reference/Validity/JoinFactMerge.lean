import Reference.Validity.JoinFactPath

/-! At a join, transport all incoming propositions to the common parameter names. A returning or aborting path contributes no edge. The complete result is an extensional membership function on propositions. No incoming edge yields a distinct unreachable result. -/
namespace Reference.Validity.JoinFactMerge
open JoinFactFresh JoinFactPath

-- spec: logic.facts.exits
inductive End where
  | branch | condition | iteration | broken
  | returned | aborted | back

-- spec: logic.facts.exits
inductive Arrives : End → Prop where
  | branch : Arrives .branch
  | condition : Arrives .condition
  | iteration : Arrives .iteration
  | broken : Arrives .broken

-- spec: logic.facts.exits
def reaches : End → Bool
  | .branch | .condition | .iteration | .broken => true
  | _ => false

-- spec: logic.facts.exits
theorem arrives (e : End) : reaches e = true ↔ Arrives e := by
  constructor
  · cases e <;> intro h <;> first | constructor | cases h
  · intro h; cases h <;> rfl

-- spec: logic.facts.exits
structure Edge where
  exit : End
  events : List Action

-- spec: logic.facts.exits
abbrev Scope := Nat → Bool
-- spec: logic.facts.exits
abbrev Table := Fact → Bool

variable (i : Top) (scope : Scope)

-- spec: logic.facts.exits elab.join
def Common (xs : List Edge) (p : Fact) :=
  Visible scope p ∧ ∀ e ∈ xs, Arrives e.exit → Has i e.events p

-- spec: logic.facts.exits
def collect (xs : List Edge) : Table := fun p =>
  visible scope p && xs.all fun e =>
    if reaches e.exit then query i p e.events else true

-- spec: logic.facts.exits elab.join
theorem collected (xs : List Edge) (p : Fact) :
    collect i scope xs p = true ↔ Common i scope xs p := by
  simp only [collect,Common,Bool.and_eq_true,in_scope,List.all_eq_true]
  refine and_congr Iff.rfl (forall_congr' fun e => forall_congr' fun _ => ?_)
  rw [← arrives,← queried]
  cases reaches e.exit <;> simp

-- spec: logic.facts.exits
def Live (xs : List Edge) := ∃ e ∈ xs, Arrives e.exit

-- spec: logic.facts.exits
def Valid (xs : List Edge) : Option Table → Prop
  | none => ¬Live xs
  | some facts => Live xs ∧ ∀ p, facts p = true ↔ Common i scope xs p

-- spec: logic.facts.exits
def merge (xs : List Edge) : Option Table :=
  if xs.any (fun e => reaches e.exit) then some (collect i scope xs) else none

-- spec: logic.facts.exits
theorem merged (xs : List Edge) (out : Option Table) :
    merge i scope xs = out ↔ Valid i scope xs out := by
  have live : xs.any (fun e => reaches e.exit) = true ↔ Live xs := by
    simp only [List.any_eq_true,arrives,Live]
  cases out with
  | none =>
    change _ ↔ ¬Live xs
    rw [← live,merge]
    cases xs.any (fun e => reaches e.exit) <;> simp
  | some f =>
    constructor
    · unfold merge
      split
      · intro eq; cases eq
        exact ⟨live.mp ‹_›,collected i scope xs⟩
      · intro eq; cases eq
    · rintro ⟨g,means⟩
      rw [merge,live.mpr g]
      exact congrArg some (funext fun p =>
        Bool.eq_iff_iff.mpr ((collected i scope xs p).trans (means p).symm))

-- spec: logic.facts.exits elab.join
def stage : Stage (List Edge) (Option Table) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (merge i scope xs)) (Valid i scope)
    (by intro xs out; rw [Except.ok.injEq,merged])

-- spec: logic.facts.exits elab.join
theorem schedule (same : ∀ e, e ∈ xs ↔ e ∈ ys) :
    merge i scope xs = merge i scope ys := by
  have eq (o : Option Table) : Valid i scope xs o ↔ Valid i scope ys o := by
    cases o <;> simp only [Valid,Live,Common,same]
  exact (merged ..).mpr ((eq _).mpr ((merged ..).mp rfl))

-- spec: logic.facts.exits
theorem drop (a : Edge) (h : ¬ Arrives a.exit) (xs : List Edge) :
    merge i scope (a::xs) = merge i scope xs := by
  have absent := Bool.eq_false_iff.mpr (fun g => h ((arrives ..).mp g))
  have eq : collect i scope (a::xs) = collect i scope xs := by
    funext p
    simp only [collect,List.all_cons,absent,Bool.false_eq_true,ite_false,Bool.true_and]
  simp only [merge,List.any_cons,absent,Bool.false_or,eq]

-- spec: logic.facts.exits
theorem missing (m : e ∈ xs) (a : Arrives e.exit) (bad : ¬Has i e.events p) :
    collect i scope xs p = false :=
  Bool.eq_false_iff.mpr fun h => bad (((collected ..).mp h).2 e m a)

-- spec: logic.facts.exits
theorem hidden (name : r ∈ VersionRead.refs p) (gone : scope r.home = false) (xs : List Edge) :
    collect i scope xs p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := ((collected ..).mp h).1 _ name
  rw [gone] at eq
  cases eq

end Reference.Validity.JoinFactMerge
