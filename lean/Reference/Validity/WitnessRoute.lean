import Reference.Validity.Stage

/-! Follow the evidence written at a generic call. A dictionary ID
identifies a resolved proof source, including any substitution, never
a layout or a spelling. Hop indices name the selected requirement in
declaration order. Entries in the table are supplied by the ordinary
well-formed evidence judgment, independently of proof ordering. -/
namespace Reference.Validity.WitnessRoute

-- spec: core.check.generic-logic core.check.evidence
inductive Hop where
  | parent (edge : Nat)
  | associated (member bound : Nat)
  | requirement (index : Nat)
  deriving DecidableEq

-- spec: core.check.generic-logic core.check.evidence
abbrev Table := Nat → Hop → Option Nat

-- spec: core.check.generic-logic core.check.evidence
inductive Path (t : Table) : Nat → List Hop → Nat → Prop where
  | here : Path t a [] a
  | step : t a h = some b → Path t b hs c → Path t a (h :: hs) c

-- spec: core.check.generic-logic core.check.evidence
def follow (t : Table) (a : Nat) : List Hop → Option Nat
  | [] => some a
  | h :: hs => (t a h).bind fun b => follow t b hs

-- spec: core.check.generic-logic core.check.evidence
theorem followed (t : Table) (a : Nat) (hs : List Hop) (b : Nat) :
    follow t a hs = some b ↔ Path t a hs b := by
  induction hs generalizing a with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .here
    · intro h; cases h; rfl
  | cons h hs ih =>
    rw [follow,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨k,step,path⟩
      exact .step step ((ih k).mp path)
    · intro path
      cases path with
      | step first rest => exact ⟨_,first,(ih _).mpr rest⟩

-- spec: core.check.generic-logic core.check.evidence
theorem composed (t : Table) (a : Nat) (p q : List Hop) :
    follow t a (p ++ q) = (follow t a p).bind (fun b => follow t b q) := by
  induction p generalizing a with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.cons_append,follow]
    cases t a h with
    | none => rfl
    | some b => exact ih b

-- spec: core.check.generic-logic core.check.evidence
inductive Source where
  | argument (slot : Nat)
  | supplied (id : Nat)
  deriving DecidableEq

-- spec: core.check.generic-logic core.check.evidence
structure Route where
  source : Source
  steps : List Hop
  deriving DecidableEq

-- spec: core.check.generic-logic core.check.evidence
def start (env : List Nat) : Source → Option Nat
  | .argument i => env[i]?
  | .supplied id => some id

-- spec: core.check.generic-logic core.check.evidence
def resolve (t : Table) (env : List Nat) (r : Route) :=
  (start env r.source).bind fun a => follow t a r.steps

-- spec: core.check.generic-logic core.check.evidence
def Resolves (t : Table) (env : List Nat) (r : Route) (b : Nat) :=
  ∃ a, (match r.source with
    | .argument i => env[i]? = some a
    | .supplied id => id = a) ∧ Path t a r.steps b

-- spec: core.check.generic-logic core.check.evidence
theorem resolved (t : Table) (env : List Nat) (r : Route) (b : Nat) :
    resolve t env r = some b ↔ Resolves t env r b := by
  simp only [resolve,Option.bind_eq_some_iff,followed,Resolves]
  cases r.source <;> simp [start]

-- spec: core.check.generic-logic core.check.evidence
def stage (t : Table) (env : List Nat) : Stage Route Nat Unit :=
  Stage.ofDecision (fun r => match resolve t env r with
    | some b => .ok b
    | none => .error ()) (Resolves t env)
    (by intro r b; rw [← resolved]; cases resolve t env r <;> simp)

-- spec: core.check.generic-logic core.check.evidence
theorem extension (t : Table) (env : List Nat) (r : Route) (hs : List Hop) (a : Nat)
    (yes : Resolves t env r a) :
    resolve t env {r with steps := r.steps ++ hs} = follow t a hs := by
  have ok := (resolved ..).mpr yes
  unfold resolve at ok
  obtain ⟨b,first,h⟩ := Option.bind_eq_some_iff.mp ok
  simp [resolve,first,composed,h]

end Reference.Validity.WitnessRoute
