import Reference.Validity.NameGrant

/-! Check one names! occurrence in a resolved expression. A diagnostic
identifies the occurrence, or the first unavailable name. No sorting,
filtering or coalescing of repeated names is permitted here. -/
namespace Reference.Validity.NameList
open NameGrant OpeningAccess

-- spec: logic.strategy.names
inductive At where
  | byClosure | functionBody | elsewhere

-- spec: logic.strategy.names
structure Request where
  location : Nat
  context : At
  paths : List Path

-- spec: logic.strategy.names
inductive Fault where
  | misplaced (location : Nat)
  | tooMany (location : Nat)
  | unavailable (location : Nat)

-- spec: logic.strategy.names
inductive Ordered (c : Caller) : List Path → List Grant → Prop where
  | empty : Ordered c [] []
  | next : NameGrant.Valid c p u → Ordered c ps us → Ordered c (p::ps) (u::us)

-- spec: logic.strategy.names
inductive First (c : Caller) : List Path → Nat → Prop where
  | here : (¬ ∃ u, NameGrant.Valid c p u) → First c (p::ps) p.location
  | later : NameGrant.Valid c p u → First c ps loc → First c (p::ps) loc

-- spec: logic.strategy.names
def collect (c : Caller) : List Path → Except Nat (List Grant)
  | [] => .ok []
  | p :: ps =>
    match issue c p with
    | none => .error p.location
    | some u => (collect c ps).map (u :: ·)

-- spec: logic.strategy.names
theorem collected (c : Caller) (ps : List Path) (us : List Grant) :
    collect c ps = .ok us ↔ Ordered c ps us := by
  constructor
  · induction ps generalizing us with
    | nil =>
      intro eq
      cases Except.ok.inj eq
      exact .empty
    | cons p ps ih =>
      rw [collect]
      cases h : issue c p with
      | none => intro eq; contradiction
      | some u =>
        cases rest : collect c ps with
        | error => intro eq; contradiction
        | ok vs =>
          intro eq
          cases Except.ok.inj eq
          exact .next ((issued ..).mp h) (ih vs rest)
  · intro h
    induction h with
    | empty => rfl
    | next ok _ ih => rw [collect,(issued ..).mpr ok,ih]; rfl

-- spec: logic.strategy.names
theorem stopped (c : Caller) (ps : List Path) (loc : Nat) :
    collect c ps = .error loc ↔ First c ps loc := by
  constructor
  · induction ps with
    | nil => intro eq; contradiction
    | cons p ps ih =>
      rw [collect]
      cases h : issue c p with
      | none =>
        intro eq
        cases Except.error.inj eq
        exact .here (by simp [← issued,h])
      | some u =>
        cases rest : collect c ps with
        | ok => intro eq; contradiction
        | error other =>
          intro eq
          cases Except.error.inj eq
          exact .later ((issued ..).mp h) (ih rest)
  · intro h
    induction h with
    | @here p ps bad =>
      have missing : issue c p = none := by
        cases h : issue c p with
        | none => rfl
        | some u => exact False.elim (bad ⟨u,(issued ..).mp h⟩)
      rw [collect,missing]
    | later ok _ ih => rw [collect,(issued ..).mpr ok,ih]; rfl

-- spec: logic.strategy.names
def select (c : Caller) (r : Request) : Except Fault (List Grant) :=
  match r.context with
  | .byClosure =>
    if r.paths.length ≤ 32 then (collect c r.paths).mapError Fault.unavailable
    else .error (.tooMany r.location)
  | _ => .error (.misplaced r.location)

-- spec: logic.strategy.names
def Valid (c : Caller) (r : Request) (out : List Grant) :=
  r.context = .byClosure ∧ r.paths.length ≤ 32 ∧ Ordered c r.paths out

-- spec: logic.strategy.names
def Rejects (c : Caller) (r : Request) : Fault → Prop
  | .misplaced loc => r.context ≠ .byClosure ∧ r.location = loc
  | .tooMany loc => r.context = .byClosure ∧ 32 < r.paths.length ∧ r.location = loc
  | .unavailable loc => r.context = .byClosure ∧ r.paths.length ≤ 32 ∧ First c r.paths loc

-- spec: logic.strategy.names
theorem selected (c : Caller) (r : Request) (out : List Grant) :
    select c r = .ok out ↔ Valid c r out := by
  cases h : r.context <;> simp [select,Valid,h,← collected]
  split <;> cases eq : collect c r.paths <;> simp_all [Except.mapError] <;> omega

-- spec: logic.strategy.names
theorem denied (c : Caller) (r : Request) (e : Fault) :
    select c r = .error e ↔ Rejects c r e := by
  cases e <;> cases h : r.context <;> simp [select,Rejects,h,← stopped] <;>
    split <;> cases eq : collect c r.paths <;> simp_all [Except.mapError] <;> omega

-- spec: logic.strategy.names
def stage (c : Caller) : Stage Request (List Grant) Fault :=
  ⟨Valid c,Rejects c,select c,selected c,denied c⟩

-- spec: logic.strategy.names
theorem uses (c : Caller) (ps : List Path) (us : List Grant) (ok : Ordered c ps us) :
    us.map key = ps.map Path.key := by
  induction ok with
  | empty => rfl
  | next yes _ ih => simp [preserves_key _ _ _ yes,ih]

-- spec: logic.strategy.names
theorem origin (c : Caller) (ps : List Path) (us : List Grant) (ok : Ordered c ps us)
    (u : Grant) (mem : u ∈ us) : ∃ p ∈ ps, NameGrant.Valid c p u := by
  induction ok with
  | empty => cases mem
  | next yes _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,.head _,yes⟩
    · obtain ⟨p,h,v⟩ := ih tail
      exact ⟨p,.tail _ h,v⟩

end Reference.Validity.NameList
