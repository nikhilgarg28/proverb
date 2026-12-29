import Reference.Validity.DecisionFact

/-! RFC 0113 at the resolved conjunction boundary. An endpoint can be
read in the current outer context, mention the quantified variable or
a later one, or need an additional premise. Only the first kind
supplies an iteration limit. Other endpoints retain their meaning in
the residual premise. -/
namespace Reference.Validity.RangeBound

-- spec: logic.decide.range
inductive Endpoint where
  | outer (n : Nat)
  | current (value : Nat → Nat)
  | later (value : Nat → Nat)
  | dependent (value : Nat → Nat)

-- spec: logic.decide.range
def Endpoint.read (i : Nat) : Endpoint → Nat
  | .outer e => e
  | .current f | .later f | .dependent f => f i

/-- The binder is on the left for lt and le, on the right for gt and ge.
Other comparisons, including lower bounds, remain ordinary premises. -/
-- spec: logic.decide.range
inductive Direction where
  | lt | le | gt | ge

-- spec: logic.decide.range
inductive Part where
  | upper (op : Direction) (rhs : Endpoint)
  | other (claim : Nat → Prop)

-- spec: logic.decide.range
def Part.holds (i : Nat) : Part → Prop
  | .upper .lt rhs => i < rhs.read i
  | .upper .le rhs => i ≤ rhs.read i
  | .upper .gt rhs => rhs.read i > i
  | .upper .ge rhs => rhs.read i ≥ i
  | .other claim => claim i

-- spec: logic.decide.range
def Premise (parts : List Part) (i : Nat) := ∀ p ∈ parts, p.holds i

-- spec: logic.decide.range
inductive Conjunction where
  | atom (p : Part)
  | both (left right : Conjunction)
  | chain (initial : Nat → Prop) (last : Part)

-- spec: logic.decide.range
def flatten : Conjunction → List Part
  | .atom p => [p]
  | .both l r => flatten l ++ flatten r
  | .chain earlier last => [.other earlier,last]

-- spec: logic.decide.range
def Conjunction.holds (i : Nat) : Conjunction → Prop
  | .atom p => p.holds i
  | .both l r => l.holds i ∧ r.holds i
  | .chain earlier last => earlier i ∧ last.holds i

-- spec: logic.decide.range
theorem split_at (l r : List Part) (i : Nat) :
    Premise (l ++ r) i ↔ Premise l i ∧ Premise r i := by
  simp [Premise,List.mem_append,or_imp,forall_and]

-- spec: logic.decide.range
theorem flattened (c : Conjunction) (i : Nat) : Premise (flatten c) i ↔ c.holds i := by
  induction c with
  | atom | chain => simp [flatten,Premise,Conjunction.holds,Part.holds]
  | both _ _ l r => rw [flatten,split_at,l,r,Conjunction.holds]

-- spec: logic.decide.range
inductive Bounds : Part → Nat → Prop where
  | lt : Bounds (.upper .lt (.outer n)) n
  | le : Bounds (.upper .le (.outer n)) (n+1)
  | gt : Bounds (.upper .gt (.outer n)) n
  | ge : Bounds (.upper .ge (.outer n)) (n+1)

-- spec: logic.decide.range
def limit : Part → Option Nat
  | .upper .lt (.outer n) | .upper .gt (.outer n) => some n
  | .upper .le (.outer n) | .upper .ge (.outer n) => some (n+1)
  | _ => none

-- spec: logic.decide.range
theorem recognized (p : Part) (n : Nat) : limit p = some n ↔ Bounds p n := by
  constructor
  · cases p with
    | other => simp [limit]
    | upper op rhs =>
      cases op <;> cases rhs <;> simp [limit] <;> rintro rfl <;> constructor
  · intro h; cases h <;> rfl

-- spec: logic.decide.range
theorem interval (p : Part) (n : Nat) (h : Bounds p n) (i : Nat) : p.holds i ↔ i < n := by
  cases h <;> simp [Part.holds,Endpoint.read,Nat.lt_succ_iff]

-- spec: logic.decide.range
structure Cut where
  before : List Part
  chosen : Part
  after : List Part
  size : Nat

-- spec: logic.decide.range
def First (parts : List Part) (cut : Cut) :=
  parts = cut.before ++ cut.chosen :: cut.after ∧ Bounds cut.chosen cut.size ∧
    ∀ p ∈ cut.before, ∀ n, ¬ Bounds p n

-- spec: logic.decide.range
def find : List Part → Option Cut
  | [] => none
  | p :: ps =>
    match limit p with
    | some n => some ⟨[],p,ps,n⟩
    | none => (find ps).map (fun c => {c with before := p :: c.before})

-- spec: logic.decide.range
theorem skipped (p : Part) : limit p = none ↔ ∀ n, ¬ Bounds p n := by
  simp only [← recognized]
  cases limit p <;> simp

-- spec: logic.decide.range
theorem found (parts : List Part) (cut : Cut) (h : find parts = some cut) :
    First parts cut := by
  induction parts generalizing cut with
  | nil => contradiction
  | cons p ps ih =>
    rw [find] at h
    cases e : limit p with
    | some n =>
      rw [e] at h
      obtain rfl := Option.some.inj h
      exact ⟨rfl,(recognized ..).mp e,by simp⟩
    | none =>
      rw [e] at h
      obtain ⟨c,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨eq,bound,earlier⟩ := ih c rest
      refine ⟨congrArg (p :: ·) eq,bound,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | prev
      · exact (skipped ..).mp e
      · exact earlier q prev

-- spec: logic.decide.range
theorem complete (parts : List Part) (cut : Cut) (h : First parts cut) :
    find parts = some cut := by
  rcases cut with ⟨pre,p,post,n⟩
  rcases h with ⟨rfl,bound,skip⟩
  change Bounds p n at bound
  change find (pre ++ p :: post) = some ⟨pre,p,post,n⟩
  change ∀ q ∈ pre, ∀ k, ¬ Bounds q k at skip
  induction pre with
  | nil => simp [find,(recognized p n).mpr bound]
  | cons q qs ih =>
    have none := (skipped q).mpr (skip q (.head _))
    have rest := ih (fun a mem => skip a (.tail _ mem))
    rw [List.cons_append,find,none,rest]
    rfl

-- spec: logic.decide.range
theorem selected (parts : List Part) (cut : Cut) : find parts = some cut ↔ First parts cut :=
  ⟨found parts cut,complete parts cut⟩

-- spec: logic.decide.range
theorem absent (parts : List Part) :
    find parts = none ↔ ∀ p ∈ parts, ∀ n, ¬ Bounds p n := by
  induction parts with
  | nil => simp [find]
  | cons p ps ih =>
    rw [find,List.forall_mem_cons,← ih,← skipped]
    cases limit p <;> simp

-- spec: logic.decide.range
def location (c : Cut) := (c.before.length,c.size)

-- spec: logic.decide.range
def firstLimit : List (Option Nat) → Option (Nat × Nat)
  | [] => none
  | some n :: _ => some (0,n)
  | none :: tail => (firstLimit tail).map (fun (i,n) => (i+1,n))

-- spec: logic.decide.range
theorem positions (ps : List Part) :
    (find ps).map location = firstLimit (ps.map limit) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [find,List.map_cons]
    cases limit p with
    | some => rfl
    | none =>
      rw [firstLimit,← ih]
      cases find ps <;> rfl

/-- Changing the values of an unavailable endpoint or any ordinary
premise cannot affect the choice of occurrence or the iteration size. -/
-- spec: logic.decide.range
theorem stable (a b : List Part) (same : a.map limit = b.map limit) :
    (find a).map location = (find b).map location := by rw [positions,positions,same]

end Reference.Validity.RangeBound
