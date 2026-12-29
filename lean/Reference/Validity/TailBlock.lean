import Reference.Validity.TailRefill

/-! One forward scan over specialized entries, in declaration order.
A use of an earlier entry can only point back. A refill consumes the
entry, so it too is unavailable to dependent entries outside. -/
namespace Reference.Validity.TailBlock
open TailEntry TailRefill

-- spec: fn.contract.tail
inductive Route where
  | pass | stay | fill (place : Nat)
  deriving DecidableEq

-- spec: fn.contract.tail
abbrev Row := Entry × Route

-- spec: fn.contract.tail
structure State where
  holes : List Hole := []
  hidden : List Key := []

-- spec: fn.contract.tail
def move (s : State) (e : Entry) (dest : Route) (rest : List Hole) : State :=
  ⟨rest,if dest = .pass then s.hidden else e.key :: s.hidden⟩

-- spec: fn.contract.tail
inductive Routes (f : Frame) (s : State) (e : Entry) : Route → State → Prop where
  | fill : First e s.holes (some i) hs → Routes f s e (.fill i) (move s e (.fill i) hs)
  | pass : First e s.holes none hs → Leaves f s.hidden e →
      Routes f s e .pass (move s e .pass hs)
  | stay : First e s.holes none hs → ¬Leaves f s.hidden e →
      Routes f s e .stay (move s e .stay hs)

-- spec: fn.contract.tail
def route (f : Frame) (s : State) (e : Entry) : Route × State :=
  let (dest,rest) := claim e s.holes
  let d := match dest with
    | some i => Route.fill i
    | none => if leaves f s.hidden e then .pass else .stay
  (d,move s e d rest)

-- spec: fn.contract.tail
theorem routed (f : Frame) (s : State) (e : Entry) (d : Route) (t : State) :
    route f s e = (d,t) ↔ Routes f s e d t := by
  constructor
  · unfold route
    obtain ⟨i,hs,eq⟩ : ∃ i hs, claim e s.holes = (i,hs) :=
      ⟨(claim e s.holes).1,(claim e s.holes).2,rfl⟩
    rw [eq]
    cases i with
    | some => intro h; cases h; exact .fill ((claimed ..).mp eq)
    | none =>
      cases ok : leaves f s.hidden e <;> intro h <;> cases h
      · exact .stay ((claimed ..).mp eq) fun p => by rw [(allowed ..).mpr p] at ok; cases ok
      · exact .pass ((claimed ..).mp eq) ((allowed ..).mp ok)
  · intro h
    cases h with
    | fill taken => rw [route,(claimed ..).mpr taken]
    | pass vacant ok => rw [route,(claimed ..).mpr vacant,(allowed ..).mpr ok]; rfl
    | stay vacant bad =>
      have neg := Bool.eq_false_iff.mpr fun p => bad ((allowed ..).mp p)
      rw [route,(claimed ..).mpr vacant,neg]; rfl

-- spec: fn.contract.tail
inductive Crossing (f : Frame) : State → List Entry → List Row → State → Prop where
  | done : Crossing f s [] [] s
  | next : Routes f s e d t → Crossing f t xs ys u →
      Crossing f s (e::xs) ((e,d)::ys) u

-- spec: fn.contract.tail
def scan (f : Frame) (s : State) : List Entry → List Row × State
  | [] => ([],s)
  | e::xs =>
    let (d,t) := route f s e
    let (ys,u) := scan f t xs
    ((e,d)::ys,u)

-- spec: fn.contract.tail
theorem scanned (f : Frame) (s : State) (xs : List Entry) (ys : List Row) (u : State) :
    scan f s xs = (ys,u) ↔ Crossing f s xs ys u := by
  constructor
  · induction xs generalizing s ys u with
    | nil => intro h; cases h; exact .done
    | cons e xs ih =>
      rw [scan]
      cases a : route f s e with
      | mk d t =>
        dsimp only
        cases b : scan f t xs
        intro h; cases h
        exact .next ((routed ..).mp a) (ih _ _ _ b)
  · intro h
    induction h with
    | done => rfl
    | next step _ ih => simp only [scan,(routed ..).mpr step,ih]

-- spec: fn.contract.tail
def stage (f : Frame) (s : State) : Stage (List Entry) (List Row × State) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (scan f s xs))
    (fun xs o => Crossing f s xs o.1 o.2)
    (by rintro xs ⟨ys,u⟩; rw [Except.ok.injEq,scanned])

-- spec: fn.contract.tail
theorem account (h : Crossing f s xs ys u) : ys.map Prod.fst = xs := by
  induction h with
  | done => rfl
  | next _ _ ih => rw [List.map_cons,ih]

-- spec: fn.contract.tail
theorem hidden (h : Routes f s e d t) (k : Key) :
    k ∈ t.hidden ↔ (k = e.key ∧ d ≠ .pass) ∨ k ∈ s.hidden := by
  cases h <;> simp [move]

-- spec: fn.contract.tail
theorem closed (h : Crossing f s xs ys u) (k : Key) (m : k ∈ s.hidden) :
    ∀ e, (e,Route.pass) ∈ ys → Ref.earlier k ∉ VersionRead.refs e.form.ty := by
  induction h with
  | done => simp
  | next step _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      cases step with
      | pass _ ok => exact fun r => ok.1 _ r m
    · exact ih ((hidden step k).mpr (.inr m)) e later

-- spec: fn.contract.tail
theorem blocked (step : Routes f s e d t) (inside : d ≠ .pass)
    (rest : Crossing f t xs ys u) (m : (q,Route.pass) ∈ ys) :
    Ref.earlier e.key ∉ VersionRead.refs q.form.ty :=
  closed rest _ ((hidden step _).mpr (.inl ⟨rfl,inside⟩)) q m

-- spec: fn.contract.tail
def exports (rows : List Row) :=
  rows.filterMap fun row => if row.2 = .pass then some row.1 else none

-- spec: fn.contract.tail
theorem exported (rows : List Row) (e : Entry) :
    e ∈ exports rows ↔ (e,Route.pass) ∈ rows := by
  rw [exports,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,d⟩,m,h⟩
    split at h
    · next eq => cases eq; cases h; exact m
    · cases h
  · exact fun m => ⟨_,m,rfl⟩

end Reference.Validity.TailBlock
