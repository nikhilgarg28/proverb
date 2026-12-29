import Reference.Validity.ArrivalLaw

/-! Availability of an entire local, after separate checks for legal
assignment, ending and loans. This stage follows a loss through later
code. Partial shapes retain their field checks at the opening boundary. -/
namespace Reference.Validity.ArrivalAccess
open ArrivalShape ArrivalMerge ArrivalPlan

-- spec: values.open.join
inductive Use where
  | read | borrow | byValue | initialize | finish
  deriving DecidableEq

-- spec: values.open.join
inductive Permit : Bool → Use → Bool → Prop where
  | read : Permit true .read true
  | borrow : Permit true .borrow true
  | take : Permit true .byValue false
  | initialize : Permit b .initialize true
  | finish : Permit b .finish false

-- spec: values.open.join
def step (b : Bool) : Use → Except Unit Bool
  | .read | .borrow => if b then .ok true else .error ()
  | .byValue => if b then .ok false else .error ()
  | .initialize => .ok true
  | .finish => .ok false

-- spec: values.open.join
theorem allowed (b : Bool) (u : Use) (c : Bool) : step b u = .ok c ↔ Permit b u c := by
  constructor
  · cases b <;> cases u <;> cases c <;> simp [step] <;> constructor
  · intro h; cases h <;> rfl

-- spec: values.open.join
inductive History : Bool → List Use → Bool → Prop where
  | done : History b [] b
  | next : Permit b u t → History t us c → History b (u::us) c

-- spec: values.open.join
def run (b : Bool) : List Use → Except Unit Bool
  | [] => .ok b
  | u::us => do run (← step b u) us

-- spec: values.open.join
theorem ran (b : Bool) (us : List Use) (c : Bool) : run b us = .ok c ↔ History b us c := by
  induction us generalizing b with
  | nil =>
    constructor
    · intro h; rw [run,Except.ok.injEq] at h; subst c; exact .done
    · intro h; cases h; rfl
  | cons u us ih =>
    simp only [run,bind_ok,allowed,ih]
    exact ⟨fun ⟨_,a,h⟩ => .next a h,by intro ok; cases ok with | next a h => exact ⟨_,a,h⟩⟩

-- spec: values.open.join
def stage (b : Bool) : Stage (List Use) Bool Unit :=
  Stage.ofDecision (run b) (History b) (ran b)

-- spec: values.open.join
theorem blocked (us : List Use) (no : Use.initialize ∉ us) :
    run false us = .ok true → False := by
  induction us with
  | nil => simp [run]
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at no
    have ne := no.1
    cases a <;> first | contradiction | exact ih no.2 | simp [run,step,bind,Except.bind]

-- spec: values.open.join
theorem immediate (u : Use) (us : List Use) (use : u = .read ∨ u = .borrow ∨ u = .byValue) :
    run false (u::us) = .error () := by
  rcases use with rfl | rfl | rfl <;> rfl

-- spec: values.open.join
theorem until_init (before rest : List Use) (no : Use.initialize ∉ before)
    (u : Use) (use : u = .read ∨ u = .borrow ∨ u = .byValue) :
    run false (before ++ u :: rest) = .error () := by
  induction before with
  | nil => exact immediate u rest use
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at no
    have ne := no.1
    cases a <;> first | contradiction | exact ih no.2 | rfl

-- spec: values.open.join
theorem thereafter (us : List Use) :
    run false (.initialize::us) = run true us ∧ run false [.finish] = .ok false := ⟨rfl,rfl⟩

-- spec: values.open.join
theorem after_merge (p : Policy) (xs : Edges) (q : Plan) (ok : check p xs = .ok q)
    (mixed : Mixed (arriving xs)) (u : Use) (us : List Use)
    (use : u = .read ∨ u = .borrow ∨ u = .byValue) :
    run (decide (q.result = some .whole)) (u::us) = .error () := by
  rw [(ArrivalLaw.lost p xs q ok mixed).1]
  exact immediate u us use

end Reference.Validity.ArrivalAccess
