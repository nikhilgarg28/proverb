import Branch

namespace Ground.Branch
open Local (Kind)
variable {n : Nat} {k : Kinds n} {s t : State n} {a : Action n}
  {p : Block n} {o : Out n} {c : Code n}

/- Independent instruction check. Core needs only occupancy. It can
   store into a spent slot, which an immutable source program cannot. -/
def takeValue (k : Kinds n) (m : Mask n) (i : Fin n) :=
  if k i = .copy then m else put m i false

def instruction (k : Kinds n) (m : Mask n) : Action n → Option (Mask n)
  | .init i _ => if m i then none else some (put m i true)
  | .read i => if m i then some m else none
  | .pass i => if m i then some (takeValue k m i) else none
  | .transfer i j => if m i && !m j && decide (k i = k j) then
      some (put (takeValue k m i) j true) else none

-- Avoid carrying a chain of earlier masks through successive joins.
def saved (m : Mask n) : Option (Mask n) :=
  let v := Vector.ofFn m
  some fun i => v[i.val]

@[simp] theorem saved_eq (m : Mask n) : saved m = some m := by
  simp [saved]

def verify (k : Kinds n) (m : Mask n) : Code n → Option (Mask n)
  | .act a => instruction k m a
  | .seq a b => (verify k m a).bind fun u => verify k u b
  | .branch _ a b => do
    let u ← verify k m a
    let v ← verify k m b
    if (List.finRange n).all (fun i => u i == v i) then some u else none
  | .seal r =>
    if (List.finRange n).all (fun i => !r i || (m i && decide (k i ≠ .linear))) then
      saved fun i => m i && !r i
    else none

theorem occupied (h : Step k s a t) : instruction k (live s) a = some (live t) := by
  have update (i : Fin n) (v : Phase) (x : State n) :
      live (put x i v) = put (live x) i (decide (v = .live)) := by
    funext j; by_cases eq : j = i <;> simp [live, put, eq]
  have taken (i : Fin n) : takeValue k (live s) i = live (consume k s i) := by
    unfold takeValue consume; split <;> simp [update]
  cases h with
  | @init i _ h => simp [instruction, update, show live s i = false from by simp [live, h]]
  | read h => simp [instruction, live, h]
  | @pass i h => simp [instruction, taken, show live s i = true from by simp [live, h]]
  | @transfer i j hi hj eq =>
    simp [instruction, taken, update, eq, show live s i = true from by simp [live, hi],
      show live s j = false from by simp [live, hj]]

def CanTrim (k : Kinds n) (s t : State n) : Prop :=
  (∀ i, t i = .live → s i = .live) ∧ clearable k (trim s t)

theorem sides {x y : State n} (h : Joins k x y t) : CanTrim k x t ∧ CanTrim k y t := by
  simp only [CanTrim, clearable, trim, decide_eq_true_eq]
  unfold Joins at h
  grind

theorem verify_seal (d : CanTrim k s t) :
    verify k (live s) (.seal (trim s t)) = some (live t) := by
  obtain ⟨sub, ok⟩ := d
  simp only [clearable, trim, decide_eq_true_eq] at ok
  simp [verify, live, trim, funext_iff]
  grind

-- Both incoming edges satisfy the same occupation requirements. No
-- payload is required for a local that is unavailable after the join.
-- spec: elab.join
theorem preserves (h : Valid k s p o) : verify k (live s) o.code = some (live o.post) := by
  induction h with
  | act h => exact occupied h
  | seq _ _ a b => simp [verify, a, b]
  | branch _ _ joined a b =>
    obtain ⟨l,r⟩ := sides joined
    rw [verify, edge, edge, verify, verify, a, b]
    simp only [Bind.bind, Option.bind, verify_seal l, verify_seal r]
    simp

theorem verified (h : (compile k).check p = .ok c) :
    verify k (live (empty n)) c = some (fun _ => false) := by
  obtain ⟨o, valid, ok, rfl⟩ := ((compile k).accepts ..).mp h
  change Valid .. at valid
  have fin : verify k (live o.post) (.seal (live o.post)) = some (fun _ => false) := by
    change clearable k (live o.post) at ok
    simp [verify]
    unfold clearable at ok
    grind
  rw [verify, preserves valid]
  exact fin

/- Effects of the source and erased languages. A value in an unavailable
   slot is unconstrained. This also lets the erased machine retain stale
   bits after a move or cleanup. -/
abbrev Memory (n : Nat) := Fin n → Nat
abbrev Choices := Nat → Bool

inductive Event (n : Nat) where
  | passed (i : Fin n) (v : Nat)
  | dropped (i : Fin n) (v : Nat)
  deriving DecidableEq, Repr

abbrev Result (n : Nat) := Memory n × List (Event n)
abbrev Effect (n : Nat) := Choices → Memory n → Result n

def before (r : Result n) (thenDo : Memory n → Result n) : Result n :=
  let z := thenDo r.1
  (z.1, r.2 ++ z.2)

def effect (a : Action n) : Effect n := fun _ m => match a with
  | .init i v => (put m i v, [])
  | .transfer i j => (put m j (m i), [])
  | .pass i => (m, [.passed i (m i)])
  | .read _ => (m, [])

-- Newest first. Exactly the managed values that lose availability.
def releases (k : Kinds n) (s t : State n) (m : Memory n) : List (Event n) :=
  (List.finRange n).reverse.filterMap fun i =>
    if k i = .managed ∧ s i = .live ∧ t i ≠ .live then some (.dropped i (m i)) else none

def leave (k : Kinds n) (s t : State n) (r : Result n) : Result n :=
  (r.1, r.2 ++ releases k s t r.1)

/-- Denotation of the source, with no reference to instruction trees or the
    checker. Branch choice is a runtime input. Both arms must be justified. -/
inductive Meaning (k : Kinds n) : State n → Block n → State n → Effect n → Prop where
  | act {s t : State n} {a : Action n} : Step k s a t → Meaning k s (.act a) t (effect a)
  | seq {s t : State n} {a : Block n} : Meaning k s a u f → Meaning k u b t h →
      Meaning k s (.seq a b) t (fun g m => before (f g m) (h g))
  | branch {s t : State n} {a : Block n} : Meaning k s a x f → Meaning k s b y h → Joins k x y t →
      Meaning k s (.branch i a b) t (fun g m =>
        if g i then leave k x t (f g m) else leave k y t (h g m))

inductive IR (n : Nat) where
  | store (i : Fin n) (v : Nat)
  | load (i j : Fin n)
  | send (i : Fin n)
  | drops (indices : List (Fin n))
  | seq (a b : IR n)
  | branch (guard : Nat) (yes no : IR n)

def erase (k : Kinds n) : Code n → IR n
  | .act (.init i v) => .store i v
  | .act (.pass i) => .send i
  | .act (.read _) => .drops []
  | .act (.transfer i j) => .load i j
  | .seq a b => .seq (erase k a) (erase k b)
  | .branch i a b => .branch i (erase k a) (erase k b)
  | .seal r => .drops ((List.finRange n).reverse.filter fun i => r i && decide (k i = .managed))

def run (g : Choices) (b : Memory n) : IR n → Result n
  | .store i v => (put b i v, [])
  | .send i => (b, [.passed i (b i)])
  | .load i j => (put b j (b i), [])
  | .drops xs => (b, xs.map fun i => .dropped i (b i))
  | .seq x y =>
    let (m,e) := run g b x
    let (m',e') := run g m y
    (m',e ++ e')
  | .branch i x y => if g i then run g b x else run g b y

def Agree (s : State n) (m b : Memory n) : Prop := ∀ i, s i = .live → m i = b i

def Same (s : State n) (x y : Result n) : Prop := Agree s x.1 y.1 ∧ x.2 = y.2

def Sim (k : Kinds n) (s t : State n) (f : Effect n) (c : Code n) : Prop :=
  ∀ g m b, Agree s m b → Same t (f g m) (run g b (erase k c))

theorem action_sim (h : Step k s a t) : Sim k s t (effect a) (.act a) := by
  intro g m b agree
  cases h <;> simp [Same, effect, erase, run, Agree, consume, put] <;>
    unfold Agree at agree <;> grind [put]

theorem seal_events {m b : Memory n} (agree : Agree s m b) (g : Choices) :
    (run g b (erase k (.seal (trim s t)))).2 = releases k s t m := by
  simp only [run, erase, releases]
  induction (List.finRange n).reverse with
  | nil => rfl
  | cons i is ih =>
    simp [trim] at ih
    by_cases hi : s i = .live
    · by_cases ht : t i = .live
      · simp [ht, trim, ih]
      · by_cases hk : k i = .managed <;> simp [trim, hi, ht, hk, agree i hi, ih]
    · simp [hi, trim, ih]

private theorem appendEq {a b c d : List (Event n)} (h : a = b) (j : c = d) :
    a ++ c = b ++ d := by rw [h,j]

theorem exit_sim {x y : Result n} (eq : Same s x y) (d : CanTrim k s t) (g : Choices) :
    Same t (leave k s t x) (before y (fun b => run g b (erase k (.seal (trim s t))))) := by
  exact ⟨fun i hi => eq.1 i (d.1 i hi), appendEq eq.2 (seal_events eq.1 g).symm⟩

theorem simulation (h : Valid k s p o) :
    ∃ f, Meaning k s p o.post f ∧ Sim k s o.post f o.code := by
  induction h with
  | act h => exact ⟨_, .act h, action_sim h⟩
  | seq _ _ a b =>
    obtain ⟨f,vf,af⟩ := a
    obtain ⟨l,vl,al⟩ := b
    refine ⟨_, .seq vf vl, ?_⟩
    intro g m bits eq
    have x := af g m bits eq
    have y := al g _ _ x.1
    exact ⟨y.1, appendEq x.2 y.2⟩
  | branch _ _ j a b =>
    obtain ⟨f,vf,af⟩ := a
    obtain ⟨l,vl,al⟩ := b
    refine ⟨_, .branch vf vl j, ?_⟩
    intro g m bits eq
    simp only [erase,run]
    split
    · exact exit_sim (af g m bits eq) (sides j).1 g
    · exact exit_sim (al g m bits eq) (sides j).2 g

-- For every runtime choice and initial memory, including unrelated stale
-- bits, cleanup occurs in the source order and preserves every payload.
theorem throughErasure (h : (compile k).check p = .ok c) :
    verify k (live (empty n)) c = some (fun _ => false) ∧
    ∃ t f, Meaning k (empty n) p t f ∧ clearable k (live t) ∧
      ∀ g m b, (run g b (erase k c)).2 = (leave k t (empty n) (f g m)).2 := by
  refine ⟨verified h, ?_⟩
  obtain ⟨o, valid, ok, rfl⟩ := ((compile k).accepts ..).mp h
  obtain ⟨f,vf,sim⟩ := simulation valid
  refine ⟨o.post,f,vf,ok,?_⟩
  intro g m b
  have q := sim g m b (by simp [Agree, empty])
  have mask : live o.post = trim o.post (empty n) := by funext i; simp [live, trim, empty]
  rw [mask]
  exact appendEq q.2.symm (seal_events q.1 g)

-- Every live joined payload in the erased machine equals the conditional
-- of the two source payloads, even when the incoming stale bits differ.
-- spec: elab.join.value
theorem branchValue {x y : Out n} {f h : Effect n} {i : Fin n} {guard : Nat}
    (yes : Sim k s x.post f x.code) (no : Sim k s y.post h y.code)
    (joined : Joins k x.post y.post t) (available : t i = .live)
    (g : Choices) {m b : Memory n} (eq : Agree s m b) :
    (run g b (erase k (.branch guard (edge x t) (edge y t)))).1 i =
      (if g guard then (f g m).1 i else (h g m).1 i) := by
  obtain ⟨l,r⟩ := (joined i).1.mp available
  simp only [erase,run]
  split
  · exact ((yes g m b eq).1 i l).symm
  · exact ((no g m b eq).1 i r).symm

end Ground.Branch
