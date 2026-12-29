import Contract

/- An ownership fragment after name and type resolution. Indices are in
   declaration order. All condition values are external inputs and both
   branches reach their join. Assignments target immutable locals. -/
namespace Ground.Branch
open Local (Kind)
variable {n : Nat}

abbrev Kinds (n : Nat) := Fin n → Kind
inductive Phase where
  | fresh | live | spent
  deriving DecidableEq, Repr
abbrev State (n : Nat) := Fin n → Phase
abbrev Mask (n : Nat) := Fin n → Bool

def put {α : Type} (s : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else s j

inductive Action (n : Nat) where
  | init (i : Fin n) (value : Nat)
  | pass (i : Fin n)
  | read (i : Fin n)
  | transfer (src dst : Fin n)

inductive Block (n : Nat) where
  | act (a : Action n)
  | seq (a b : Block n)
  | branch (guard : Nat) (yes no : Block n)

-- Seal only on the edge that owns a value. It forgets plain values,
-- drops managed ones and is forbidden on live linear values.
inductive Code (n : Nat) where
  | act (a : Action n)
  | seq (a b : Code n)
  | branch (guard : Nat) (yes no : Code n)
  | seal (remove : Mask n)

structure Out (n : Nat) where
  post : State n
  code : Code n

inductive Fault where
  | operation | linearJoin | linearExit
  deriving DecidableEq, Repr

def consume (k : Kinds n) (s : State n) (i : Fin n) : State n :=
  if k i = .copy then s else put s i .spent

inductive Step (k : Kinds n) (s : State n) : Action n → State n → Prop where
  | init : s i = .fresh → Step k s (.init i v) (put s i .live)
  | pass : s i = .live → Step k s (.pass i) (consume k s i)
  | read : s i = .live → Step k s (.read i) s
  | transfer : s i = .live → s j = .fresh → k i = k j →
      Step k s (.transfer i j) (put (consume k s i) j .live)

/-- For the supported local classes the merge has three independent
    requirements. A live linear obligation must agree on both paths. -/
def Joins (k : Kinds n) (a b t : State n) : Prop :=
  ∀ i, (t i = .live ↔ a i = .live ∧ b i = .live) ∧
       (t i = .fresh ↔ a i = .fresh ∧ b i = .fresh) ∧
       (k i = .linear → (a i = .live ↔ b i = .live))

def trim (s t : State n) : Mask n := fun i => decide (s i = .live ∧ t i ≠ .live)
def edge (a : Out n) (t : State n) := Code.seq a.code (.seal (trim a.post t))

inductive Valid (k : Kinds n) : State n → Block n → Out n → Prop where
  | act : Step k s a t → Valid k s (.act a) ⟨t, .act a⟩
  | seq : Valid k s a x → Valid k x.post b y →
      Valid k s (.seq a b) ⟨y.post, .seq x.code y.code⟩
  | branch : Valid k s a x → Valid k s b y → Joins k x.post y.post t →
      Valid k s (.branch g a b) ⟨t, .branch g (edge x t) (edge y t)⟩

def Conflict (k : Kinds n) (a b : State n) : Prop :=
  ∃ i, k i = .linear ∧ ¬(a i = .live ↔ b i = .live)

inductive Reject (k : Kinds n) : State n → Block n → Fault → Prop where
  | blocked : (¬ ∃ t, Step k s a t) → Reject k s (.act a) .operation
  | first : Reject k s a e → Reject k s (.seq a b) e
  | second : Valid k s a x → Reject k x.post b e → Reject k s (.seq a b) e
  | left : Reject k s a e → Reject k s (.branch g a b) e
  | right : Valid k s a x → Reject k s b e → Reject k s (.branch g a b) e
  | clash : Valid k s a x → Valid k s b y → Conflict k x.post y.post →
      Reject k s (.branch g a b) .linearJoin

def advance (k : Kinds n) (s : State n) : Action n → Option (State n)
  | .init i _ => if s i = .fresh then some (put s i .live) else none
  | .pass i => if s i = .live then some (consume k s i) else none
  | .read i => if s i = .live then some s else none
  | .transfer i j => if k i = k j ∧ s i = .live ∧ s j = .fresh then
      some (put (consume k s i) j .live) else none

def combine : Phase → Phase → Phase
  | .fresh, .fresh => .fresh
  | .live, .live => .live
  | _, _ => .spent

-- Materialize joins once. A later lookup never replays the predecessor tree.
def merge (k : Kinds n) (a b : State n) : Option (State n) :=
  if (List.finRange n).any (fun i =>
      decide (k i = .linear) && (decide (a i = .live) != decide (b i = .live))) then none
  else
    let v := Vector.ofFn fun i => combine (a i) (b i)
    some fun i => v[i.val]

def check (k : Kinds n) (s : State n) : Block n → Except Fault (Out n)
  | .act a => match advance k s a with
    | none => .error .operation
    | some t => .ok ⟨t, .act a⟩
  | .seq a b => do
    let x ← check k s a
    let y ← check k x.post b
    return ⟨y.post, .seq x.code y.code⟩
  | .branch g a b => do
    let x ← check k s a
    let y ← check k s b
    let some t := merge k x.post y.post | throw .linearJoin
    return ⟨t, .branch g (edge x t) (edge y t)⟩

variable {k : Kinds n} {s t : State n} {a : Action n} {p : Block n} {o : Out n} {e : Fault}

theorem advance_iff : advance k s a = some t ↔ Step k s a t := by
  constructor
  · intro ha; cases a <;> simp only [advance] at ha <;> split at ha <;> first | contradiction | (injection ha with hh; subst t; rename_i h)
    · exact .init h
    · exact .pass h
    · exact .read h
    · exact .transfer h.2.1 h.2.2 h.1
  · intro h; cases h <;> simp_all [advance]

theorem conflict_iff {a b : State n} : merge k a b = none ↔ Conflict k a b := by
  simp [merge, Conflict, bne_iff_ne]

theorem phase (x y z : Phase) : combine x y = z ↔
    (z = .live ↔ x = .live ∧ y = .live) ∧ (z = .fresh ↔ x = .fresh ∧ y = .fresh) := by
  cases x <;> cases y <;> cases z <;> decide

-- An immutable binding remains assignable only when fresh on both paths.
-- A managed value can be forgotten on one path. A linear one cannot.
-- spec: values.open.join
theorem merge_iff {a b : State n} : merge k a b = some t ↔ Joins k a b t := by
  have h := @conflict_iff n k a b
  unfold merge at *
  split <;> rename_i eq
  · rw [ite_eq_left eq] at h
    simp only [reduceCtorEq, false_iff]
    obtain ⟨i, lin, diff⟩ := h.mp rfl
    exact fun j => diff ((j i).2.2 lin)
  · rw [ite_eq_right eq] at h
    have agree : ∀ i, k i = .linear → (a i = .live ↔ b i = .live) := by
      intro i lin
      apply Classical.byContradiction; intro bad
      cases h.mpr ⟨i,lin,bad⟩
    simp only [Option.some.injEq, funext_iff, Vector.getElem_ofFn, Fin.eta, phase, Joins]
    exact ⟨fun m i => ⟨(m i).1,(m i).2,agree i⟩, fun j i => ⟨(j i).1,(j i).2.1⟩⟩

theorem correct (k : Kinds n) (s : State n) (p : Block n) :
    match check k s p with
    | .ok o => Valid k s p o
    | .error e => Reject k s p e := by
  induction p generalizing s with
  | act a =>
    rw [check]
    cases h : advance k s a with
    | none =>
      exact .blocked (by rintro ⟨t,step⟩; cases h.symm.trans (advance_iff.mpr step))
    | some t => exact .act (advance_iff.mp h)
  | seq a b ia ib =>
    specialize ia s
    rw [check]
    cases h : check k s a with
    | error => rw [h] at ia; exact .first ia
    | ok x =>
      rw [h] at ia
      specialize ib x.post
      simp only [Bind.bind, Except.bind]
      cases j : check k x.post b with
      | error => rw [j] at ib; exact .second ia ib
      | ok => rw [j] at ib; exact .seq ia ib
  | branch g a b ia ib =>
    specialize ia s
    specialize ib s
    rw [check]
    cases h : check k s a with
    | error => rw [h] at ia; exact .left ia
    | ok x =>
      rw [h] at ia
      simp only [Bind.bind, Except.bind]
      cases j : check k s b with
      | error => rw [j] at ib; exact .right ia ib
      | ok y =>
        rw [j] at ib
        simp only
        cases m : merge k x.post y.post with
        | none => exact .clash ia ib (conflict_iff.mp m)
        | some t => exact .branch ia ib (merge_iff.mp m)

theorem complete (h : Valid k s p o) : check k s p = .ok o := by
  induction h with
  | act step => rw [check, advance_iff.mpr step]
  | seq _ _ ia ib => simp [check, ia, ib, Bind.bind, Except.bind, pure, Except.pure]
  | branch _ _ j ia ib =>
    simp [check, ia, ib, merge_iff.mpr j, Bind.bind, Except.bind, pure, Except.pure]

theorem reject_complete (h : Reject k s p e) : check k s p = .error e := by
  induction h with
  | @blocked s a bad =>
    rw [check]
    cases h : advance k s a with
    | none => rfl
    | some t => exact (bad ⟨t, advance_iff.mp h⟩).elim
  | first _ ih | left _ ih => rw [check, ih]; rfl
  | second v _ ih | right v _ ih =>
    simp [check, complete v, ih, Bind.bind, Except.bind]
  | clash x y m =>
    simp [check, complete x, complete y, conflict_iff.mpr m, Bind.bind, Except.bind]
    rfl

def stage (k : Kinds n) (s : State n) : Stage (Block n) (Out n) Fault where
  check := check k s
  valid := Valid k s
  rejects := Reject k s
  accepts p o := ⟨fun h => by have q := correct k s p; rw [h] at q; exact q, complete⟩
  errors p e := ⟨fun h => by have q := correct k s p; rw [h] at q; exact q, reject_complete⟩

def live (s : State n) : Mask n := fun i => decide (s i = .live)
def clearable (k : Kinds n) (m : Mask n) : Prop := ∀ i, m i = true → k i ≠ .linear

def close (k : Kinds n) : Stage (Out n) (Code n) Unit where
  check o := if (List.finRange n).any (fun i => live o.post i && decide (k i = .linear))
      then .error () else .ok (.seq o.code (.seal (live o.post)))
  valid o c := clearable k (live o.post) ∧ c = .seq o.code (.seal (live o.post))
  rejects o _ := ∃ i, o.post i = .live ∧ k i = .linear
  accepts o c := by
    simp [clearable, live]
    split <;> simp_all <;> grind
  errors o e := by cases e; simp [live]

def empty (n : Nat) : State n := fun _ => .fresh
def compile (k : Kinds n) := (stage k (empty n)).thenDo (close k)

end Ground.Branch
