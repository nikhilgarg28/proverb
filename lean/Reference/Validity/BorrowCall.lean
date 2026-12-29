import Reference.Validity.BorrowDispatch

/-! Reassemble in call order. The same group can be evaluated for
several positions. Agreement of its complete award means this needs
neither a cache nor a choice of traversal order in the validity rule. -/
namespace Reference.Validity.BorrowCall
open BorrowParts BorrowSearch BorrowSequence BorrowSource BorrowDispatch

-- spec: perm.merged perm.tuple.parts
inductive Site where
  | ordinary (place : Nat)
  | projection (owner side place : Nat)

-- spec: perm.merged perm.tuple.parts
abbrev Argument := Need × Site

-- spec: perm.merged
def read (m : Nat) (n : Need) (a : Award) : Except Unit Argument :=
  match a.2.find? (fun b => decide (b.need = n)) with
  | none => .error ()
  | some b => .ok (n,.projection m a.1 b.place)

-- spec: perm.merged
def Read (m : Nat) (n : Need) (a : Award) (x : Argument) :=
  ∃ pre b post, a.2 = pre ++ b :: post ∧ (∀ y ∈ pre, y.need ≠ n) ∧
    b.need = n ∧ x = (n,.projection m a.1 b.place)

-- spec: perm.merged
theorem reads (m : Nat) (n : Need) (a : Award) (x : Argument) :
    read m n a = .ok x ↔ Read m n a x := by
  have hit (b : Binding) : a.2.find? (fun y => decide (y.need = n)) = some b ↔
      b.need = n ∧ ∃ pre post, a.2 = pre ++ b :: post ∧ ∀ y ∈ pre, y.need ≠ n := by
    simp only [List.find?_eq_some_iff_append,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not]
  rw [read]
  constructor
  · cases h : a.2.find? (fun y => decide (y.need = n)) with
    | none => intro e; cases e
    | some b =>
      obtain ⟨eq,pre,post,h₁,h₂⟩ := (hit _).mp h
      intro e; cases e
      exact ⟨pre,b,post,h₁,h₂,eq,rfl⟩
  · rintro ⟨pre,b,post,h₁,h₂,eq,rfl⟩
    rw [(hit b).mpr ⟨eq,pre,post,h₁,h₂⟩]

-- spec: perm.merged
def emit (c : Context) (ts : List Ticket) : Ticket → Except Unit Argument
  | (n,.outside p) => .ok (n,.ordinary p)
  | (n,.inside m) =>
    match choose c ts m n with
    | .error _ => .error ()
    | .ok a => read m n a

-- spec: perm.merged
inductive Emits (c : Context) (ts : List Ticket) : Ticket → Argument → Prop where
  | outside : Emits c ts (n,.outside p) (n,.ordinary p)
  | inside : Chosen c ts m n a → Read m n a x → Emits c ts (n,.inside m) x

-- spec: perm.merged
theorem emitted (c : Context) (ts : List Ticket) (t : Ticket) (x : Argument) :
    emit c ts t = .ok x ↔ Emits c ts t x := by
  constructor
  · rcases t with ⟨n,_|m⟩
    · intro e; cases e; exact .outside
    · rw [emit]
      cases h : choose c ts m n with
      | error => intro e; cases e
      | ok a => exact fun yes => .inside ((chosen ..).mp h) ((reads ..).mp yes)
  · intro h
    cases h with
    | outside => rfl
    | inside ok found => rw [emit,(chosen ..).mpr ok]; exact (reads ..).mpr found

-- spec: perm.merged
theorem present (mem : (n,Origin.inside m) ∈ ts) (h : Chosen c ts m n a) :
    ∃ x, emit c ts (n,.inside m) = .ok x := by
  obtain ⟨b,inList,eq⟩ := found_request h mem
  rw [emit,(chosen ..).mpr h]
  simp only [read]
  cases e : a.2.find? (fun y => decide (y.need = n)) with
  | some _ => exact ⟨_,rfl⟩
  | none => exact False.elim ((List.find?_eq_none.mp e) b inList (decide_eq_true eq))

-- spec: perm.merged
theorem blocked (c : Context) (ts : List Ticket) (m : Nat) (n : Need)
    (mem : (n,Origin.inside m) ∈ ts) :
    emit c ts (n,.inside m) = .error () ↔
      ∀ side ∈ c.sides m,
        ¬ ∃ bs, Supplies side (BorrowGroup.bundle (BorrowGroup.demands ts m) n) bs := by
  rw [← failed]
  change _ ↔ choose c ts m n = .error ()
  cases h : choose c ts m n with
  | error => simp [emit,h]
  | ok a =>
    obtain ⟨x,eq⟩ := present mem ((chosen ..).mp h)
    rw [eq]; simp

-- spec: perm.merged
def assign (c : Context) (ts : List Ticket) := ts.mapM (emit c ts)

-- spec: perm.merged
theorem assigned (c : Context) (ts : List Ticket) (xs : List Argument) :
    assign c ts = .ok xs ↔ Align (Emits c ts) ts xs :=
  aligned (emitted c ts) ts xs

-- spec: perm.merged
def stage (c : Context) :=
  Stage.ofDecision (assign c) (fun ts => Align (Emits c ts) ts) (assigned c)

-- spec: perm.merged perm.tuple.parts
def call (c : Context) := (pipeline c).thenDo (stage c)

-- spec: perm.merged perm.tuple.parts fn.contract.find.choice
theorem checked (c : Context) (ns : List Need) (xs : List Argument) :
    (call c).check ns = .ok xs ↔
      ∃ ts, (∃ slots, Scans c.ordinary [] ns slots ∧ Align (Route c) slots ts) ∧
        Align (Emits c ts) ts xs := by
  rw [Stage.accepts]
  simp only [← selected,Stage.accepts]
  rfl

-- spec: perm.merged perm.tuple.parts
theorem in_order (h : (call c).check ns = .ok xs) : xs.map Prod.fst = ns := by
  obtain ⟨ts,selectedAll,ok⟩ := (checked ..).mp h
  rw [← order ((selected ..).mpr selectedAll)]
  symm
  apply preserves _ ok
  intro t x step
  cases step with
  | outside => rfl
  | inside _ r =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := r
    rfl

-- spec: perm.merged perm.tuple.parts
theorem entry_keys (h : (call c).check (requests i k t) = .ok xs) :
    xs.map (fun x => x.1.key) = PermissionParts.parts t := by
  rw [← (one_entry i k t).1,← in_order h,List.map_map]; rfl

end Reference.Validity.BorrowCall
