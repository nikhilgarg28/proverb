import Reference.Validity.BorrowSequence

/-! Source selection is per part. Commit to the newest eligible
mutable Merged owner only when ordinary lookup missed. Whether a
single side of that owner covers the group is a later judgment. -/
namespace Reference.Validity.BorrowSource
open BorrowSearch BorrowParts BorrowSequence

-- spec: perm.merged
structure Context where
  ordinary : Shelf
  recent : List Nat
  sides : Nat → List Shelf

-- spec: perm.merged
inductive Origin where
  | outside (place : Nat)
  | inside (owner : Nat)
  deriving DecidableEq

-- spec: perm.merged
abbrev Ticket := Need × Origin

-- spec: perm.merged
def Offers (s : Shelf) (n : Need) :=
  ∃ x ∈ s.recent, FitsPart s [] n x

-- spec: perm.merged
theorem offers (s : Shelf) (n : Need) :
    (pick s [] n).isSome = true ↔ Offers s n := by
  cases h : pick s [] n with
  | some p =>
    obtain ⟨⟨x,m,_,ty,free⟩,_⟩ := taken_part ((picked ..).mp h)
    exact iff_of_true rfl ⟨x,m,ty,free,by simp⟩
  | none =>
    constructor
    · intro ok; cases ok
    · rintro ⟨x,m,ok⟩
      exact False.elim ((missing ..).mp h _ m ok)

-- spec: perm.merged
def Has (c : Context) (n : Need) (m : Nat) :=
  ∃ side ∈ c.sides m, Offers side n

-- spec: perm.merged
def eligible (c : Context) (n : Need) (m : Nat) :=
  (c.sides m).any fun s => (pick s [] n).isSome

-- spec: perm.merged
theorem has_side (c : Context) (n : Need) (m : Nat) :
    eligible c n m = true ↔ Has c n m := by
  simp only [eligible,List.any_eq_true,offers,Has]

-- spec: perm.merged
inductive Newest (c : Context) (n : Need) : List Nat → Nat → Prop where
  | here : Has c n m → Newest c n (m :: ms) m
  | next : ¬ Has c n k → Newest c n ms m → Newest c n (k :: ms) m

-- spec: perm.merged
theorem newest (c : Context) (n : Need) (ms : List Nat) (m : Nat) :
    ms.find? (eligible c n) = some m ↔ Newest c n ms m := by
  constructor
  · induction ms with
    | nil => intro h; cases h
    | cons k ms ih =>
      rw [List.find?_cons]
      split
      · intro h; cases h; exact .here ((has_side ..).mp (by assumption))
      · exact fun h => .next (mt (has_side ..).mpr (by simp_all)) (ih h)
  · intro h
    induction h with
    | here ok => simp [(has_side ..).mpr ok]
    | next no _ ih => simp [has_side,no,ih]

-- spec: perm.merged
inductive Route (c : Context) : Slot → Ticket → Prop where
  | ordinary : Route c (n,some p) (n,.outside p)
  | owner : Newest c n c.recent m → Route c (n,none) (n,.inside m)

-- spec: perm.merged
def route (c : Context) : Slot → Except Unit Ticket
  | (n,some p) => .ok (n,.outside p)
  | (n,none) =>
    match c.recent.find? (eligible c n) with
    | none => .error ()
    | some m => .ok (n,.inside m)

-- spec: perm.merged
theorem routed (c : Context) (x : Slot) (y : Ticket) :
    route c x = .ok y ↔ Route c x y := by
  constructor
  · rcases x with ⟨n,_|p⟩
    · rw [route]
      cases h : c.recent.find? (eligible c n) <;> intro e <;> cases e
      exact .owner ((newest ..).mp h)
    · intro h; cases h; exact .ordinary
  · intro h
    cases h with
    | ordinary => rfl
    | owner ok => rw [route,(newest ..).mpr ok]

-- spec: perm.merged
inductive Align (P : A → B → Prop) : List A → List B → Prop where
  | nil : Align P [] []
  | cons : P x y → Align P xs ys → Align P (x :: xs) (y :: ys)

-- spec: perm.merged
theorem aligned {f : A → Except Unit B} {P : A → B → Prop}
    (ok : ∀ x y, f x = .ok y ↔ P x y) (xs : List A) (ys : List B) :
    xs.mapM f = .ok ys ↔ Align P xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil => intro h; cases h; exact .nil
    | cons x xs ih =>
      rw [List.mapM_cons]
      cases h : f x with
      | error => intro e; cases e
      | ok b =>
        cases t : xs.mapM f <;> intro e <;> cases e
        exact .cons ((ok ..).mp h) (ih _ t)
  · intro h
    induction h with
    | nil => rfl
    | cons one _ ih => rw [List.mapM_cons,(ok ..).mpr one,ih]; rfl

-- spec: perm.merged
theorem preserves {f : A → C} {g : B → C} {P : A → B → Prop}
    (same : ∀ {x y}, P x y → f x = g y) (ok : Align P xs ys) :
    xs.map f = ys.map g := by
  induction ok with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,ih,same h]

-- spec: perm.merged
def stage (c : Context) :=
  Stage.ofDecision (fun xs => xs.mapM (route c)) (Align (Route c)) (aligned (routed c))

-- spec: perm.merged
def pipeline (c : Context) := (BorrowSequence.stage c.ordinary []).thenDo (stage c)

-- spec: perm.merged perm.tuple.parts
theorem selected (c : Context) (ns : List Need) (ts : List Ticket) :
    (pipeline c).check ns = .ok ts ↔
      ∃ slots, Scans c.ordinary [] ns slots ∧ Align (Route c) slots ts :=
  Stage.accepts ..

-- spec: perm.merged perm.tuple.parts
theorem order (h : (pipeline c).check ns = .ok ts) : ts.map Prod.fst = ns := by
  obtain ⟨slots,scan,ok⟩ := (selected ..).mp h
  have eq : slots.map Prod.fst = ts.map Prod.fst :=
    preserves (by intro x y r; cases r <;> rfl) ok
  exact eq.symm.trans (ordered scan)

end Reference.Validity.BorrowSource
