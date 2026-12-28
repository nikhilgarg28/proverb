import Reference.Validity.Stage

/-! The input is the result of evaluation in the current context.
Local IDs identify either variables or named facts. Anonymous implication
binders occupy a level but do not shadow any variable. Unlisted forms
carry an opaque identity for their normalized syntax. -/
namespace Reference.Validity.StrategyTerm

-- spec: logic.strategy.term
inductive Symbol where
  | fn (key : Nat)
  | constructor (key : Nat)
  | type (key : Nat)
  deriving DecidableEq

-- spec: logic.strategy.term
inductive Leaf where
  | ref (id : Nat)
  | number (n : Int)
  | name (s : Symbol)
  | other (key : Nat)
  deriving DecidableEq

-- spec: logic.strategy.term
inductive Op (B : Type) where
  | call | same | both | bind (binder : B)
  deriving DecidableEq

-- spec: logic.strategy.term
inductive Fork where
  | ifThen | matchList
  deriving DecidableEq

-- spec: logic.strategy.term
inductive Tree (A B : Type) where
  | leaf (a : A)
  | pair (op : Op B) (left right : Tree A B)
  | fork (kind : Fork) (test yes no : Tree A B)
  deriving DecidableEq

-- spec: logic.strategy.term
inductive Visible where
  | free (a : Leaf)
  | bound (index : Nat)
  deriving DecidableEq

-- spec: logic.strategy.term
abbrev Source := Tree Leaf (Option Nat)
-- spec: logic.strategy.term
abbrev Term := Tree Visible Unit
-- spec: logic.strategy.term
abbrev Scope := List (Option Nat)

-- spec: logic.strategy.term
def index (x : Nat) : Scope → Option Nat
  | [] => none
  | y :: ys => if y = some x then some 0 else (index x ys).map Nat.succ

-- spec: logic.strategy.term
inductive Index (x : Nat) : Scope → Option Nat → Prop where
  | free : Index x [] none
  | nearest : Index x (some x :: ys) (some 0)
  | outer : y ≠ some x → Index x ys i → Index x (y :: ys) (i.map Nat.succ)

-- spec: logic.strategy.term
theorem indexed (x : Nat) (s : Scope) (i : Option Nat) : index x s = i ↔ Index x s i := by
  constructor
  · rintro rfl
    induction s with
    | nil => exact .free
    | cons y ys ih =>
      rw [index]
      split
      · subst y; exact .nearest
      · exact .outer ‹_› ih
  · intro h
    induction h with
    | free => rfl
    | nearest => simp [index]
    | outer h _ ih => simp [index,h,ih]

-- spec: logic.strategy.term
def expose (s : Scope) : Leaf → Visible
  | .ref x => match index x s with
    | some i => .bound i
    | none => .free (.ref x)
  | a => .free a

-- spec: logic.strategy.term
def describe (s : Scope) : Source → Term
  | .leaf a => .leaf (expose s a)
  | .pair (.bind b) a p => .pair (.bind ()) (describe s a) (describe (b :: s) p)
  | .pair .call f x => .pair .call (describe s f) (describe s x)
  | .pair .same a b => .pair .same (describe s a) (describe s b)
  | .pair .both p q => .pair .both (describe s p) (describe s q)
  | .fork k c a b => .fork k (describe s c) (describe s a) (describe s b)

-- spec: logic.strategy.term
inductive Describes : Scope → Source → Term → Prop where
  | localId : Index x s none → Describes s (.leaf (.ref x)) (.leaf (.free (.ref x)))
  | bound : Index x s (some i) → Describes s (.leaf (.ref x)) (.leaf (.bound i))
  | numeral : Describes s (.leaf (.number n)) (.leaf (.free (.number n)))
  | symbol : Describes s (.leaf (.name f)) (.leaf (.free (.name f)))
  | hidden : Describes s (.leaf (.other k)) (.leaf (.free (.other k)))
  | call : Describes s f g → Describes s x y → Describes s (.pair .call f x) (.pair .call g y)
  | identity : Describes s a c → Describes s b d → Describes s (.pair .same a b) (.pair .same c d)
  | both : Describes s a c → Describes s b d → Describes s (.pair .both a b) (.pair .both c d)
  | forallTerm : Describes s a c → Describes (x :: s) b d →
      Describes s (.pair (.bind x) a b) (.pair (.bind ()) c d)
  | conditional : Describes s a d → Describes s b e → Describes s c f →
      Describes s (.fork k a b c) (.fork k d e f)

-- spec: logic.strategy.term
theorem described (s : Scope) (t : Source) (v : Term) :
    describe s t = v ↔ Describes s t v := by
  constructor
  · rintro rfl
    induction t generalizing s with
    | leaf l =>
      cases l with
      | ref x =>
        simp only [describe,expose]
        split
        · exact .bound ((indexed ..).mp ‹_›)
        · exact .localId ((indexed ..).mp ‹_›)
      | name => exact .symbol
      | number => exact .numeral
      | other => exact .hidden
    | pair op _ _ l r =>
      cases op with
      | call => exact .call (l _) (r _)
      | same => exact .identity (l _) (r _)
      | both => exact .both (l _) (r _)
      | bind => exact .forallTerm (l _) (r _)
    | fork _ _ _ _ c a b => exact .conditional (c _) (a _) (b _)
  · intro h
    induction h with
    | localId i | bound i => simp [describe,expose,(indexed ..).mpr i]
    | _ => simp_all only [describe,expose]

-- spec: logic.strategy.term
def stage (s : Scope) : Stage Source Term Empty :=
  ⟨Describes s,fun _ _ => False,fun t => .ok (describe s t),
    fun t v => by simp only [Except.ok.injEq,described],fun _ e => nomatch e⟩

-- spec: logic.strategy.term
def same (a b : Term) := decide (a = b)

-- spec: logic.strategy.term
theorem alike (s r : Scope) (a b : Source) :
    same (describe s a) (describe r b) = true ↔ ∃ v, Describes s a v ∧ Describes r b v := by
  simp [same,← described,eq_comm]

-- spec: logic.strategy.term
theorem curried (s : Scope) (f a b : Source) :
    describe s (.pair .call (.pair .call f a) b) =
      .pair .call (.pair .call (describe s f) (describe s a)) (describe s b) := rfl

-- spec: logic.strategy.term
theorem free_iff (s : Scope) (x : Nat) : index x s = none ↔ some x ∉ s := by
  induction s with
  | nil => simp [index]
  | cons y ys ih =>
    by_cases h : y = some x
    · simp [index,h]
    · simp [index,h,ih,Ne.symm h]

-- spec: logic.strategy.term
theorem distance (x : Nat) (s : Scope) (i : Nat) :
    index x s = some i ↔ ∃ pre post : Scope, s = pre ++ some x :: post ∧
      some x ∉ pre ∧ pre.length = i := by
  induction s generalizing i with
  | nil => simp [index]
  | cons y ys ih =>
    constructor
    · rw [index]
      split
      · rename_i hit
        rintro h
        exact ⟨[],ys,by rw [hit]; rfl,by simp,Option.some.inj h⟩
      · rename_i ne
        intro h
        obtain ⟨j,eq,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨pre,post,rfl,fresh,rfl⟩ := (ih j).mp eq
        exact ⟨y :: pre,post,rfl,by simp [Ne.symm ne,fresh],rfl⟩
    · rintro ⟨pre,post,eq,fresh,rfl⟩
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        simp [index]
      | cons z pre =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have ne : y ≠ some x := fun e => fresh (by simp [e])
        have tail := (ih pre.length).mpr ⟨pre,post,rfl,fun h => fresh (.tail _ h),rfl⟩
        rw [index,ite_eq_right ne,tail]; rfl

-- spec: logic.strategy.term
theorem implication (x : Nat) (s : Scope) (i : Nat) (h : Index x s (some i)) (p : Source) :
    describe s (.pair (.bind none) p (.leaf (.ref x))) =
      .pair (.bind ()) (describe s p) (.leaf (.bound (i + 1))) :=
  (described ..).mpr (.forallTerm ((described ..).mp rfl) (.bound (.outer (by intro bad; contradiction) h)))

end Reference.Validity.StrategyTerm
