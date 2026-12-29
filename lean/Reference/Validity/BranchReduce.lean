import Reference.Validity.StrategySwap

/-! Select every if on the specified condition in the goal.
Continue inside the retained branch. A list match does not count as
an if even when it scrutinizes the same source term. -/
namespace Reference.Validity.BranchReduce
open StrategyTerm

-- spec: logic.strategy.steps
def takeSide (c : Source) (b : Bool) : Source → Source
  | .leaf x => .leaf x
  | .pair op l r => .pair op (takeSide c b l) (takeSide c b r)
  | .fork .matchList t x y => .fork .matchList (takeSide c b t) (takeSide c b x) (takeSide c b y)
  | .fork .ifThen d x y =>
    if d = c then
      if b then takeSide c b x else takeSide c b y
    else .fork .ifThen (takeSide c b d) (takeSide c b x) (takeSide c b y)

-- spec: logic.strategy.steps
inductive Reduced (c : Source) (b : Bool) : Source → Source → Prop where
  | leaf : Reduced c b (.leaf x) (.leaf x)
  | pair : Reduced c b l x → Reduced c b r y → Reduced c b (.pair op l r) (.pair op x y)
  | list : Reduced c b d e → Reduced c b x u → Reduced c b y v →
      Reduced c b (.fork .matchList d x y) (.fork .matchList e u v)
  | keep : d ≠ c → Reduced c b d e → Reduced c b x u → Reduced c b y v →
      Reduced c b (.fork .ifThen d x y) (.fork .ifThen e u v)
  | yes : b = true → Reduced c b x u → Reduced c b (.fork .ifThen c x y) u
  | no : b = false → Reduced c b y v → Reduced c b (.fork .ifThen c x y) v

-- spec: logic.strategy.steps
theorem reduced (c : Source) (b : Bool) (t u : Source) :
    takeSide c b t = u ↔ Reduced c b t u := by
  constructor
  · rintro rfl
    induction t with
    | leaf => exact .leaf
    | pair _ _ _ l r => exact .pair l r
    | fork k d x y hd hx hy =>
      cases k with
      | matchList => exact .list hd hx hy
      | ifThen =>
        rw [takeSide]
        split
        · subst d
          cases b with
          | true => exact .yes rfl hx
          | false => exact .no rfl hy
        · exact .keep ‹_› hd hx hy
  · intro h
    induction h with
    | leaf => rfl
    | pair _ _ l r => rw [takeSide,l,r]
    | list _ _ _ d x y => rw [takeSide,d,x,y]
    | keep ne _ _ _ d x y => rw [takeSide,ite_eq_right ne,d,x,y]
    | yes eq _ ih | no eq _ ih => subst b; simp [takeSide,ih]

-- spec: logic.strategy.steps
def stage (c : Source) (b : Bool) : Stage Source Source Empty :=
  ⟨Reduced c b,fun _ _ => False,fun t => .ok (takeSide c b t),
    fun t u => by simp only [Except.ok.injEq,reduced],fun _ e => nomatch e⟩

-- spec: logic.strategy.steps
structure Semantics extends StrategySwap.Meaning where
  trans : ∀ l m r, equal l m → equal m r → equal l r
  boolean : Source → Prop
  value : Source → Bool
  branch : ∀ c x y, boolean c → equal (.fork .ifThen c x y) (if value c then x else y)

-- spec: logic.strategy.steps
theorem preserves (m : Semantics) (c : Source) (typed : m.boolean c)
    (b : Bool) (known : m.value c = b) (t u : Source) (h : Reduced c b t u) : m.equal t u := by
  induction h with
  | leaf => exact m.refl _
  | pair _ _ x y => exact m.pair _ _ _ _ _ x y
  | list _ _ _ d x y | keep _ _ _ _ d x y => exact m.fork _ _ _ _ _ _ _ d x y
  | @yes x u y eq _ ih =>
    have e := m.branch c x y typed
    rw [known,eq] at e
    exact m.trans _ x _ e ih
  | @no y v x eq _ ih =>
    have e := m.branch c x y typed
    rw [known,eq] at e
    exact m.trans _ y _ e ih

-- spec: logic.strategy.steps
theorem truth (m : Semantics) (c : Source) (typed : m.boolean c) (t : Source) :
    m.holds (takeSide c (m.value c) t) ↔ m.holds t :=
  (m.proposition _ _ (preserves m c typed _ rfl _ _ ((reduced ..).mp rfl))).symm

end Reference.Validity.BranchReduce
