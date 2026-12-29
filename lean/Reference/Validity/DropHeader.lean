import Reference.Validity.DropBound

/-! Header comparison after resolution, alpha-renaming and checking the
individual bounds. Other requirements retain their normalized identities,
including all projection equalities except the allowed Gives = ().
Type slots are numbered in declaration order. -/
namespace Reference.Validity.DropHeader
open DropBound

-- spec: values.drop.param core.check.drop-def
inductive Atom where
  | needs (type : Nat)
  | needsMut (type : Nat)
  | other (bound : Nat)
  deriving DecidableEq

-- spec: values.drop.param core.check.drop-def
structure Parameter where
  base : Bound
  fixed : List Atom

-- spec: values.drop.param core.check.drop-def
inductive Change : Bound → Bound → Prop where
  | same : Change b b
  | add : Change ⟨true,.unrestricted⟩ ⟨true,.method⟩
  | unit : Change ⟨true,r⟩ ⟨true,.unitResult⟩

-- spec: values.drop.param core.check.drop-def
def permits (p q : Bound) :=
  decide (p = q) || (p.marked && q.marked &&
    (decide (q.extra = .unitResult) ||
      (decide (p.extra = .unrestricted) && decide (q.extra = .method))))

-- spec: values.drop.param core.check.drop-def
theorem permitted (p q : Bound) : permits p q = true ↔ Change p q := by
  simp only [permits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨⟨hp,hq⟩,u | ⟨a,b⟩⟩)
    · exact .same
    · cases p; cases q; simp only at hp hq u; subst_vars; exact .unit
    · cases p; cases q; simp only at hp hq a b; subst_vars; exact .add
  · intro h
    cases h with
    | same => exact .inl rfl
    | add => exact .inr ⟨⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
    | unit => exact .inr ⟨⟨rfl,rfl⟩,.inl rfl⟩

-- spec: values.drop.param core.check.drop-def
theorem inherited (legal : Change p q) (ok : Admits q a) : Admits p a := by
  cases legal with
  | same => exact ok
  | add => exact unrestricted _
  | @unit r =>
    obtain ⟨c,rfl,h⟩ := (gives _).mp ok
    cases r with
    | unrestricted => exact unrestricted _
    | method => exact (bounded _).mpr ⟨_,rfl⟩
    | unitResult => exact (gives _).mpr ⟨_,rfl,h⟩

-- spec: values.drop.param core.check.drop-def
def Retains (p q : Parameter) :=
  Change p.base q.base ∧ ∀ x, x ∈ p.fixed ↔ x ∈ q.fixed

-- spec: values.drop.param core.check.drop-def
def includes (xs ys : List Atom) :=
  xs.all (fun x => ys.any (fun y => decide (y = x)))

-- spec: values.drop.param core.check.drop-def
def compareParam (p q : Parameter) :=
  permits p.base q.base && (includes p.fixed q.fixed && includes q.fixed p.fixed)

-- spec: values.drop.param core.check.drop-def
theorem retained (p q : Parameter) : compareParam p q = true ↔ Retains p q := by
  simp only [compareParam,includes,Bool.and_eq_true,permitted,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq,exists_eq_right,Retains]
  exact and_congr_right fun _ =>
    ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

variable {A B : Type}

-- spec: values.drop.param core.check.drop-def
inductive Aligned (rel : A → B → Prop) : List A → List B → Prop where
  | nil : Aligned rel [] []
  | cons : rel a b → Aligned rel as bs → Aligned rel (a :: as) (b :: bs)

-- spec: values.drop.param core.check.drop-def
def matchesAll (test : A → B → Bool) : List A → List B → Bool
  | [],[] => true
  | a :: as,b :: bs => test a b && matchesAll test as bs
  | _,_ => false

-- spec: values.drop.param core.check.drop-def
theorem aligned {test : A → B → Bool} {rel : A → B → Prop}
    (exactly : ∀ a b, test a b = true ↔ rel a b) (xs : List A) (ys : List B) :
    matchesAll test xs ys = true ↔ Aligned rel xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons =>
      rw [matchesAll,Bool.and_eq_true,exactly,ih]
      exact ⟨fun h => .cons h.1 h.2,by intro h; cases h; exact ⟨by assumption,by assumption⟩⟩

-- spec: values.drop.param core.check.drop-def
inductive Argument where
  | slot (i : Nat)
  | concrete (type : Nat)
  deriving DecidableEq

-- spec: core.check.drop-def
inductive Receiver where
  | shared | mutable | owned | absent
  deriving DecidableEq

-- spec: values.drop.param core.check.drop-def
structure Input where
  declared : List Parameter
  binders : List Parameter
  head : List Argument
  receiver : Receiver

-- spec: values.drop.param core.check.drop-def
structure Body where
  binders : List Parameter
  receiver : Receiver

-- spec: values.drop.param core.check.drop-def
def Valid (i : Input) (o : Body) :=
  i.head = (List.range i.declared.length).map Argument.slot ∧
  Aligned Retains i.declared i.binders ∧ i.receiver = .mutable ∧
  o = ⟨i.binders,.owned⟩

-- spec: values.drop.param core.check.drop-def
def check (i : Input) : Except Unit Body :=
  if decide (i.receiver = .mutable) && (matchesAll compareParam i.declared i.binders &&
      decide (i.head = (List.range i.declared.length).map Argument.slot)) then
    .ok ⟨i.binders,.owned⟩
  else .error ()

-- spec: values.drop.param core.check.drop-def
theorem checked (i : Input) (o : Body) : check i = .ok o ↔ Valid i o := by
  unfold check Valid
  split <;> rename_i h <;> simp only [Bool.and_eq_true,decide_eq_true_eq,aligned retained] at h
  · exact ⟨fun e => ⟨h.2.2,h.2.1,h.1,(Except.ok.inj e).symm⟩,fun e => congrArg Except.ok e.2.2.2.symm⟩
  ·
    exact iff_of_false (by intro e; cases e) (fun e => h ⟨e.2.2.1,e.2.1,e.1⟩)

-- spec: values.drop.param core.check.drop-def
def stage : Stage Input Body Unit :=
  Stage.ofDecision check Valid checked

-- spec: values.drop.param core.check.drop-def
theorem fixed (legal : Retains p q) (n : Nat) :
    (Atom.needs n ∈ q.fixed ↔ Atom.needs n ∈ p.fixed) ∧
    (Atom.needsMut n ∈ q.fixed ↔ Atom.needsMut n ∈ p.fixed) ∧
    (Atom.other n ∈ q.fixed ↔ Atom.other n ∈ p.fixed) :=
  ⟨(legal.2 _).symm,(legal.2 _).symm,(legal.2 _).symm⟩

end Reference.Validity.DropHeader
