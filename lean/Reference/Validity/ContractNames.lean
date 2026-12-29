import Reference.Validity.ContractAlign

/-! A renaming may change the identities used for a signature's
binders. It must not affect a free local, a selected implementation
or two occurrences of the same binder differently. -/
namespace Reference.Validity.ContractNames
open ContractAlign EquationPattern

-- spec: gen.trait.contract
def rename (f : Nat → Nat) : Term → Term
  | .bound k => .bound (f k)
  | .self => .self
  | .rigid a => .rigid a
  | .projection i a => .projection i (rename f a)
  | .app a b => .app (rename f a) (rename f b)

-- spec: gen.trait.contract
def Faithful (f : Nat → Nat) := ∀ a b, f a = f b → a = b

-- spec: gen.trait.contract
theorem index (f : Nat → Nat) (ok : Faithful f) (ns : List Nat) (n : Nat) :
    (ns.map f).idxOf? (f n) = ns.idxOf? n := by
  letI : LawfulBEq Nat := instLawfulBEq
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    have same : f a = f n ↔ a = n := ⟨ok _ _,congrArg f⟩
    simp only [List.map_cons,List.idxOf?_cons,beq_iff_eq,same,ih]

-- spec: gen.trait.contract
theorem consistent (c : Context) (ns : List Nat) (t : Term) (f : Nat → Nat) (ok : Faithful f) :
    lower c (ns.map f) (rename f t) = lower c ns t := by
  induction t with
  | rigid | self => rfl
  | bound n => simp only [lower,rename,locate,index f ok]
  | projection _ _ ih => simp only [lower,rename,ih]
  | app _ _ ih jh => simp only [lower,rename,ih,jh]

-- spec: gen.trait.contract
theorem different (ns : List Nat) (a b : Nat) (x : Expr)
    (p : locate ns a = .ok x) (q : locate ns b = .ok x) : a = b := by
  obtain ⟨i,first,rfl⟩ := (located ..).mp p
  obtain ⟨j,second,same⟩ := (located ..).mp q
  cases (distinct ..).mp same
  exact Option.some.inj ((at_name first).symm.trans (at_name second))

-- spec: gen.trait.contract
theorem missing (c : Context) (ns : List Nat) (i : Nat) (t : Term) (arg : Expr)
    (input : Aligned c ns t arg) (absent : c.project i arg = none) :
    lower c ns (.projection i t) = .error () := by
  rw [lower,(aligned ..).mpr input]
  change need (c.project i arg) = _
  rw [absent]; rfl

-- spec: gen.trait.contract
theorem rigid (c : Context) (ns : List Nat) (a : Atom) (n : Nat) (x : Expr)
    (left : lower c ns (.bound n) = .ok x) :
    lower c ns (.rigid a) ≠ .ok x := by
  obtain ⟨i,_,rfl⟩ := (located ..).mp left
  exact fun eq => separated (.leaf a) i (Except.ok.inj eq)

end Reference.Validity.ContractNames
