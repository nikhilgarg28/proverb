import Reference.Validity.OverrideContract
import Reference.Validity.Traversal

/-! The resolver supplies distinct binder identities in declaration
order, on each side independently. Local names of the surrounding
scope and names of the method have disjoint images. A projection's
application tree carries the trait, receiver and all indices. Lookup
uses the already selected evidence at that exact application. -/
namespace Reference.Validity.ContractAlign
open EquationPattern

-- spec: gen.trait.contract
inductive Term where
  | rigid (a : Atom)
  | bound (name : Nat)
  | self
  | projection (member : Nat) (application : Term)
  | app (f x : Term)

-- spec: gen.trait.contract
structure Context where
  selfType : Expr
  project : Nat → Expr → Option Expr

-- spec: gen.trait.contract
def external : Atom → Atom
  | .localId n => .localId (2*n+1)
  | a => a

-- spec: gen.trait.contract
def protect : Expr → Expr
  | .leaf a => .leaf (external a)
  | .app f x => .app (protect f) (protect x)

-- spec: gen.trait.contract
def localAt (i : Nat) := Expr.leaf (.localId (2*i))

-- spec: gen.trait.contract
theorem separated (x : Expr) (i : Nat) : protect x ≠ localAt i := by
  cases x with
  | app => simp [protect,localAt]
  | leaf a => cases a <;> simp [protect,external,localAt] <;> omega

-- spec: gen.trait.contract
theorem distinct (i j : Nat) : localAt i = localAt j ↔ i = j := by
  constructor
  · intro eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa only
      [localAt,Expr.leaf.injEq,Atom.localId.injEq] using eq)
  · rintro rfl; rfl

-- spec: gen.trait.contract
def need {A : Type} : Option A → Except Unit A
  | some v => .ok v
  | none => .error ()

-- spec: gen.trait.contract
theorem needed {A : Type} (o : Option A) (x : A) :
    need o = .ok x ↔ o = some x := by cases o <;> simp [need]

-- spec: gen.trait.contract
def locate (names : List Nat) (n : Nat) : Except Unit Expr :=
  localAt <$> need (names.idxOf? n)

-- spec: gen.trait.contract
inductive At : List Nat → Nat → Nat → Prop where
  | first : At (x :: xs) x 0
  | next : x ≠ n → At xs n i → At (x :: xs) n (i+1)

-- spec: gen.trait.contract
theorem position (ns : List Nat) (n i : Nat) : ns.idxOf? n = some i ↔ At ns n i := by
  letI : LawfulBEq Nat := instLawfulBEq
  constructor
  · induction ns generalizing i with
    | nil => intro h; contradiction
    | cons x xs ih =>
      simp only [List.idxOf?_cons,beq_iff_eq]
      split
      · next eq => subst x; rintro h; cases h; exact .first
      · next ne =>
        intro h
        obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .next ne (ih _ ok)
  · intro h
    induction h with
    | first => simp only [List.idxOf?_cons,beq_iff_eq,ite_true]
    | next ne _ ih => simp only [List.idxOf?_cons,beq_iff_eq,ite_eq_right ne,ih]; rfl

-- spec: gen.trait.contract
theorem at_name {ns : List Nat} {n i : Nat} (h : At ns n i) : ns[i]? = some n := by
  induction h with
  | first => rfl
  | next _ _ ih => exact ih

-- spec: gen.trait.contract
theorem located (names : List Nat) (n : Nat) (e : Expr) :
    locate names n = .ok e ↔ ∃ i, At names n i ∧ localAt i = e := by
  simp only [locate,map_ok,needed,position]

-- spec: gen.trait.contract
def lower (c : Context) (ns : List Nat) : Term → Except Unit Expr
  | .rigid a => .ok (.leaf (external a))
  | .bound n => locate ns n
  | .self => .ok (protect c.selfType)
  | .projection i t => lower c ns t >>= fun arg => need (c.project i arg)
  | .app f x => lower c ns f >>= fun a => Expr.app a <$> lower c ns x

-- spec: gen.trait.contract
inductive Aligned (c : Context) (ns : List Nat) : Term → Expr → Prop where
  | rigid : Aligned c ns (.rigid a) (.leaf (external a))
  | bound : At ns n i → Aligned c ns (.bound n) (localAt i)
  | self : Aligned c ns .self (protect c.selfType)
  | projection : Aligned c ns t arg → c.project i arg = some e →
      Aligned c ns (.projection i t) e
  | app : Aligned c ns f a → Aligned c ns x b → Aligned c ns (.app f x) (.app a b)

-- spec: gen.trait.contract
theorem aligned (c : Context) (ns : List Nat) (t : Term) (e : Expr) :
    lower c ns t = .ok e ↔ Aligned c ns t e := by
  constructor
  · induction t generalizing e with
    | rigid | self => intro h; cases h; constructor
    | bound n =>
      intro h
      obtain ⟨_,eq,rfl⟩ := (located ..).mp h
      exact .bound eq
    | projection i t ih =>
      rw [lower,bind_ok]
      rintro ⟨arg,h,a⟩
      exact .projection (ih _ h) ((needed ..).mp a)
    | app f x ih jh =>
      simp only [lower,bind_ok,map_ok]
      rintro ⟨_,h,_,a,rfl⟩; exact .app (ih _ h) (jh _ a)
  · intro h
    induction h with
    | rigid | self => rfl
    | bound eq => exact (located ..).mpr ⟨_,eq,rfl⟩
    | projection _ eq ih => rw [lower,ih]; exact (needed ..).mpr eq
    | app _ _ ih jh => rw [lower,ih,jh]; rfl

-- spec: gen.trait.contract
def stage (c : Context) (ns : List Nat) : Stage Term Expr Unit :=
  Stage.ofDecision (lower c ns) (Aligned c ns) (aligned c ns)

end Reference.Validity.ContractAlign
