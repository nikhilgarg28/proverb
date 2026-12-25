-- Types that contain each other, in the form RFC 0108 gives snapshots, and
-- logic fns that call each other, reduced to recursion on fuel as one
-- measured logic fn is today.
structure Layout where
  size : Nat
  align : Nat
structure Ptr where addr : Nat
inductive Opt (A : Type) | none | some (a : A)
inductive L (A : Type) | nil | cons (a : A) (t : L A)
inductive Slot (T : Type) | uninit | init (v : T)
-- `Claim<K, I, G, i>`: no field's type uses the index `i`, or the state that
-- its seal is about, so neither is a parameter here
structure Seal (G : Type) where u : Unit
structure Claim (K I G : Type) where
  state : G
  sealed : Seal G
structure Heap where u : Unit
structure Full (T : Type) where value : T
structure Live (T : Type) where slots : L (Slot T)
structure LiveRun (T : Type) where
  claim : Claim Heap (Nat × Nat × Nat) (Live T)
-- `Spent<a, n>`: `fits` is about `n`, so `n` stays a parameter
structure Spent (n : Nat) where
  al : Nat
  power : ∃ k, al = 2 ^ k
  start : Nat
  sz : Nat
  cnt : Nat
  fits : sz * cnt = n
structure Receipt where
  issuer : Nat
  al : Nat
structure Box (T : Type) (ly : Layout) (id : Nat) where
  ptr : Ptr
  a : Nat
  «at» : ptr.addr = a
  cell : Claim Heap Nat (Full T)
  n : Nat
  sized : n = ly.size
  rest : Spent n
  carved : rest.sz = ly.size ∧ rest.cnt = 1
  ticket : Receipt
  «from» : ticket.issuer = id ∧ ticket.al = rest.al
structure Vec (T : Type) (ly : Layout) (id : Nat) where
  ptr : Ptr
  a : Nat
  «at» : ptr.addr = a
  len : Nat
  cap : Nat
  fits : len ≤ cap
  l : Nat
  counted : l = len
  c : Nat
  capped : c = cap
  spare : Nat
  split : c = l + spare
  run : LiveRun T
  n : Nat
  sized : n = c * ly.size
  rest : Spent n
  carved : rest.sz = ly.size ∧ rest.cnt = c
  aligned : ly.align ≤ rest.al
  ticket : Receipt
  «from» : ticket.issuer = id ∧ ticket.al = rest.al

opaque globalId : Nat

def exprL : Layout := ⟨24, 8⟩
def stmtL : Layout := ⟨16, 8⟩

-- enum Expr { Lit(u32), Add(Box<Expr>, Box<Expr>), Block(Vec<Stmt>, Box<Expr>) }
-- enum Stmt { Skip, Let(Box<Expr>), If(Box<Expr>, Option<Box<Stmt>>) }
mutual
inductive Expr
  | lit (n : Nat)
  | add (a b : Box Expr exprL globalId)
  | block (ss : Vec Stmt stmtL globalId) (e : Box Expr exprL globalId)
inductive Stmt
  | skip
  | lett (e : Box Expr exprL globalId)
  | ite (e : Box Expr exprL globalId) (s : Opt (Box Stmt stmtL globalId))
end
#print axioms Expr.rec

-- Case analysis with one motive and the type's own constructors only. It is a
-- definition by `Expr.rec`, so a `match` does not list the rest of the group.
#check @Expr.casesOn

-- a group with parameters: the same ones in each member
mutual
inductive GExpr (A : Type) (a : Layout)
  | lit (x : A)
  | run (s : Box (GStmt A a) stmtL globalId)
inductive GStmt (A : Type) (a : Layout)
  | skip
  | eval (e : Box (GExpr A a) exprL globalId)
end

-- Two measured logic fns that call each other. `f` and `g` are what the
-- compiler would write; nothing below uses Lean's own mutual recursion.
section
universe u v
variable {X : Type} {Y : Type} {R : X → Sort u} {S : Y → Sort v}
  (m : X → Nat) (n : Y → Nat)
  -- each body, given both recursions at arguments with a smaller measure
  (F : (x : X) → ((x' : X) → m x' < m x → R x') → ((y : Y) → n y < m x → S y) → R x)
  (G : (y : Y) → ((x : X) → m x < n y → R x) → ((y' : Y) → n y' < n y → S y') → S y)

-- one recursion on fuel, giving a pair
def fuel : (k : Nat) → PProd ((x : X) → m x < k → R x) ((y : Y) → n y < k → S y) :=
  fun k => Nat.rec
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun _ r =>
      ⟨fun x h => F x (fun x' l => r.1 x' (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h)))
                     (fun y l => r.2 y (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h))),
       fun y h => G y (fun x l => r.1 x (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h)))
                     (fun y' l => r.2 y' (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h)))⟩) k

def f (x : X) : R x := (fuel m n F G (m x + 1)).1 x (Nat.lt_succ_self _)
def g (y : Y) : S y := (fuel m n F G (n y + 1)).2 y (Nat.lt_succ_self _)

-- any two amounts of fuel that are enough agree
theorem irrel (k : Nat) : ∀ k',
    (∀ x h h', (fuel m n F G k).1 x h = (fuel m n F G k').1 x h') ∧
    (∀ y h h', (fuel m n F G k).2 y h = (fuel m n F G k').2 y h') := by
  induction k with
  | zero => intro k'; exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro k'
    cases k' with
    | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k' =>
      constructor
      · intro x h h'
        show F x _ _ = F x _ _
        congr 1
        · funext x' l; exact (ih k').1 _ _ _
        · funext y l; exact (ih k').2 _ _ _
      · intro y h h'
        show G y _ _ = G y _ _
        congr 1
        · funext x' l; exact (ih k').1 _ _ _
        · funext y l; exact (ih k').2 _ _ _

-- the equations that `unfold!` gives
theorem f_unfold (x : X) :
    f m n F G x = F x (fun x' _ => f m n F G x') (fun y _ => g m n F G y) := by
  show F x _ _ = F x _ _
  congr 1
  · funext x' l; exact (irrel m n F G _ _).1 _ _ _
  · funext y l; exact (irrel m n F G _ _).2 _ _ _
theorem g_unfold (y : Y) :
    g m n F G y = G y (fun x _ => f m n F G x) (fun y' _ => g m n F G y') := by
  show G y _ _ = G y _ _
  congr 1
  · funext x' l; exact (irrel m n F G _ _).1 _ _ _
  · funext y l; exact (irrel m n F G _ _).2 _ _ _
end
#print axioms f_unfold

-- It computes: `even` and `odd`, each by the other
def even : Nat → Bool := f id id
  (R := fun _ => Bool) (S := fun _ => Bool)
  (fun x _ s => if h : x = 0 then true else s (x - 1) (by show x - 1 < x; omega))
  (fun y r _ => if h : y = 0 then false else r (y - 1) (by show y - 1 < y; omega))
example : even 10 = true := by decide
example : even 7 = false := by decide

-- One size for each member, from the group's recursors, and what a reader
-- of a box needs to recurse from one member into the other
def Box.value {T s i} (b : Box T s i) : T := b.cell.state.value
def Box.size_by {T s i} (h : T → Nat) (b : Box T s i) : Nat :=
  1 + 1 + (1 + (1 + h b.value) + 1) + 1 + 1
theorem Box.smaller {T s i} (h : T → Nat) (b : Box T s i) : h b.value < b.size_by h := by
  simp only [Box.size_by]; omega
mutual
def GExpr.size {A a} : GExpr A a → Nat
  | .lit _ => 1
  | .run s => 1 + (1 + 1 + (1 + (1 + GStmt.size s.cell.state.value) + 1) + 1 + 1)
def GStmt.size {A a} : GStmt A a → Nat
  | .skip => 1
  | .eval e => 1 + (1 + 1 + (1 + (1 + GExpr.size e.cell.state.value) + 1) + 1 + 1)
end
theorem size_eq_run {A a} (s : Box (GStmt A a) stmtL globalId) :
    (GExpr.run s).size = 1 + s.size_by GStmt.size := by rw [GExpr.size]; rfl
example {A a} (s : Box (GStmt A a) stmtL globalId) : s.value.size < (GExpr.run s).size := by
  have := size_eq_run s; have := Box.smaller GStmt.size s; omega
#print axioms size_eq_run
