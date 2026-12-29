import Reference.Validity.Stage

/-! RFC 0070. Input after resolving the names of the declaration.
Proof references here are specifically references to operands of this
condition. Ordinary ambient names and witnesses are resolved separately.
The shape of an operand retains the regions relevant to self-reference.
Each region contains the resolved declaration IDs mentioned anywhere in
that region, including implicit arguments and types. -/
namespace Reference.Validity.ArmParts

-- Use Nat's direct equality proof. The alternative via ordering uses choice.
attribute [local instance high] instLawfulBEq

-- spec: logic.prop.decl.recursive
inductive Position where
  | negation | disjunction | equivalence | existential | branch | cases
  | premise | grouped | argument | comparison | identity | localBinding
  | witness | ownArgument | type | conjunction
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.recursive
inductive Shape where
  | atom (atSite : Position) (mentions : List Nat)
  | call (head : Nat) (args : List Nat)
  | all (domain : List Nat) (rest : Shape)
  | arrow (left : List Nat) (right : Shape)
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.recursive
def mentions : Shape → List Nat
  | .atom _ ids => ids
  | .call x args => x :: args
  | .all ids s | .arrow ids s => ids ++ mentions s

-- spec: logic.prop.decl.parts
structure Expr where
  key : Nat
  uses : List Nat
  shape : Shape
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.parts
structure Part where
  binder : Option Nat
  term : Expr
  deriving DecidableEq, Repr

/-- Only the ungrouped, outer chain of the final expression is exposed.
A comparison chain, a named operand and a parenthesized subexpression
each carry a single resolved proposition. -/
-- spec: logic.prop.decl.parts
inductive Condition where
  | both (left right : Condition)
  | plain (term : Expr)
  | named (name : Nat) (term : Expr)
  | grouped (term : Expr)
  | comparison (term : Expr)
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.parts logic.prop.decl.recursive
def inside (pos : Position) (e : Expr) : Expr :=
  { e with shape := .atom pos (mentions e.shape) }

-- spec: logic.prop.decl.parts
def flatten : Condition → List Part
  | .both l r => flatten l ++ flatten r
  | .plain e => [⟨none,e⟩]
  | .named n e => [⟨some n,e⟩]
  | .grouped e => [⟨none,inside .grouped e⟩]
  | .comparison e => [⟨none,inside .comparison e⟩]

-- spec: logic.prop.decl.parts
inductive Parts : Condition → List Part → Prop where
  | both : Parts l xs → Parts r ys → Parts (.both l r) (xs ++ ys)
  | plain : Parts (.plain e) [⟨none,e⟩]
  | named : Parts (.named n e) [⟨some n,e⟩]
  | grouped : Parts (.grouped e) [⟨none,inside .grouped e⟩]
  | comparison : Parts (.comparison e) [⟨none,inside .comparison e⟩]

-- spec: logic.prop.decl.parts
theorem operands (c : Condition) (ps : List Part) : flatten c = ps ↔ Parts c ps := by
  constructor
  · rintro rfl
    induction c with
    | both _ _ i j => exact .both i j
    | _ => constructor
  · intro h
    induction h <;> simp_all [flatten]

-- spec: logic.prop.decl.parts
theorem associative (x y z : Condition) :
    flatten (.both x (.both y z)) = flatten (.both (.both x y) z) := by
  simp [flatten]

-- spec: logic.prop.decl.parts
theorem nonempty (c : Condition) : flatten c ≠ [] := by
  induction c <;> simp_all [flatten]

/-- The local expression judgment sees the proofs of exactly the
preceding parts, including anonymous facts. Explicit uses additionally
require a preceding binder. -/
-- spec: logic.prop.decl.parts
abbrev Check := List Part → Expr → Bool

-- spec: logic.prop.decl.parts
def InScope (check : Check) (prior : List Part) (p : Part) :=
  (∀ n ∈ p.term.uses, ∃ q ∈ prior, q.binder = some n) ∧ check prior p.term = true

-- spec: logic.prop.decl.parts
def Ordered (check : Check) (prior ps : List Part) :=
  ∀ before p after, ps = before ++ p :: after → InScope check (prior ++ before) p

-- spec: logic.prop.decl.parts
def scan (check : Check) (prior : List Part) : List Part → Bool
  | [] => true
  | p :: ps =>
    (p.term.uses.all fun n => prior.any fun q => q.binder == some n) &&
    check prior p.term && scan check (prior ++ [p]) ps

-- spec: logic.prop.decl.parts
theorem scope (check : Check) (prior ps : List Part) :
    scan check prior ps = true ↔ Ordered check prior ps := by
  induction ps generalizing prior with
  | nil => simp [scan,Ordered]
  | cons p ps ih =>
    simp only [scan,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨hp,hps⟩ (_|⟨q,qs⟩) a b eq
      · simp at eq
        simpa [eq.1,InScope] using hp
      · simp at eq
        simpa [← eq.1] using hps qs a b eq.2
    · intro h
      exact ⟨by simpa [InScope] using h [] p ps rfl,fun xs q ys eq => by
        simpa using h (p :: xs) q ys (by simp [eq])⟩

-- spec: logic.prop.decl.parts
def declare (check : Check) (c : Condition) : Except Unit (List Part) :=
  if scan check [] (flatten c) then .ok (flatten c) else .error ()

-- spec: logic.prop.decl.parts
theorem declared (check : Check) (c : Condition) (ps : List Part) :
    declare check c = .ok ps ↔ Parts c ps ∧ Ordered check [] ps := by
  rw [← operands,← scope,declare]
  split
  · rename_i good
    exact ⟨fun eq => ⟨Except.ok.inj eq,by rw [← Except.ok.inj eq]; exact good⟩,
           fun h => congrArg _ h.1⟩
  · rename_i no
    exact ⟨fun h => (nomatch h),fun ⟨eq,yes⟩ => (no (eq.symm ▸ yes)).elim⟩

-- spec: logic.prop.decl.parts
theorem bad_scope (check : Check) (c : Condition) :
    declare check c = .error () ↔ ¬ Ordered check [] (flatten c) := by
  rw [← scope,declare]
  split <;> simp_all

-- spec: logic.prop.decl.parts
def stage (check : Check) : Stage Condition (List Part) Unit :=
  ⟨fun c ps => Parts c ps ∧ Ordered check [] ps,fun c _ => ¬ Ordered check [] (flatten c),
   declare check,declared check,fun c _ => bad_scope check c⟩

end Reference.Validity.ArmParts
