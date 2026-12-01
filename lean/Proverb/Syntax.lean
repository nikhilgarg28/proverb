/-
The core calculus of chapter 13: syntax of a first fragment.

Fragment: monomorphic; places are a local or one field of a local;
logical terms are uninterpreted; propositions are not modelled, so no
proof obligation is generated. See LOG.md for each restriction.
-/
namespace Proverb

inductive Mode where
  | val | shr | mut
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Logical terms. The kernel judgement is not modelled: terms are compared
syntactically. -/
inductive Term where
  | var (x : String)
  | nat (n : Nat)
  | bool (b : Bool)
  | const (c : String)
  | app (f : Term) (a : Term)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Term

/-- Simultaneous substitution of variables. -/
def substMany (m : List (String × Term)) : Term → Term
  | var y => (m.lookup y).getD (var y)
  | app f a => app (substMany m f) (substMany m a)
  | t => t

/-- The snapshot of field `f` of the value described by `t`. -/
def proj (t : Term) (f : String) : Term := app (const ("." ++ f)) t

/-- A binary operation or relation applied to two terms. -/
def mk2 (op : String) (a b : Term) : Term := app (app (const op) a) b

def not_ (a : Term) : Term := app (const "not") a

/-- Replace every occurrence of `a` by `b`. -/
def replace (a b : Term) (t : Term) : Term :=
  if t == a then b else
  match t with
  | app f x => app (replace a b f) (replace a b x)
  | t => t

/-- Evaluate what is closed: arithmetic and comparison of literals. This is
the `compute` procedure of the logic, for this fragment. Arithmetic is that
of the natural numbers. -/
def eval : Term → Term
  | app (app (const op) x) y =>
      let x' := eval x
      let y' := eval y
      match op, x', y' with
      | "add", nat m, nat n => nat (m + n)
      | "mul", nat m, nat n => nat (m * n)
      | "sub", nat m, nat n => if n ≤ m then nat (m - n) else mk2 op x' y'
      | "div", nat m, nat n => if n == 0 then mk2 op x' y' else nat (m / n)
      | "lt", nat m, nat n => bool (m < n)
      | "ne", nat m, nat n => bool (m != n)
      | "eq", nat m, nat n => bool (m == n)
      | "eq", bool m, bool n => bool (m == n)
      | "eq", a, b => if a == b then bool true else mk2 "eq" a b
      | _, _, _ => mk2 op x' y'
  | app (const "not") x =>
      match eval x with
      | bool b => bool (!b)
      | x' => not_ x'
  | app f x => app (eval f) (eval x)
  | t => t

/-- Rewrite with the equalities among `facts`, left to right. -/
def rewriteWith (facts : List Term) (t : Term) : Term :=
  facts.foldl (fun t f =>
    match f with
    | app (app (const "eq") l) r =>
        match l with
        | nat _ | bool _ => t
        | _ => replace l r t
    | _ => t) t

def norm (facts : List Term) (t : Term) : Term :=
  eval (rewriteWith facts (rewriteWith facts (rewriteWith facts t)))

/-- The proof search of this model: evaluation after rewriting with known
equalities, a known fact, inequality from a negated equality, or `t != 0`
from a known `k < t`. It stands in for
holes (chapter 5). It is sound for the standard meaning of the operations
and is not complete. -/
def provable (facts : List Term) (p : Term) : Bool :=
  let q := norm facts p
  q == bool true || facts.contains p || (facts.map (norm facts)).contains q ||
  match q with
  | app (app (const "ne") x) y =>
      (facts.map (norm facts)).contains ((mk2 "eq" x y).not_) ||
      (y == nat 0 && facts.any (fun f =>
        match norm facts f with
        | app (app (const "lt") (nat _)) u => u == x
        | _ => false))
  | _ => false

/-- One-way matching: `vars` are the variables of the pattern that may be
bound. -/
def matchT (vars : List String) : Term → Term → List (String × Term) → Option (List (String × Term))
  | var x, t, b =>
      if vars.contains x then
        match b.lookup x with
        | some u => if u == t then some b else none
        | none => some ((x, t) :: b)
      else if t == var x then some b else none
  | app f a, app g c, b =>
      match matchT vars f g b with
      | some b' => matchT vars a c b'
      | none => none
  | p, t, b => if p == t then some b else none

end Term

inductive Ty where
  | int (bits : Nat)
  | bool
  | unit
  | ptr (t : Ty)
  | named (n : String)
  /-- A permission type `K(idx)`. -/
  | perm (k : String) (idx : Term)
  /-- `Ref<k, T>` or, with `mut`, `RefMut<k, T>` (chapter 10). -/
  | ref (k : Term) (excl : Bool) (t : Ty)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Ty
def substIdx (m : List (String × Term)) : Ty → Ty
  | perm k i => perm k (i.substMany m)
  | t => t
def isPerm : Ty → Bool
  | perm _ _ => true
  | _ => false

/-- Substitute in every logical index, including the key of a reference. -/
def substKeys (m : List (String × Term)) : Ty → Ty
  | perm k i => perm k (i.substMany m)
  | ref k e t => ref (k.substMany m) e t
  | t => t
end Ty

inductive Place where
  | loc (x : String)
  | field (x : String) (f : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Match a parameter's type against an argument's. Only the key of a
reference may be a variable of the pattern. -/
def Ty.matchT (vars : List String) (pat t : Ty) (b : List (String × Term)) :
    Option (List (String × Term)) :=
  match pat, t with
  | .ref k e u, .ref k' e' u' => if e == e' && u == u' then Term.matchT vars k k' b else none
  | _, _ => if pat == t then some b else none

def Place.root : Place → String
  | .loc x => x
  | .field x _ => x

inductive Operand where
  | copy (p : Place)
  | move (p : Place)
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  deriving Repr, BEq, Inhabited

inductive Arg where
  | val (o : Operand)
  | shr (p : Place)
  | mut (p : Place)
  deriving Repr, BEq, Inhabited

/-- A permission argument: a variable of the logical context. -/
inductive LArg where
  | own (k : String)
  | shr (k : String)
  | mut (k : String)
  deriving Repr, BEq, Inhabited

inductive RVal where
  | use (o : Operand)
  | prim (op : String) (a b : Operand)
  | call (f : String) (args : List Arg) (largs : List LArg) (binds : List String)
  | struct (n : String) (fields : List (String × Operand))
  | enum (n : String) (v : String) (args : List Operand)
  /-- read through a reference; `alive` is the lifetime's token, borrowed -/
  | deref (r : String) (alive : String)
  deriving Repr, Inhabited

mutual
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | var (x : String) (t : Ty)
  | assign (p : Place) (r : RVal)
  | step (g : String) (largs : List LArg) (binds : List String)
  | take (k : String) (p : Place)
  | put (p : Place) (k : String)
  | unpack (x : String)
  | pack (x : String)
  | ite (o : Operand) (t e : Stmt)
  | caseE (o : Operand) (arms : Arms)
  | loop (l : String) (body : Stmt)
  | brk (l : String)
  | cont (l : String)
  | ret (o : Operand) (gives : List String)
  | abort
  | end_ (x : String)
  /-- `let h := prove(P)`: `P` must follow from what is known; it is then known.
  A local's name in `P` stands for the local's content. -/
  | prove (p : Term)
  /-- `assert(c)`: aborts when `c` is false; afterwards `c` is known. -/
  | assert (o : Operand)
  /-- What `using r = x.lend()` does on entry (ops.using, life.lend): a fresh
  lifetime, the local `r` bound to a reference to `x`, the token `alive`,
  and `x` held until `unlend`. -/
  | lend (r x alive : String) (excl : Bool)
  /-- What `using` inserts at each exit: the token is consumed and `x` is
  released. -/
  | unlend (x alive : String)
  /-- write through a `RefMut` -/
  | store (r : String) (o : Operand) (alive : String)
inductive Arms where
  | nil
  | cons (v : String) (binds : List String) (s : Stmt) (rest : Arms)
end

instance : Inhabited Stmt := ⟨.skip⟩

/-- A block: statements in sequence. -/
def blk : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (blk ss)

/-- ABI classification retained through erasure; restricted source visibilities
all lower to `c`, and only unrestricted pub extern lowers to `exported`. -/
inductive Linkage where
  | internal
  | c
  | exported (name : String)
  deriving Repr, BEq, Inhabited

structure StructDecl where
  name : String
  linkage : Linkage := .internal
  fields : List (String × Ty)
  copy : Bool := false
  plain : Bool := false
  deriving Repr, Inhabited

structure EnumDecl where
  name : String
  linkage : Linkage := .internal
  variants : List (String × List Ty)
  copy : Bool := false
  plain : Bool := false
  deriving Repr, Inhabited

structure Param where
  name : String
  mode : Mode
  ty : Ty
  deriving Repr, Inhabited

/-- A function. `needs` and `gives` list permissions; `needsP` and `givesP`
list propositions. Each may mention parameter names and the logical
parameters `lparams`; `gives` and `givesP` may also mention `result` and,
for a parameter `x` taken by `&mut`, `final x`. `body = none` is a trusted
primitive. -/
structure FnDecl where
  name : String
  linkage : Linkage := .internal
  params : List Param := []
  /-- logical parameters, found by matching the permission arguments -/
  lparams : List String := []
  needs : List Param := []
  needsP : List Term := []
  ret : Ty := .unit
  gives : List (String × Ty) := []
  givesP : List Term := []
  body : Option Stmt := none
  deriving Inhabited

structure Program where
  /-- Published aliases; targets are already resolved, not new nominal types. -/
  typeExports : List (String × Ty) := []
  structs : List StructDecl := []
  enums : List EnumDecl := []
  /-- Permission type names, with whether each is linear. -/
  perms : List (String × Bool) := []
  fns : List FnDecl := []
  deriving Inhabited

def Program.fn? (p : Program) (f : String) : Option FnDecl := p.fns.find? (·.name == f)
def Program.struct? (p : Program) (n : String) : Option StructDecl := p.structs.find? (·.name == n)
def Program.enum? (p : Program) (n : String) : Option EnumDecl := p.enums.find? (·.name == n)

end Proverb
