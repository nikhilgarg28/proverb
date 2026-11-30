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

end Term

inductive Ty where
  | int (bits : Nat)
  | bool
  | unit
  | ptr (t : Ty)
  | named (n : String)
  /-- A permission type `K(idx)`. -/
  | perm (k : String) (idx : Term)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Ty
def substIdx (m : List (String × Term)) : Ty → Ty
  | perm k i => perm k (i.substMany m)
  | t => t
def isPerm : Ty → Bool
  | perm _ _ => true
  | _ => false
end Ty

inductive Place where
  | loc (x : String)
  | field (x : String) (f : String)
  deriving Repr, BEq, DecidableEq, Inhabited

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

structure StructDecl where
  name : String
  fields : List (String × Ty)
  copy : Bool := false
  plain : Bool := false
  deriving Repr, Inhabited

structure EnumDecl where
  name : String
  variants : List (String × List Ty)
  copy : Bool := false
  plain : Bool := false
  deriving Repr, Inhabited

structure Param where
  name : String
  mode : Mode
  ty : Ty
  deriving Repr, Inhabited

/-- A function. `needs` and `gives` list permissions only. A permission type
may mention parameter names, and in `gives` the name `result`. `body = none`
is a trusted primitive. -/
structure FnDecl where
  name : String
  params : List Param := []
  needs : List Param := []
  ret : Ty := .unit
  gives : List (String × Ty) := []
  body : Option Stmt := none
  deriving Inhabited

structure Program where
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
