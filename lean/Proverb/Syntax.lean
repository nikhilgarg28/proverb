/-
The core calculus of chapter 13: syntax of a first fragment.

Fragment: monomorphic; places are a local, a field of a local, an element
or range of an array local or slice parameter, or a static; logical terms
are uninterpreted except for the evaluation below; there are no proof
terms, so each proof obligation is discharged by a small search. See LOG.md
for each restriction.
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

/-- The elements of an array literal's term, `arr e0 e1 ..`. -/
def arrElems : Term → Option (List Term)
  | const "arr" => some []
  | app f e => (arrElems f).map (· ++ [e])
  | _ => none

/-- `index t i`, simplified where `t` is an update or an array literal. -/
def indexOf : Term → Term → Term
  | app (app (app (const "update") t) j) v, i =>
      if j == i then v else
      match j, i with
      | nat a, nat b => if a == b then v else indexOf t i
      | _, _ => mk2 "index" (app (app (app (const "update") t) j) v) i
  | app (app (app (const "slice") t) lo) hi, i =>
      match lo, i with
      | nat l, nat k => indexOf t (nat (l + k))
      | nat 0, _ => indexOf t i
      | _, _ => mk2 "index" (app (app (app (const "slice") t) lo) hi) i
  | t, i =>
      match arrElems t, i with
      | some es, nat k => es.getD k (mk2 "index" t i)
      | _, _ => mk2 "index" t i

/-- The snapshot of field `f`, simplified through field updates. -/
def projOf (f : String) : Term → Term
  | app (app (const c) t) v =>
      if c == "set." ++ f then v
      else if c.startsWith "set." then projOf f t
      else proj (app (app (const c) t) v) f
  | t => proj t f

/-- The length of a sequence, simplified through updates, ranges and
literals. -/
def lenOf : Term → Term
  | app (app (app (const "update") t) _) _ => lenOf t
  | app (app (app (const "slice") _) lo) hi =>
      match lo, hi with
      | nat l, nat h => if l ≤ h then nat (h - l) else mk2 "sub" hi lo
      | _, _ => if lo == nat 0 then hi else mk2 "sub" hi lo
  | t => match arrElems t with
    | some es => nat es.length
    | none => app (const "len") t

/-- Evaluate what is closed: arithmetic and comparison of literals, and the
element, field and length of a value built by an update or a literal. This
is the `compute` procedure of the logic, for this fragment. Arithmetic is
that of the natural numbers. -/
def eval : Term → Term
  | app (app (app (const "update") t) i) v =>
      app (app (app (const "update") (eval t)) (eval i)) (eval v)
  | app (app (const op) x) y =>
      let x' := eval x
      let y' := eval y
      match op, x', y' with
      | "add", nat m, nat n => nat (m + n)
      | "mul", nat m, nat n => nat (m * n)
      | "sub", nat m, nat n => if n ≤ m then nat (m - n) else mk2 op x' y'
      | "div", nat m, nat n => if n == 0 then mk2 op x' y' else nat (m / n)
      | "lt", nat m, nat n => bool (m < n)
      | "le", nat m, nat n => bool (m ≤ n)
      | "ne", nat m, nat n => bool (m != n)
      | "eq", nat m, nat n => bool (m == n)
      | "eq", bool m, bool n => bool (m == n)
      | "eq", a, b => if a == b then bool true else mk2 "eq" a b
      | "index", t, i => indexOf t i
      | _, _, _ => mk2 op x' y'
  | app (const "not") x =>
      match eval x with
      | bool b => bool (!b)
      | x' => not_ x'
  | app (const "len") x => lenOf (eval x)
  | app (const c) x =>
      if c.startsWith "." then projOf (String.ofList (c.toList.drop 1)) (eval x) else app (const c) (eval x)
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
equalities, a known fact, inequality from a negated equality, `t != 0`
from a known `k < t`, and `a <= b` from a known `a < b`. It stands in for
holes (chapter 5). It is sound for the standard meaning of the operations
and is not complete. -/
def provable (facts : List Term) (p : Term) : Bool :=
  let q := norm facts p
  let known := facts.map (norm facts)
  q == bool true || facts.contains p || known.contains q ||
  match q with
  | app (app (const "ne") x) y =>
      known.contains ((mk2 "eq" x y).not_) || known.contains ((mk2 "eq" y x).not_) ||
      known.contains (mk2 "ne" y x) ||
      (y == nat 0 && facts.any (fun f =>
        match norm facts f with
        | app (app (const "lt") (nat _)) u => u == x
        | _ => false))
  | app (app (const "le") x) y => x == y || known.contains (mk2 "lt" x y)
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
  | sint (bits : Nat)
  | bool
  | unit
  | ptr (t : Ty)
  | named (n : String)
  /-- A struct or enum applied to logical indices: `Ref<k, u32>` is
  `indexed "Ref_u32" [k]` in this monomorphic model. -/
  | indexed (n : String) (idx : List Term)
  /-- A permission type `K(idx)`. -/
  | perm (k : String) (idx : Term)
  /-- `[T; n]` -/
  | array (t : Ty) (n : Nat)
  /-- `[T]`: unsized, only behind a borrow (core.ctx.unsized) -/
  | slice (t : Ty)
  /-- `fn(M T, ..) -> T` -/
  | fnPtr (params : List (Mode × Ty)) (ret : Ty)
  /-- `extern fn(T, ..) -> T` -/
  | externFn (params : List Ty) (ret : Ty)
  deriving Repr, BEq, Inhabited

namespace Ty
/-- Substitute in every logical index. -/
def substIdx (m : List (String × Term)) : Ty → Ty
  | perm k i => perm k (i.substMany m)
  | indexed n is => indexed n (is.map (·.substMany m))
  | t => t
def isPerm : Ty → Bool
  | perm _ _ => true
  | _ => false
def isUnsized : Ty → Bool
  | slice _ => true
  | _ => false
/-- The declaration a named or indexed type refers to. -/
def declName? : Ty → Option String
  | named n | indexed n _ => some n
  | _ => none
end Ty

/-- An index in an element or range place: a local, or a literal. -/
inductive Ix where
  | loc (x : String)
  | lit (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What an element or range place is taken from: an array local, a slice
parameter or a name bound by a hold, or a static. -/
inductive Root where
  | loc (x : String)
  | stat (x : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Place where
  | loc (x : String)
  | field (x : String) (f : String)
  /-- `r[i; t]`: an element of an array or slice; the proof that it is in
  bounds is found by the model's search -/
  | elem (r : Root) (i : Ix)
  /-- `r[lo..hi; t]`: a range, itself a slice -/
  | range (r : Root) (lo hi : Ix)
  /-- `static X` -/
  | stat (x : String)
  deriving Repr, BEq, DecidableEq, Inhabited

def Root.name : Root → String
  | .loc x => x
  | .stat x => "static " ++ x

def Root.place : Root → Place
  | .loc x => .loc x
  | .stat x => .stat x

/-- Match a parameter's type against an argument's. The logical indices of
the parameter's type may be variables of the pattern. -/
def Ty.matchT (vars : List String) (pat t : Ty) (b : List (String × Term)) :
    Option (List (String × Term)) :=
  match pat, t with
  | .indexed n is, .indexed n' is' =>
      if n != n' || is.length != is'.length then none else
      (is.zip is').foldl (fun acc (p, q) => acc.bind (Term.matchT vars p q)) (some b)
  | .perm k i, .perm k' i' => if k == k' then Term.matchT vars i i' b else none
  | _, _ => if pat == t then some b else none

def Place.root : Place → String
  | .loc x | .field x _ => x
  | .elem r _ | .range r _ _ => r.name
  | .stat x => "static " ++ x

inductive Operand where
  | copy (p : Place)
  | move (p : Place)
  | nat (n : Nat)
  | integer (bits : Nat) (signed : Bool) (value : Int)
  | bool (b : Bool)
  | unit
  /-- `fn g`: the address of a function -/
  | fnAddr (f : String)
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
  /-- `[o, ..]` -/
  | array (elems : List Operand)
  /-- `len(&p)` -/
  | len (p : Place)
  /-- `call o(args)`: a call through a function pointer -/
  | callPtr (o : Operand) (args : List Arg)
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
  | destruct (x : String)
  | pack (x : String)
  /-- `case o of { V(x..) => s | .. }`, on an enum or a `bool` (arms
  `true` and `false`) -/
  | caseE (o : Operand) (arms : Arms)
  | loop (l : String) (body : Stmt)
  | brk (l : String)
  | cont (l : String)
  | ret (o : Operand) (gives : List String)
  | abort
  | end_ (x : String)
  /-- `let h := t` with `t : @P`. The model has no proof terms: `P` must
  follow from what is known by the model's search, and is then known. A
  local's name in `P` stands for the local's content. -/
  | let_ (h : String) (p : Term)
  /-- `hold x = M p` (core.check.hold) -/
  | hold (x : String) (m : Mode) (p : Place)
  /-- `hold x = f(args; largs) -> (binds)` (core.check.accessor) -/
  | holdCall (x : String) (f : String) (args : List Arg) (largs : List LArg) (binds : List String)
  /-- `release x` (core.check.release) -/
  | release (x : String)
  /-- `enter v := f(&x) -> (binds)` (core.check.enter): declares `v` -/
  | enter (v : String) (f : String) (x : String) (binds : List String)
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
  /-- An explicit enclosing !Discard obligation, independent of fields. -/
  linear : Bool := false
  /-- Erased proof-field propositions, checked when the struct is packed. -/
  invariants : List Term := []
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
  /-- logical results: each is a fresh variable at every call (core.check.call) -/
  lresults : List String := []
  ret : Ty := .unit
  /-- `&` or `&mut` for an accessor (fn.accessor) -/
  retMode : Mode := .val
  gives : List (String × Ty) := []
  givesP : List Term := []
  body : Option Stmt := none
  deriving Inhabited

/-- `static X: T = t` or `static mut X: T = t`. `init` is the initializer's
term: a literal, or an array literal of literals. -/
structure StaticDecl where
  name : String
  ty : Ty
  init : Term
  isMut : Bool := false
  deriving Repr, Inhabited

structure Program where
  /-- Published aliases; targets are already resolved, not new nominal types. -/
  typeExports : List (String × Ty) := []
  structs : List StructDecl := []
  enums : List EnumDecl := []
  /-- Permission type names, with whether each is linear. -/
  perms : List (String × Bool) := []
  fns : List FnDecl := []
  /-- the implementations of `Scope`: each the function named for `enter`
  and the one named for `exit` (core.check.enter) -/
  scopes : List (String × String) := []
  statics : List StaticDecl := []
  deriving Inhabited

def Program.fn? (p : Program) (f : String) : Option FnDecl := p.fns.find? (·.name == f)
def Program.struct? (p : Program) (n : String) : Option StructDecl := p.structs.find? (·.name == n)
def Program.enum? (p : Program) (n : String) : Option EnumDecl := p.enums.find? (·.name == n)
def Program.static? (p : Program) (n : String) : Option StaticDecl := p.statics.find? (·.name == n)
def Program.isEnter (p : Program) (f : String) : Bool := p.scopes.any (·.1 == f)
def Program.isExit (p : Program) (f : String) : Bool := p.scopes.any (·.2 == f)

end Proverb
