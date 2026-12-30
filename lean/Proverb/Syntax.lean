/-
The core calculus of chapter 13: syntax of a first fragment.

Fragment: monomorphic; places are a local, a field of a local, an element
or range of an array local or slice parameter, or a static; logical terms
are uninterpreted except for the evaluation below; there are no proof
terms, so each proof obligation is discharged by a small search. See LOG.md
for each restriction.
-/
import Proverb.ProofKernel

namespace Proverb

/-- Width-tagged runtime operations. Old unsuffixed operations retain u32 semantics. -/
def integerOp (name : String) : Option (String × Nat × Bool) := do
  let [op, ty] := name.splitOn "_" | none
  if !["add", "sub", "mul", "div", "mod", "shl", "shr", "band", "bor", "bxor"].contains op then none else do
  let signed := ty.startsWith "i"
  if !signed && !ty.startsWith "u" then none else do
  let bits ← (String.ofList (ty.toList.drop 1)).toNat?
  if ![8,16,32,64,128].contains bits || ty != (if signed then "i" else "u") ++ toString bits then none
  else some (op, bits, signed)

/-- Mathematical result; callers separately enforce checked overflow. -/
def integerEval (op : String) (bits : Nat) (signed : Bool) (x y : Int) : Option Int := Id.run do
  let modulus : Int := 2 ^ bits
  let low : Int := if signed then -(2 ^ (bits - 1)) else 0
  let high : Int := if signed then 2 ^ (bits - 1) else modulus
  if x < low || x >= high then return none
  if op == "shl" || op == "shr" then
    if y < 0 || y >= bits then return none
  else if y < low || y >= high then return none
  let decode := fun (n : Nat) =>
    let z : Int := n % modulus.toNat
    if signed && z >= high then z - modulus else z
  let a := (x % modulus).toNat
  let b := (y % modulus).toNat
  return match op with
    | "add" => some (x + y)
    | "sub" => some (x - y)
    | "mul" => some (x * y)
    | "div" => if y == 0 then none else some (x.tdiv y)
    | "mod" => if y == 0 then none else some (x.tmod y)
    | "shl" => some (decode (a <<< y.toNat))
    | "shr" => some (x / (2 ^ y.toNat))
    | "band" => some (decode (a &&& b))
    | "bor" => some (decode (a ||| b))
    | "bxor" => some (decode (a ^^^ b))
    | _ => none

inductive Mode where
  | val | shr | mut
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A place case observes its discriminator first. A move is performed only
in a selected arm that binds fields. Exclusive borrow arms may bind fields
as mutable places. Borrow modes never transfer ownership of a field. -/
inductive CaseAccess where
  | borrow (mode : Mode)
  | moveBound
  /-- Bind the selected payload fields as shared holds on the scrutinee. -/
  | shareBound
  deriving Repr, BEq, DecidableEq, Inhabited

namespace CaseAccess
abbrev shr := CaseAccess.borrow .shr
abbrev «mut» := CaseAccess.borrow .mut
def inspection : CaseAccess → Mode
  | .borrow mode => mode
  | .moveBound | .shareBound => .shr
end CaseAccess

/-- Logical terms. The kernel judgement is not modelled: terms are compared
syntactically. -/
inductive Term where
  | var (x : String)
  | nat (n : Nat)
  | bool (b : Bool)
  | const (c : String)
  | bytes (text : String)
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
  | app (app (const "arrRepeat") e) (nat n), nat i =>
      if i < n then e else mk2 "index" (mk2 "arrRepeat" e (nat n)) (nat i)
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
  | bytes text => nat text.utf8ByteSize
  | app (app (app (const "update") t) _) _ => lenOf t
  | app (app (app (app (const "splice") t) _) _) _ => lenOf t
  | app (app (app (const "slice") _) lo) hi =>
      match lo, hi with
      | nat l, nat h => if l ≤ h then nat (h - l) else mk2 "sub" hi lo
      | _, _ => if lo == nat 0 then hi else mk2 "sub" hi lo
  | app (app (const "arrRepeat") _) (nat n) => nat n
  | t => match arrElems t with
    | some es => nat es.length
    | none => app (const "len") t

def ofInt (n : Int) : Term :=
  if n < 0 then app (const "neg") (nat n.natAbs) else nat n.toNat

def asInt : Term → Option Int
  | nat n => some n
  | app (const "neg") (nat n) => some (-(Int.ofNat n))
  | _ => none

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
      | "mod", nat m, nat n => if n == 0 then mk2 op x' y' else nat (m % n)
      | "shl32", nat m, nat n =>
          if m < 4294967296 && n < 32 then nat ((m <<< n) % 4294967296) else mk2 op x' y'
      | "shr32", nat m, nat n =>
          if m < 4294967296 && n < 32 then nat (m >>> n) else mk2 op x' y'
      | "band", nat m, nat n => nat (m &&& n)
      | "bor", nat m, nat n => nat (m ||| n)
      | "bxor", nat m, nat n => nat (m ^^^ n)
      | "band", bool m, bool n => bool (m && n)
      | "bor", bool m, bool n => bool (m || n)
      | "bxor", bool m, bool n => bool (m != n)
      | "lt", nat m, nat n => bool (m < n)
      | "le", nat m, nat n => bool (m ≤ n)
      | "ne", nat m, nat n => bool (m != n)
      | "eq", nat m, nat n => bool (m == n)
      | "eq", bool m, bool n => bool (m == n)
      | "lt", bool m, bool n => bool (!m && n)
      | "ne", bool m, bool n => bool (m != n)
      | "eq", a, b => if a == b then bool true else
          match a.asInt, b.asInt with
          | some x, some y => bool (x == y)
          | _, _ => mk2 "eq" a b
      | "index", t, i => indexOf t i
      | _, _, _ =>
          match x'.asInt, y'.asInt with
          | some x, some y =>
            if op == "lt" then bool (x < y)
            else if op == "le" then bool (x ≤ y)
            else if op == "ne" then bool (x != y)
            else if op == "eq" then bool (x == y)
            else match integerOp op with
              | some (base, bits, signed) =>
                match integerEval base bits signed x y with
                | some n => ofInt n
                | none => mk2 op x' y'
              | none => mk2 op x' y'
          | _, _ => mk2 op x' y'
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

/-! ### The procedure `linear` (logic.hole.linear)

A goal follows from the facts if the facts and the goal's negation have no
solution in the integers. Sums, a product with a literal, and the
comparisons `lt`, `le`, `eq`, `ne` under `not` are read as linear
arithmetic; every other subterm is an atom, and the same term is the same
atom. The procedure only ever answers "proved" when there is no solution,
and it gives up, answering "not proved", past fixed limits on the number of
inequalities and of case distinctions; numbers have no limit on their size.
The compiler's `search::linear` is this procedure step for step and gives
the same answer on every input. -/
namespace Lin

/-- The most inequalities a system may have, before and after an atom is
eliminated. -/
def maxRows : Nat := 256

/-- The most case distinctions considered. -/
def maxSplits : Nat := 16

/-- `c + Σ k·atom`. The terms are in order of atom, with no zero
coefficient. -/
structure Form where
  c : Int
  ts : List (Nat × Int)
  deriving BEq, Repr, Inhabited

namespace Form

def const (n : Int) : Form := ⟨n, []⟩
def atom (i : Nat) : Form := ⟨0, [(i, 1)]⟩

def addCoeff (i : Nat) (b : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(i, b)]
  | (j, a) :: xs =>
      if i < j then (i, b) :: (j, a) :: xs
      else if i == j then (if a + b == 0 then xs else (j, a + b) :: xs)
      else (j, a) :: addCoeff i b xs

def scale (k : Int) (f : Form) : Form :=
  if k == 0 then ⟨0, []⟩ else ⟨k * f.c, f.ts.map fun (i, a) => (i, k * a)⟩

def add (f g : Form) : Form :=
  ⟨f.c + g.c, g.ts.foldl (fun acc (i, b) => addCoeff i b acc) f.ts⟩

def sub (f g : Form) : Form := f.add (g.scale (-1))

def coeff (f : Form) (i : Nat) : Int := (f.ts.lookup i).getD 0

def without (f : Form) (i : Nat) : Form := ⟨f.c, f.ts.filter (·.1 != i)⟩

/-- The greatest common divisor of the coefficients; 0 if there are none. -/
def gcd (f : Form) : Nat := f.ts.foldl (fun g (_, a) => Nat.gcd g a.natAbs) 0

/-- `f` with `sol` in place of atom `i`. -/
def subst (i : Nat) (sol : Form) (f : Form) : Form :=
  let a := f.coeff i
  if a == 0 then f else (f.without i).add (sol.scale a)

/-- `f <= 0` over the integers, with the coefficients divided by their
common divisor and the constant rounded up. -/
def tighten (f : Form) : Form :=
  let g : Int := f.gcd
  if g ≤ 1 then f else ⟨-((-f.c) / g), f.ts.map fun (i, a) => (i, a / g)⟩

end Form

/-- The atoms met so far, and for each that is a difference `a - b`, the
atom with the forms of `a` and `b`. -/
structure Ctx where
  atoms : List Term := []
  subs : List (Nat × Form × Form) := []
  deriving Inhabited

def position (t : Term) : List Term → Nat → Option Nat
  | [], _ => none
  | u :: us, i => if u == t then some i else position t us (i + 1)

/-- The atom of a term, and whether it is new. -/
def Ctx.atom (cx : Ctx) (t : Term) : Nat × Ctx × Bool :=
  match position t cx.atoms 0 with
  | some i => (i, cx, false)
  | none => (cx.atoms.length, { cx with atoms := cx.atoms ++ [t] }, true)

/-- The linear form of a term. A literal is a constant; a sum is a sum; a
product is linear if a side is a constant. A difference `a - b` is an atom
of its own, since on the naturals it is `a - b` only where `b <= a`; that
is recorded and used as a case distinction. Anything else is an atom. -/
def lin : Term → Ctx → Form × Ctx
  | .nat n, cx => (.const n, cx)
  | .app (.app (.const op) a) b, cx =>
      let whole := Term.app (.app (.const op) a) b
      if op == "add" || op == "mul" || op == "sub" then
        let (fa, cx1) := lin a cx
        let (fb, cx2) := lin b cx1
        if op == "add" then (fa.add fb, cx2)
        else if op == "mul" && fa.ts.isEmpty then (fb.scale fa.c, cx2)
        else if op == "mul" && fb.ts.isEmpty then (fa.scale fb.c, cx2)
        else
          let (i, cx3, new) := cx2.atom whole
          (.atom i,
            if new && op == "sub" then { cx3 with subs := cx3.subs ++ [(i, fa, fb)] } else cx3)
      else
        let (i, cx1, _) := cx.atom whole
        (.atom i, cx1)
  | t, cx =>
      let (i, cx1, _) := cx.atom t
      (.atom i, cx1)

/-- What is assumed: forms equal to zero, forms at most zero, forms other
than zero, and propositions that are not arithmetic with whether each is
assumed to hold. -/
structure Prob where
  cx : Ctx := {}
  eqs : List Form := []
  les : List Form := []
  nes : List Form := []
  props : List (Term × Bool) := []
  deriving Inhabited

/-- Assume a proposition, or with `pos` false, its negation. -/
def assume (pos : Bool) : Term → Prob → Prob
  | .bool b, p => if b == pos then p else { p with les := p.les ++ [.const 1] }
  | .app (.const "not") x, p => assume (!pos) x p
  | .app (.app (.const op) a) b, p =>
      let whole := Term.app (.app (.const op) a) b
      if op == "lt" || op == "le" || op == "eq" || op == "ne" then
        let (fa, cx1) := lin a p.cx
        let (fb, cx2) := lin b cx1
        let p := { p with cx := cx2 }
        let d := fa.sub fb
        let one := Form.const 1
        let le (f : Form) := { p with les := p.les ++ [f] }
        if op == "lt" then (if pos then le (d.add one) else le (d.scale (-1)))
        else if op == "le" then (if pos then le d else le (one.sub d))
        else if (op == "eq") == pos then { p with eqs := p.eqs ++ [d] }
        else { p with nes := p.nes ++ [d] }
      else { p with props := p.props ++ [(whole, pos)] }
  | t, p => { p with props := p.props ++ [(t, pos)] }

/-- Remove the equalities. One with a coefficient of 1 or -1 is solved for
the first such atom and substituted everywhere; any other becomes two
inequalities. `error true`: there is no solution. `error false`: out of
fuel, which a call with one unit of fuel per equality never is. -/
def elimEqs : Nat → List Form → List Form → Except Bool (List Form)
  | _, [], les => .ok les
  | 0, _, _ => .error false
  | fuel + 1, e :: eqs, les =>
      if e.ts.isEmpty then (if e.c == 0 then elimEqs fuel eqs les else .error true) else
      let g : Int := e.gcd
      if e.c % g != 0 then .error true else
      let e : Form := ⟨e.c / g, e.ts.map fun (i, a) => (i, a / g)⟩
      match e.ts.find? (fun (_, a) => a == 1 || a == -1) with
      | some (i, a) =>
          let sol := (e.without i).scale (-a)
          elimEqs fuel (eqs.map (Form.subst i sol)) (les.map (Form.subst i sol))
      | none => elimEqs fuel eqs (les ++ [e, e.scale (-1)])

def dedup (fs : List Form) : List Form :=
  fs.foldl (fun acc f => if acc.contains f then acc else acc ++ [f]) []

/-- The atom to eliminate: the one whose elimination makes the fewest
rows, and of those the first. -/
def choose (natoms : Nat) (les : List Form) : Option Nat :=
  let best := (List.range natoms).foldl (fun (best : Option (Nat × Nat)) i =>
    let pos := (les.filter (fun f => f.coeff i > 0)).length
    let neg := (les.filter (fun f => f.coeff i < 0)).length
    if pos + neg == 0 then best else
    match best with
    | some (_, cost) => if pos * neg < cost then some (i, pos * neg) else best
    | none => some (i, pos * neg)) none
  best.map (·.1)

/-- Whether inequalities `f <= 0` have no integer solution, by eliminating
one atom at a time: each row in which it is positive is added to each in
which it is negative so that it cancels. -/
def fm (natoms : Nat) : Nat → List Form → Bool
  | 0, _ => false
  | fuel + 1, les =>
      if les.length > maxRows then false else
      let les := dedup (les.map Form.tighten)
      if les.any (fun f => f.ts.isEmpty && f.c > 0) then true else
      let les := les.filter (fun f => !f.ts.isEmpty)
      match choose natoms les with
      | none => false
      | some i =>
          let pos := les.filter (fun f => f.coeff i > 0)
          let neg := les.filter (fun f => f.coeff i < 0)
          let rest := les.filter (fun f => f.coeff i == 0)
          if rest.length + pos.length * neg.length > maxRows then false else
          let new := pos.flatMap fun p => neg.map fun n =>
            (p.scale (-(n.coeff i))).add (n.scale (p.coeff i))
          fm natoms fuel (rest ++ new)

def unsat (natoms : Nat) (eqs les : List Form) : Bool :=
  match elimEqs eqs.length eqs les with
  | .error b => b
  | .ok les => fm natoms (natoms + 1) les

/-- One side of a case distinction: forms equal to zero and forms at most
zero. -/
abbrev Side := List Form × List Form

/-- `d != 0`: `d <= -1` or `d >= 1`. -/
def neSplit (d : Form) : Side × Side :=
  (([], [d.add (.const 1)]), ([], [(Form.const 1).sub d]))

/-- An atom `s` for `a - b`: `b <= a` and `s = a - b`, or `a < b` and
`s <= 0`. The second holds whether the difference stops at zero, as on the
naturals, or goes below it, as on the integers. -/
def subSplit : Nat × Form × Form → Side × Side
  | (i, fa, fb) =>
      (([((Form.atom i).sub fa).add fb], [fb.sub fa]),
       ([], [(fa.sub fb).add (.const 1), Form.atom i]))

/-- Use the case distinctions: where one side of a distinction has no
solution, the other holds and is assumed. This is repeated until there is
no solution at all or nothing more is learnt. -/
def cases (natoms : Nat) : Nat → List Form → List Form → List (Side × Side) → Bool
  | 0, _, _, _ => false
  | fuel + 1, eqs, les, splits =>
      let (eqs', les', rest, changed) :=
        splits.foldl (fun (acc : List Form × List Form × List (Side × Side) × Bool) (ab : Side × Side) =>
          let (eqs, les, rest, changed) := acc
          let (a, b) := ab
          if unsat natoms (eqs ++ a.1) (les ++ a.2) then (eqs ++ b.1, les ++ b.2, rest, true)
          else if unsat natoms (eqs ++ b.1) (les ++ b.2) then (eqs ++ a.1, les ++ a.2, rest, true)
          else (eqs, les, rest ++ [ab], changed)) (eqs, les, [], false)
      if !changed then false
      else if unsat natoms eqs' les' then true
      else cases natoms fuel eqs' les' rest

/-- Whether `q` follows from `known` by linear arithmetic. Both are taken
as given: the caller has rewritten and evaluated them. -/
def linear (known : List Term) (q : Term) : Bool :=
  let p := assume false q (known.foldl (fun p f => assume true f p) ({} : Prob))
  p.props.any (fun (t, b) => p.props.contains (t, !b)) ||
  (let splits := ((p.nes.reverse.map neSplit) ++ (p.cx.subs.reverse.map subSplit)).take maxSplits
   let n := p.cx.atoms.length
   unsat n p.eqs p.les || cases n splits.length p.eqs p.les splits)

end Lin

/-- The proof search of this model: evaluation after rewriting with known
equalities, a known fact, inequality from a negated equality, `t != 0`
from a known `k < t`, `a <= b` from a known `a < b`, and last the procedure
`linear`. It stands in for holes (chapter 5). It is sound for the standard
meaning of the operations and is not complete. -/
def provable (facts : List Term) (p : Term) : Bool :=
  let q := norm facts p
  let known := facts.map (norm facts)
  q == bool true || facts.contains p || known.contains q ||
  (match q with
  | app (app (const "ne") x) y =>
      known.contains ((mk2 "eq" x y).not_) || known.contains ((mk2 "eq" y x).not_) ||
      known.contains (mk2 "ne" y x) ||
      (y == nat 0 && facts.any (fun f =>
        match norm facts f with
        | app (app (const "lt") (nat _)) u => u == x
        | _ => false))
  | app (app (const "le") x) y => x == y || known.contains (mk2 "lt" x y)
  | _ => false) || Lin.linear known q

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
  /-- A declaration-bound ordinary type parameter, never a runtime tag. -/
  | param (name : String)
  /-- A nominal generic type application. Logical arguments remain explicit. -/
  | apply (name : String) (types : List Ty) (indices : List Term)
  /-- Full trait and associated-member identity, including erased indices. -/
  | assoc (traitName : String) (receiver : Ty) (types : List Ty)
      (indices : List Term) (member : String) (memberIndices : List Term)
  | int (bits : Nat)
  | sint (bits : Nat)
  /-- Resolved usize/isize: concrete width with distinct source identity. -/
  | targetInt (bits : Nat) (signed : Bool)
  | char
  | float (width : Nat)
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
  | str
  /-- `fn(M T, ..) -> T` -/
  | fnPtr (params : List (Mode × Ty)) (ret : Ty)
  /-- `extern fn(M T, ..) -> T` -/
  | externFn (params : List (Mode × Ty)) (ret : Ty)
  deriving Repr, BEq, Inhabited

namespace Ty
/-- Substitute in every logical index. -/
partial def substIdx (m : List (String × Term)) : Ty → Ty
  | perm k i => perm k (i.substMany m)
  | indexed n is => indexed n (is.map (·.substMany m))
  | apply n ts is => apply n (ts.map (substIdx m)) (is.map (·.substMany m))
  | assoc n s ts is a js => assoc n (substIdx m s) (ts.map (substIdx m))
      (is.map (·.substMany m)) a (js.map (·.substMany m))
  | ptr t => ptr (substIdx m t)
  | array t n => array (substIdx m t) n
  | slice t => slice (substIdx m t)
  | fnPtr ps r => fnPtr (ps.map fun (mode,t) => (mode,substIdx m t)) (substIdx m r)
  | externFn ps r => externFn (ps.map fun (mode,t) => (mode,substIdx m t)) (substIdx m r)
  | t => t
def isPerm : Ty → Bool
  | perm _ _ => true
  | _ => false
def isUnsized : Ty → Bool
  | slice _ | str => true
  | _ => false
/-- The declaration a named or indexed type refers to. -/
def declName? : Ty → Option String
  | named n | indexed n _ => some n
  | _ => none
end Ty

structure TypeParameter where
  name : String
  copy : Bool := false
  discard : Bool := true
  /-- not marked `?Send` (`types.class.send`) -/
  send : Bool := true
  deriving Repr, BEq, Inhabited

structure TraitApplication where
  name : String
  receiver : Ty
  types : List Ty := []
  indices : List Term := []
  deriving Repr, BEq, Inhabited

inductive CallTarget where
  | function (name : String) (types : List Ty) (indices : List Term)
  | member (application : TraitApplication) (name : String)
      (types : List Ty) (indices : List Term)
  deriving Repr, BEq, Inhabited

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
partial def Ty.matchT (vars : List String) (pat t : Ty) (b : List (String × Term)) :
    Option (List (String × Term)) :=
  match pat, t with
  | .indexed n is, .indexed n' is' =>
      if n != n' || is.length != is'.length then none else
      (is.zip is').foldl (fun acc (p, q) => acc.bind (Term.matchT vars p q)) (some b)
  | .perm k i, .perm k' i' => if k == k' then Term.matchT vars i i' b else none
  | .apply n ts is, .apply n' us js => do
      if n != n' || ts.length != us.length || is.length != js.length then none else do
        let b ← (ts.zip us).foldlM (fun b (p,q) => Ty.matchT vars p q b) b
        (is.zip js).foldlM (fun b (p,q) => Term.matchT vars p q b) b
  | .ptr u, .ptr v | .slice u, .slice v => Ty.matchT vars u v b
  | .array u n, .array v m => if n == m then Ty.matchT vars u v b else none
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
  | targetInteger (bits : Nat) (signed : Bool) (value : Int)
  | char (scalar : Nat)
  | bool (b : Bool)
  | unit
  /-- `fn g`: the address of a function -/
  | fnAddr (f : String)
  | fnInstance (target : CallTarget)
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

inductive UnaryOp where
  | charCode
  | charFrom
  | floatFromBits
  | floatToBits
  deriving Repr, BEq, Inhabited

inductive RVal where
  | unary (op : UnaryOp) (value : Operand)
  | use (o : Operand)
  | prim (op : String) (a b : Operand)
  | call (f : String) (args : List Arg) (largs : List LArg) (binds : List String)
  | instance (target : CallTarget) (args : List Arg) (largs : List LArg) (binds : List String)
  | construct (ty : Ty) (fields : List (String × Operand))
  | variant (ty : Ty) (name : String) (args : List Operand)
  | struct (n : String) (fields : List (String × Operand))
  | enum (n : String) (v : String) (args : List Operand)
  /-- `[o, ..]` -/
  | array (elems : List Operand)
  /-- `len(&p)` -/
  | emptyArray (elem : Ty)
  | arrayRepeat (elem : Operand) (count : Nat)
  | len (p : Place)
  /-- `call o(args)`: a call through a function pointer -/
  | callPtr (o : Operand) (args : List Arg)
  deriving Repr, Inhabited

structure DeedFamily where
  predicate : ProofKernel.Term
  captures : List String := []
  deriving Repr, BEq, Inhabited

abbrev DeedProof := DeedFamily

inductive DeedInput where
  | term (proof : ProofKernel.Term)
  | required (site : String) (predicate : DeedProof)
  deriving Repr, BEq, Inhabited

instance : Coe ProofKernel.Term DeedInput := ⟨DeedInput.term⟩

structure DeedIndex where
  value : ProofKernel.Term
  equality : Option ProofKernel.Term := none
  deriving Repr, BEq, Inhabited

structure DeedType where
  carrier : Ty
  asset : ProofKernel.Term
  stake : ProofKernel.Term
  deriving Repr, BEq, Inhabited

/-- Layout of an erased nominal permission. The telescope starts with
the declared indices and continues with the pure logical field types.
Deed fields are scoped over the whole telescope. -/
structure PermissionRecordLayout where
  indices : List ProofKernel.Term
  values : List (String × ProofKernel.Term)
  fields : List (String × DeedType)
  deriving Inhabited

structure DeedEquality where
  asset : Option ProofKernel.Term := none
  stake : Option ProofKernel.Term := none
  deriving Repr, BEq, Inhabited

inductive DeedRecordStep where
  | declare (record : String) (fields : List (String × DeedType))
  | declareLinear (record : String) (fields : List (String × DeedType))
  | end_ (record : String)
  | put (record field source : String)
  | take (record field destination : String)
  | pack (record : String) (proofs : List (String × DeedEquality))
  | packAs (record : String) (permission : Ty) (values : List ProofKernel.Term)
      (proofs : List (String × DeedEquality))
  | unpack (record : String)
  | move (source destination : String)
  | borrow (record field destination : String)
  | borrowMut (record field destination : String)
  | borrowAs (record : String) (permission : Ty) (field destination : String) (mode : Mode)
  | release (loan : String)
  deriving Repr, BEq, Inhabited

inductive DeedStep where
  | snapshot (name : String) (ty : Ty)
  | captureSnapshot (name : String) (ty : Ty) (capture : String)
  | create (carrier : Ty) (value : ProofKernel.Term) (validity : DeedInput) (asset deed : String)
  | split (deed : String) (left right : ProofKernel.Term) (first second : String)
  | join (first second deed : String)
  | transfer (source : String) (indices : Option (DeedIndex × DeedIndex)) (destination : String)
  | record (operation : DeedRecordStep)
  | validate (deed proof : String)
  | validateProof (deed proof : String) (predicate : DeedProof)
  | exportProof (name : String) (evidence : ProofKernel.Term) (predicate : DeedProof)
  | exportValue (name : String) (index : Nat) (domain : DeedFamily)
  | importProof (site name : String) (predicate : DeedProof)
  | update (deed : String) (value : ProofKernel.Term) (frame : DeedInput) (result : String)
  | validateTwo (first second : String) (distinct : DeedInput) (proof : String)
  | validateTwoProof (first second : String) (distinct : DeedInput) (proof : String)
    (predicate : DeedProof)
  | call (name : String) (arguments : List ProofKernel.Term) (deeds : List LArg) (results : List String)
  | callInstance (target : CallTarget) (arguments : List ProofKernel.Term) (deeds : List LArg) (results : List String)
  | return_ (values : List ProofKernel.Term) (deeds : List String)
  | runtimeCall (destination : Place) (name : String) (arguments : List Arg)
    (logicalArguments : List ProofKernel.Term) (deeds : List LArg) (results : List String)
  | runtimeCallInstance (destination : Place) (target : CallTarget) (arguments : List Arg)
    (logicalArguments : List ProofKernel.Term) (deeds : List LArg) (results : List String)
  | runtimeReturn (value : Operand) (logicalResults : List ProofKernel.Term) (deeds : List String)
  deriving Repr, BEq, Inhabited

def DeedStep.requiredProof : DeedStep → Option (String × DeedProof)
  | .importProof site _ predicate => some (site,predicate)
  | .create _ _ (.required site proof) _ _ | .update _ _ (.required site proof) _
  | .validateTwo _ _ (.required site proof) _ | .validateTwoProof _ _ (.required site proof) _ _ =>
    some (site,proof)
  | _ => none

def DeedStep.exportedProof : DeedStep → Option (String × DeedProof)
  | .validateProof _ proof predicate | .validateTwoProof _ _ _ proof predicate
  | .exportProof proof _ predicate => some (proof,predicate)
  | _ => none

mutual
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | var (x : String) (t : Ty)
  | assign (p : Place) (r : RVal)
  | step (g : String) (largs : List LArg) (binds : List String)
  | stepInstance (target : CallTarget) (largs : List LArg) (binds : List String)
  | deedStep (operation : DeedStep)
  /-- A terminal Boolean case split in a typed erased charter body. -/
  | logicalIf (condition : ProofKernel.Term) (yes no : Stmt)
  | take (k : String) (p : Place)
  | put (p : Place) (k : String)
  | unpack (x : String)
  | destruct (x : String)
  | pack (x : String)
  /-- `case o of { V(x..) => s | .. }`, on an enum or a `bool` (arms
  `true` and `false`) -/
  | caseE (o : Operand) (arms : Arms)
  /-- Dispatch on the discriminator at the place. -/
  | casePlace (mode : CaseAccess) (place : Place) (arms : Arms)
  | loop (l : String) (body : Stmt)
  | brk (l : String)
  | cont (l : String)
  | ret (o : Operand) (gives : List String)
  /-- The single-component form of return places. -/
  | returnPlace (p : Place) (gives : List String)
  | abort
  /-- Terminal elimination of False, justified by the checked body certificate. -/
  | eliminateFalse
  | end_ (x : String)
  /-- Explicit class-provided disposal; Discard does not imply plain. -/
  | drop (p : Place)
  /-- `let h := t` with `t : @P`. The model has no proof terms: `P` must
  follow from what is known by the model's search, and is then known. A
  local's name in `P` stands for the local's content. -/
  | let_ (h : String) (p : Term)
  /-- `hold x = M p` (core.check.hold) -/
  | hold (x : String) (m : Mode) (p : Place)
  /-- `hold x = f(args; largs) -> (binds)` (core.check.accessor) -/
  | holdCall (x : String) (f : String) (args : List Arg) (largs : List LArg) (binds : List String)
  | holdCallInstance (x : String) (f : CallTarget) (args : List Arg) (largs : List LArg) (binds : List String)
  /-- `release x` (core.check.release) -/
  | release (x : String)
  /-- `enter v := f(&x) -> (binds)` (core.check.enter): declares `v` -/
  | enter (v : String) (f : String) (x : String) (binds : List String)
  | enterInstance (v : String) (enter exit : CallTarget) (x : String) (binds : List String)
inductive Arms where
  | nil
  | cons (v : String) (binds : List String) (s : Stmt) (rest : Arms)
end

/-- The ordinary runtime effect of a deed call. The deed ledger checks its
logical operands and charter transfer separately. -/
def Stmt.runtimeDeedAssignment? : Stmt → Option Stmt
  | .deedStep (.runtimeCall destination name args ..) =>
    some (.assign destination (.call name args [] []))
  | .deedStep (.runtimeCallInstance destination target args ..) =>
    some (.assign destination (.instance target args [] []))
  | _ => none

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

/-- Logical identity retained when a concrete runtime layout receives an
internal name. Arguments are closed model types, never runtime storage. -/
structure ModelOrigin where
  name : String
  arguments : List ProofKernel.Term := []
  deriving Repr, Inhabited

structure StructDecl where
  name : String
  sharedReference : Bool := false
  mutableReference : Bool := false
  modelOrigin : Option ModelOrigin := none
  linkage : Linkage := .internal
  fields : List (String × Ty)
  copy : Bool := false
  plain : Bool := false
  /-- An explicit enclosing !Discard obligation, independent of fields. -/
  linear : Bool := false
  /-- Implements `Drop`: `Discard` whatever its fields are
  (`values.drop.discharges`). -/
  drops : Bool := false
  /-- Erased proof-field propositions, checked when the struct is packed. -/
  invariants : List Term := []
  deriving Repr, Inhabited

structure EnumDecl where
  name : String
  modelOrigin : Option ModelOrigin := none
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

structure DeedParam where
  name : String
  mode : Mode
  ty : DeedType
  deriving Repr, Inhabited

/-- Need ports scope over the logical arguments. Give ports also scope over
the logical results, whose types may mention earlier results. -/
structure DeedContract where
  domains : List ProofKernel.Term
  /-- The prefix of domains supplied by a generic call's checked indices.
  Each name binds that exact value inside the body. -/
  indexInputs : List String := []
  needs : List DeedParam
  /-- Whole shared permissions, after the primitive inputs in the call operands.
  Their checked logical fields extend the input telescope in declaration order. -/
  sharedRecords : List (String × Ty) := []
  /-- Packed permissions whose custody the callee takes. -/
  ownedRecords : List (String × Ty) := []
  /-- Packed permissions borrowed exclusively by the callee. -/
  mutableRecords : List (String × Ty) := []
  /-- Explicit inputs whose types may depend on logical record fields. -/
  postRecordDomains : List ProofKernel.Term := []
  results : List ProofKernel.Term := []
  gives : List DeedType
  /-- Packed permissions transferred to the caller after primitive results. -/
  recordGives : List Ty := []
  /-- Names of logical result binders used by the returned records. -/
  recordResultIndices : List (String × Nat) := []
  deriving Repr, Inhabited

def DeedContract.hasRecordInputs (contract : DeedContract) : Bool :=
  !contract.sharedRecords.isEmpty || !contract.ownedRecords.isEmpty || !contract.mutableRecords.isEmpty

/-- Arguments for a checked implementation certificate. They are not part of
its public predicate and cannot add caller obligations. -/
structure ProofArguments where
  models : List Ty := []
  evidence : List TraitApplication := []
  deriving Repr, Inhabited

structure TypedPostcondition where
  /-- Types whose logical models instantiate the closed predicate/certificate.
  Substitution retains these arguments through specialization. -/
  models : List Ty := []
  /-- Full trait applications whose checked logical witnesses instantiate the
  predicate/certificate. Model-type equality never identifies these witnesses. -/
  evidence : List TraitApplication := []
  /-- Closed predicate over entry parameter models, then the result model. -/
  condition : ProofKernel.Term
  /-- Certificate for the obligation derived from this function's actual body. -/
  proof : ProofKernel.Term
  /-- None reuses the predicate arguments; some uses this private proof scope. -/
  proofArguments : Option ProofArguments := none
  /-- Closed predicate over entry parameter models, checked at every call. -/
  requirement : Option ProofKernel.Term := none
  /-- Concrete integer formals whose entry ranges the body certificate uses.
  Keep the positions fixed when instantiating an abstract declaration. -/
  entryRangeParameters : List Nat := []
  /-- A parameter position and a nonempty path of physical record field positions. -/
  entryRangeFields : List (Nat × List Nat) := []
  deriving Repr, Inhabited

/-- A function. `needs` and `gives` list permissions; `needsP` and `givesP`
list propositions. Each may mention parameter names and the logical
parameters `lparams`; `gives` and `givesP` may also mention `result` and,
for a parameter `x` taken by `&mut`, `final x`. `body = none` is a trusted
primitive. -/
inductive Intrinsic where
  | readSharedRef | borrowSharedRef | beginSharedLifetime | endSharedLifetime
  | borrowMutableRef | beginMutableLifetime | endMutableLifetime | freezeMutableRef
  deriving BEq, Repr

structure FnDecl where
  name : String
  trusted : Option String := none
  intrinsic : Option Intrinsic := none
  permissionStep : Bool := false
  deedContract : Option DeedContract := none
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
  typedPostcondition : Option TypedPostcondition := none
  body : Option Stmt := none
  deriving Inhabited

/-- Templates are checked under these parameters and bounds, before instances
are chosen. Both compilation profiles consume the same checked body. -/
structure GenericFnDecl where
  parameters : List TypeParameter := []
  bounds : List TraitApplication := []
  equalities : List (Ty × Ty) := []
  definition : FnDecl
  logical : Bool := false
  deriving Inhabited

/-- What a type is a right to (`types.owner`). -/
inductive Right where
  /-- no permission -/
  | nothing
  /-- a permission other than the next two: to its type arguments -/
  | arguments
  /-- `Claim<K, I, S, i>`, to what the state `S` names -/
  | state
  /-- `Holding<S, K, x>` or `Taken<S, K, O, x>`, which don't say -/
  | stake
  /-- the system's handle to something that runs, such as a started thread: to
  what that gives in the end, each type argument -/
  | handle
  deriving Repr, BEq, Inhabited

/-- The traits by which a claim to memory says what it owns (`types.owner`,
`corp.send`). -/
structure OwnerTraits where
  over : String := "Over"
  named : String := "Of"
  sole : String := "Sole"
  still : String := "Still"
  exact : String := "Exact"
  sendOnly : String := "SendOnly"
  deriving Repr, BEq, Inhabited

structure GenericStructDecl where
  /-- `std::marker::OneThread` (`types.class.send`) -/
  oneThread : Bool := false
  right : Right := .nothing
  parameters : List TypeParameter := []
  indices : List String := []
  bounds : List TraitApplication := []
  definition : StructDecl
  deriving Inhabited

structure GenericEnumDecl where
  parameters : List TypeParameter := []
  indices : List String := []
  bounds : List TraitApplication := []
  /-- Explicit enclosing !Discard, independent of conditional field classes. -/
  linear : Bool := false
  definition : EnumDecl
  deriving Inhabited

/-- Identity and classes of an erased nominal permission record. Its
fields are checked by the deed ledger and have no runtime layout. -/
structure GenericPermissionDecl where
  name : String
  parameters : List TypeParameter := []
  indices : List String := []
  discard : Bool := false
  bounds : List TraitApplication := []
  layout : Option PermissionRecordLayout := none
  deriving Inhabited

structure AssociatedDecl where
  name : String
  indices : List String := []
  copy : Bool := false
  discard : Bool := true
  /-- not marked `?Send` (`types.class.send`) -/
  send : Bool := true
  bounds : List TraitApplication := []
  deriving Repr, BEq, Inhabited

structure TraitDecl where
  name : String
  /-- `Self` is not marked `?Send` (`types.class.send`) -/
  send : Bool := true
  /-- This declaration supplies the checked laws used by charter primitives. -/
  charter : Bool := false
  charterAsset : Option String := none
  /-- Closed checked type of this trait's erased logical witness. -/
  logicalInterface : Option ProofKernel.Term := none
  /-- Model binders named by Self or an ordinary trait parameter. -/
  logicalModels : List String := []
  /-- After the model binders, pass the structural snapshot type of Self. -/
  logicalSelfSnapshot : Bool := false
  parameters : List TypeParameter := []
  indices : List String := []
  bounds : List TraitApplication := []
  associated : List AssociatedDecl := []
  members : List GenericFnDecl := []
  /-- `Typed` (`logic.typeid`): met by a type's structure, not by
  implementations. -/
  typed : Bool := false
  deriving Inhabited

structure AssociatedDefinition where
  name : String
  indices : List String := []
  value : Ty
  deriving Repr, BEq, Inhabited

structure ImplDecl where
  name : String
  /-- Checked logical implementation; no runtime dictionary storage. -/
  logicalWitness : Option ProofKernel.Term := none
  parameters : List TypeParameter := []
  indices : List String := []
  application : TraitApplication
  bounds : List TraitApplication := []
  equalities : List (Ty × Ty) := []
  associated : List AssociatedDefinition := []
  members : List GenericFnDecl := []
  deriving Inhabited

/-- A static's initializer is a closed logical value. -/
structure StaticDecl where
  name : String
  ty : Ty
  init : Term
  isMut : Bool := false
  deriving Repr, Inhabited

/-- What every instance of a declaration reaches: `OneThread`, some of its
parameters by position, and associated types of what it is given. -/
structure Reached where
  oneThread : Bool := false
  parameters : List Nat := []
  projections : List Ty := []
  deriving Repr, BEq, Inhabited

structure Program where
  /-- What each generic struct reaches (`Generics.withReached`). Without it
  `Send` is not asked of any type: nothing here has to stay on one thread. -/
  reached : Option (List (String × Reached)) := none
  ownerTraits : OwnerTraits := {}
  pointerBits : Option Nat := none
  /-- Independently checked pure logical definitions; never runtime entries. -/
  logicalDefinitions : List ProofKernel.Definition := []
  genericFns : List GenericFnDecl := []
  genericStructs : List GenericStructDecl := []
  genericEnums : List GenericEnumDecl := []
  genericPermissions : List GenericPermissionDecl := []
  traits : List TraitDecl := []
  impls : List ImplDecl := []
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
