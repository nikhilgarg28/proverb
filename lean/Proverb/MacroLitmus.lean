/-
Macro uses with the verdicts `macro.use.expansion` requires, and random
macros and uses on which the cheap check is held to the oracle.

The litmus cases are the core forms of the package cases in
`litmus-packages/macros/` about evaluation and ownership: an argument
bound once, placed twice, held across another argument, and the hygiene
cases. Each states the verdict of the expansion, and the cheap check must
give it or send the use to expansion.
-/
import Proverb.Macro

namespace Proverb.MacroLitmus
open Proverb Proverb.Litmus Proverb.Macro

/-- The caller's locals: two tickets and a number. -/
def before : List Stmt :=
  [letv "t0" Ticket (call "mint" []), letv "t1" Ticket (call "mint" []), letv "n" u32 (.use (.nat 5))]

def redeem (x : String) : Stmt := letv s!"{x}.r" .unit (call "redeem" [.val (mv x)])

/-- An argument that spends the caller's `t0`. -/
def spendT0 : Argument := { body := [letv "o" .unit (call "redeem" [.val (mv "t0")])], out := "o", ty := .unit }
/-- An argument that spends `t1`. -/
def spendT1 : Argument := { body := [letv "o" .unit (call "redeem" [.val (mv "t1")])], out := "o", ty := .unit }
/-- An argument that moves `t0` out. -/
def moveT0 : Argument := { body := [letv "o" Ticket (.use (mv "t0"))], out := "o", ty := Ticket }
def copyN : Argument := { body := [letv "o" u32 (.use (cp "n"))], out := "o", ty := u32 }

/-- `{ let x = $e; .. }`: an argument bound once. -/
def boundOnce : Macro := { params := [.unit], body := .place 0 "x" }
/-- `$e; $e`: an argument placed twice. -/
def placedTwice : Macro := { params := [.unit], body := .seq (.place 0 "x") (.place 0 "y") }
/-- `{ let saved = $first; $second; spend(saved) }` -/
def hold : Macro := { params := [Ticket, .unit], body := .seq (.place 0 "saved") (.seq (.place 1 "s") (.core (redeem "saved"))) }
/-- A template that declares `n`, the caller's name, and uses its own. -/
def shadows : Macro := { params := [u32], body := .seq (.core (letv "n" u32 (.use (.nat 1)))) (.seq (.place 0 "x") (.core (letv "z" u32 (.prim "add" (cp "n") (cp "x"))))) }
/-- An argument placed in one branch only. -/
def branchy : Macro := { params := [.unit], body := .seq (.core (letv "c" .bool (.use (.bool true)))) (.ite "c" (.place 0 "x") (.core .skip)) }
/-- A template that leaves the caller before placing its argument. -/
def leaves : Macro := { params := [.unit], body := .seq (.core retU) (.place 0 "x") }

structure Case where
  name : String
  m : Macro
  u : Use
  /-- the verdict of the expansion -/
  expected : Bool

def cases : List Case := [
  { name := "bound-once", m := boundOnce, expected := true,
    u := { args := [spendT0], before := before, after := [redeem "t1"] } },
  { name := "placed-twice", m := placedTwice, expected := false,
    u := { args := [spendT0], before := before, after := [redeem "t1"] } },
  { name := "held-across-argument", m := hold, expected := false,
    u := { args := [moveT0, spendT0], before := before, after := [redeem "t1"] } },
  { name := "held-then-unrelated", m := hold, expected := true,
    u := { args := [moveT0, spendT1], before := before, after := [] } },
  { name := "local-does-not-capture", m := shadows, expected := true,
    u := { args := [copyN], before := before, after := [redeem "t0", redeem "t1"] } },
  { name := "argument-type", m := boundOnce, expected := false,
    u := { args := [copyN], before := before, after := [redeem "t0", redeem "t1"] } },
  { name := "placed-in-one-branch", m := branchy, expected := false,
    u := { args := [spendT0], before := before, after := [redeem "t1"] } },
  { name := "template-leaves", m := leaves, expected := false,
    u := { args := [spendT0], before := before, after := [redeem "t1"] } } ]

/-- Each case: the oracle's verdict is the one stated, and the compiler's
verdict is the oracle's. -/
def runCase (c : Case) : Bool × String :=
  let o := oracle c.m c.u
  let v := verdict c.m (definitionCheck c.m) c.u
  let route := repr (cheap c.m (definitionCheck c.m) c.u)
  (o == c.expected && v == o,
   s!"{if o == c.expected && v == o then "ok  " else "FAIL"} {c.name}: expansion {o}, compiler {v} by {route}")

/-! ## Random macros and uses -/

open Proverb.Fuzz (pick)

structure G where
  seed : Nat
  next : Nat := 0

def G.rand (g : G) (n : Nat) : Nat × G :=
  let s := (g.seed * 1103515245 + 12345) % 2147483648
  ((s / 65536) % (max n 1), { g with seed := s })

def G.name (g : G) (pre : String) : String × G := (s!"{pre}{g.next}", { g with next := g.next + 1 })

def types : List Ty := [.unit, u32, Ticket]

/-- What a template does with a value it took: a ticket is spent, unless
the template forgets to, which plants a leak. -/
def consume (g : G) (x : String) (t : Ty) : TStmt × G :=
  let (forget, g) := g.rand 9
  if t == Ticket && forget != 0 then (.core (redeem x), g) else (.core .skip, g)

/-- One piece of template: a placement, a ticket of its own, a branch, a
loop, a statement that leaves, or a local named like the caller's. -/
partial def piece (g : G) (arity : Nat) (params : List Ty) (depth : Nat) : TStmt × G :=
  let (kind, g) := g.rand (if depth == 0 then 4 else 7)
  match kind with
  | 0 | 1 =>
      let (k, g) := g.rand arity
      let (x, g) := g.name "x"
      let (c, g) := consume g x (params.getD k .unit)
      (.seq (.place k x) c, g)
  | 2 =>
      let (t, g) := g.name "own"
      (.core (.seq (letv t Ticket (call "mint" [])) (redeem t)), g)
  | 3 => (.core (letv "n" u32 (.use (.nat 9))), g)
  | 4 =>
      let (c, g) := g.name "c"
      let (b, g) := g.rand 2
      let (a, g) := piece g arity params (depth - 1)
      let (e, g) := piece g arity params (depth - 1)
      (.seq (.core (letv c .bool (.use (.bool (b == 0))))) (.ite c a e), g)
  | 5 =>
      let (l, g) := g.name "l"
      let (a, g) := piece g arity params (depth - 1)
      (.loop l (.seq a (.core (.brk l))), g)
  | _ => (.core retU, g)

partial def pieces (g : G) (arity : Nat) (params : List Ty) : Nat → List TStmt × G
  | 0 => ([], g)
  | n + 1 =>
      let (p, g) := piece g arity params 2
      let (ps, g) := pieces g arity params n
      (p :: ps, g)

def seqT : List TStmt → TStmt
  | [] => .core .skip
  | [p] => p
  | p :: ps => .seq p (seqT ps)

/-- An argument of a type: pure (a literal, a copy of the caller's number,
a ticket of its own) or touching the caller's tickets. -/
def argument (g : G) (t : Ty) : Argument × G :=
  let (kind, g) := g.rand 3
  if t == Ticket then
    match kind with
    | 0 => ({ body := [letv "o" Ticket (call "mint" [])], out := "o", ty := Ticket }, g)
    | 1 => ({ body := [letv "o" Ticket (.use (mv "t0"))], out := "o", ty := Ticket }, g)
    | _ => ({ body := [letv "o" Ticket (.use (mv "t1"))], out := "o", ty := Ticket }, g)
  else if t == u32 then
    match kind with
    | 0 => ({ body := [letv "o" u32 (.use (.nat 3))], out := "o", ty := u32 }, g)
    | _ => (copyN, g)
  else
    match kind with
    | 0 => ({ body := [letv "o" .unit (.use .unit)], out := "o", ty := .unit }, g)
    | 1 => (spendT0, g)
    | _ => (spendT1, g)

def genCase (seed : Nat) : Macro × Use :=
  let g : G := { seed := seed * 7919 + 13 }
  let (arity, g) := g.rand 3
  let arity := arity + 1
  let (params, g) := (List.range arity).foldl (fun (ts, g) _ =>
    let (i, g) := g.rand 3
    (ts ++ [pick types i], g)) ([], g)
  let (n, g) := g.rand 4
  let (body, g) := pieces g arity params (n + 1)
  let m : Macro := { params := params, body := seqT body }
  -- arguments, sometimes of the wrong type
  let (args, g) := params.foldl (fun (as, g) t =>
    let (wrong, g) := g.rand 8
    let (i, g) := g.rand 3
    let (a, g) := argument g (if wrong == 0 then pick types i else t)
    (as ++ [a], g)) ([], g)
  -- what the caller does after: spend each ticket, or not
  let (s0, g) := g.rand 3
  let (s1, _) := g.rand 3
  let after := (if s0 != 0 then [redeem "t0"] else []) ++ (if s1 != 0 then [redeem "t1"] else [])
  (m, { args := args, before := before, after := after })

structure Tally where
  accepted : Nat := 0
  rejected : Nat := 0
  expanded : Nat := 0
  /-- the cheap check accepted and the expansion is rejected: unsound -/
  unsound : List Nat := []
  /-- the cheap check rejected and the expansion is accepted: imprecise -/
  imprecise : List Nat := []
  deriving Inhabited

def fuzz (count : Nat) : Tally := Id.run do
  let mut t : Tally := {}
  for seed in [0:count] do
    let (m, u) := genCase seed
    let o := oracle m u
    match cheap m (definitionCheck m) u with
    | .accept =>
        t := { t with accepted := t.accepted + 1 }
        if !o then t := { t with unsound := t.unsound ++ [seed] }
    | .reject =>
        t := { t with rejected := t.rejected + 1 }
        if o then t := { t with imprecise := t.imprecise ++ [seed] }
    | .expand => t := { t with expanded := t.expanded + 1 }
  t

end Proverb.MacroLitmus
