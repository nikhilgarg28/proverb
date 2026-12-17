/-
RFC 0080, slice 0: a throwaway prototype of permissions as ordinary structs.

It models only what the RFC's five test cases need: places with an owned
or moved state, struct literals and destructuring sealed by file
(`perm.struct`), calls whose `needs` entries are found by type among the
live locals (`fn.contract.entries`), `Phantom` and `Fungible` declared on
structs (`types.class.phantom`), linear (`!Discard`) values, erased
functions (`fn.erase`) and the erasure of `Phantom` values and erased
calls (`erase.phantom`). There is no permission category anywhere: the
`Alive`, `Deed`, `PointsTo` and `Budget` below are plain structs and
plain (trusted) functions, as `std` will declare them.

Type indices are variables or literals only (D20). Nothing here is
imported by the model; it is checked by `lean Proverb/Proto80.lean`, and
every case is a `#guard` that runs as the file is checked.
-/
namespace Proto80

abbrev Name := String

/-- A logical index: a variable or a literal, never another expression (D20). -/
inductive LT where
  | var (x : Name)
  | lit (n : Nat)
  deriving DecidableEq, Repr

inductive Ty where
  | unit
  | u32
  | adt (s : Name) (idx : List LT)
  | ref (excl : Bool) (t : Ty)
  deriving DecidableEq, Repr

structure Field where
  name : Name
  ty : Ty
  priv : Bool

structure StructDecl where
  name : Name
  file : Name
  params : List Name
  fields : List Field
  /-- `#[derive(Phantom)]` asked for. -/
  phantom : Bool
  /-- `Discard`: dropping a value is fine. `false` is a linear type. -/
  discard : Bool
  /-- Has a `Drop` implementation with an effect. -/
  hasDrop : Bool
  /-- Implements `Fungible`, whose law `same` is taken as proved. -/
  fungible : Bool

inductive Arg where
  | mv (x : Name)
  | shr (x : Name)
  | excl (x : Name)
  deriving Repr

inductive Stmt where
  /-- `x = S<idx> { fields from these locals, in order }` -/
  | build (x : Name) (s : Name) (idx : List LT) (from_ : List Name)
  /-- `let S { .. } = x`, binding the fields to these names. -/
  | open_ (x : Name) (binds : List Name)
  /-- `out.. = f<idx>(args)`; `needs` entries are found by type. -/
  | call (f : Name) (idx : List LT) (args : List Arg) (out : List Name)
  | drop (x : Name)
  /-- A loop, which an erased function may not contain. -/
  | loop_ (body : List Stmt)
  /-- Returns these locals as the function's results. -/
  | ret (xs : List Name)
  deriving Repr

structure FnDecl where
  name : Name
  file : Name
  lparams : List Name
  params : List (Name × Ty)
  needs : List Ty
  results : List Ty
  /-- `#[attr(Erase)]`. -/
  erase : Bool
  /-- A bodyless trusted function of `std`. -/
  trusted : Bool
  body : List Stmt

structure Program where
  structs : List StructDecl
  fns : List FnDecl

abbrev M := Except String

def LT.subst (σ : List (Name × LT)) : LT → LT
  | .var x => (σ.lookup x).getD (.var x)
  | t => t

def Ty.subst (σ : List (Name × LT)) : Ty → Ty
  | .adt s idx => .adt s (idx.map (LT.subst σ))
  | .ref e t => .ref e (t.subst σ)
  | t => t

def Program.struct? (P : Program) (s : Name) : Option StructDecl :=
  P.structs.find? (·.name == s)

def Program.fn? (P : Program) (f : Name) : Option FnDecl :=
  P.fns.find? (·.name == f)

/-- `types.class.phantom`: no runtime representation. A stored reference is
a pointer, so it is not `Phantom` (D13). -/
def Program.isPhantom (P : Program) : Nat → Ty → Bool
  | _, .unit => true
  | _, .u32 => false
  | _, .ref _ _ => false
  | 0, _ => false
  | n + 1, .adt s _ =>
    match P.struct? s with
    | some d => d.phantom && d.fields.all (fun f => P.isPhantom n f.ty)
    | none => false

def Program.phantom (P : Program) (t : Ty) : Bool := P.isPhantom 8 t

def Program.discard (P : Program) : Ty → Bool
  | .adt s _ => match P.struct? s with
    | some d => d.discard
    | none => true
  | _ => true

def Program.hasDrop (P : Program) : Ty → Bool
  | .adt s _ => match P.struct? s with
    | some d => d.hasDrop
    | none => false
  | _ => false

def Program.copyable : Ty → Bool
  | .unit | .u32 => true
  | .ref false _ => true
  | _ => false

/-- `fn.contract.entries`: an entry's type is `Fungible`. -/
def Program.fungible (P : Program) : Ty → Bool
  | .ref _ t => P.fungible t
  | .adt s _ => match P.struct? s with
    | some d => d.fungible
    | none => false
  | .unit => true
  | .u32 => false

/-! ## Declarations -/

def checkStruct (P : Program) (d : StructDecl) : M Unit := do
  if d.phantom then
    for f in d.fields do
      unless P.phantom f.ty do
        throw s!"P0264: `Phantom` derived for {d.name}, whose field `{f.name}` has a runtime type"
  if d.fungible && !d.phantom && d.fields.any (fun f => f.ty == .u32) then
    -- A runtime field is allowed only when a proof pins it; the prototype
    -- has no proof fields, so it refuses runtime data in a Fungible struct.
    throw s!"{d.name}: `Fungible` needs every value to be the same"

/-! ## Bodies -/

structure Local where
  name : Name
  ty : Ty
  live : Bool

structure St where
  locals : List Local
  deriving Inhabited

def St.find (S : St) (x : Name) : M Local :=
  match S.locals.find? (·.name == x) with
  | some l => if l.live then pure l else throw s!"P0310: `{x}` is used after its value is moved out"
  | none => throw s!"`{x}` is not in scope"

def St.kill (S : St) (x : Name) : St :=
  { locals := S.locals.map (fun l => if l.name == x then { l with live := false } else l) }

def St.bind (S : St) (x : Name) (t : Ty) : St :=
  { locals := ⟨x, t, true⟩ :: S.locals.filter (·.name != x) }

/-- Takes a local by move: a copyable one stays live. -/
def St.take (S : St) (x : Name) : M (Ty × St) := do
  let l ← S.find x
  pure (l.ty, if Program.copyable l.ty then S else S.kill x)

/-- Finds a live local of type `t` for a `needs` entry. Several may match;
any one serves, because the type is `Fungible`. -/
def St.lookup (S : St) (t : Ty) : M Unit :=
  let want := match t with | .ref _ u => u | u => u
  if S.locals.any (fun l => l.live && l.ty == want) then pure ()
  else throw s!"P0224: no value of the needed type in scope"

structure Cx where
  P : Program
  self : FnDecl

def sealed (cx : Cx) (d : StructDecl) : M Unit :=
  if d.fields.any (·.priv) && d.file != cx.self.file then
    throw s!"P0204: {d.name} has a private field, visible only in {d.file}"
  else pure ()

mutual
def stmt (cx : Cx) (S : St) : Stmt → M St
  | .build x s idx from_ => do
    let some d := cx.P.struct? s | throw s!"no struct {s}"
    sealed cx d
    unless d.params.length == idx.length do throw s!"{s}: wrong number of indices"
    unless d.fields.length == from_.length do throw s!"P0205: {s} built with the wrong fields"
    let σ := d.params.zip idx
    let mut S := S
    for (f, y) in d.fields.zip from_ do
      let (t, S') ← S.take y
      unless t == f.ty.subst σ do throw s!"field `{f.name}` of {s} has the wrong type"
      S := S'
    pure (S.bind x (.adt s idx))
  | .open_ x binds => do
    let l ← S.find x
    let .adt s idx := l.ty | throw s!"`{x}` is not a struct"
    let some d := cx.P.struct? s | throw s!"no struct {s}"
    sealed cx d
    unless d.fields.length == binds.length do throw s!"P0205: {s} taken apart with the wrong fields"
    if cx.self.erase && d.hasDrop then
      throw s!"P0265: erased {cx.self.name} takes apart a {s}, which has a `Drop` implementation"
    let σ := d.params.zip idx
    let S := S.kill x
    pure ((d.fields.zip binds).foldl (fun S (f, y) => S.bind y (f.ty.subst σ)) S)
  | .call f idx args out => do
    let some g := cx.P.fn? f | throw s!"no function {f}"
    if cx.self.erase && !(g.erase || g.trusted) then
      throw s!"P0265: erased {cx.self.name} calls {f}, which is not erased"
    unless g.lparams.length == idx.length do throw s!"{f}: wrong number of indices"
    unless g.params.length == args.length do throw s!"{f}: wrong number of arguments"
    let σ := g.lparams.zip idx
    let mut S := S
    for ((_, pt), a) in g.params.zip args do
      let want := pt.subst σ
      match a with
      | .mv y =>
        let (t, S') ← S.take y
        unless t == want do throw s!"P0200: argument `{y}` of {f} has the wrong type"
        S := S'
      | .shr y | .excl y =>
        let l ← S.find y
        let e := match a with | .excl _ => true | _ => false
        unless Ty.ref e l.ty == want do throw s!"P0200: argument `&{y}` of {f} has the wrong type"
    for n in g.needs do
      S.lookup (n.subst σ)
    unless g.results.length == out.length do throw s!"{f}: wrong number of results"
    pure ((g.results.zip out).foldl (fun S (t, y) => S.bind y (t.subst σ)) S)
  | .drop x => do
    let l ← S.find x
    unless cx.P.discard l.ty do throw s!"P0311: `{x}` is linear and is never consumed"
    if cx.self.erase && cx.P.hasDrop l.ty then
      throw s!"P0265: erased {cx.self.name} drops `{x}`, whose `Drop` implementation runs"
    pure (S.kill x)
  | .loop_ body => do
    if cx.self.erase then throw s!"P0265: erased {cx.self.name} has a loop"
    stmts cx S body
  | .ret xs => do
    unless xs.length == cx.self.results.length do throw s!"{cx.self.name}: wrong number of results"
    let mut S := S
    for (x, t) in xs.zip cx.self.results do
      let (u, S') ← S.take x
      unless u == t do throw s!"P0200: result `{x}` of {cx.self.name} has the wrong type"
      S := S'
    pure S

def stmts (cx : Cx) (S : St) : List Stmt → M St
  | [] => pure S
  | s :: ss => do stmts cx (← stmt cx S s) ss
end

def checkFn (P : Program) (g : FnDecl) : M Unit := do
  for n in g.needs do
    unless P.fungible n do
      throw s!"P0266: a `needs` entry of {g.name} is not `Fungible`"
  if g.erase then
    for (x, t) in g.params do
      unless P.phantom t || (match t with | .ref _ u => P.phantom u | _ => false) do
        throw s!"P0265: erased {g.name} takes `{x}`, which has a runtime type"
    for t in g.results do
      unless P.phantom t do throw s!"P0265: erased {g.name} returns a runtime type"
  if g.trusted then return
  let cx : Cx := ⟨P, g⟩
  let S0 : St := { locals := g.params.map (fun (x, t) => ⟨x, t, true⟩) }
  let S ← stmts cx S0 g.body
  for l in S.locals do
    if l.live && !P.discard l.ty then
      throw s!"P0311: `{l.name}` is linear and is never consumed"

def check (P : Program) : M Unit := do
  for d in P.structs do checkStruct P d
  for g in P.fns do checkFn P g

def ok (P : Program) : Bool := (check P).toBool

/-- The error text, to test which rule refuses a program. -/
def err (P : Program) : String :=
  match check P with
  | .error e => e
  | .ok _ => ""

/-! ## Erasure (`erase.phantom`, `fn.erase`)

A `Phantom` value, parameter or result is removed, and so is every call
of an erased function. What is left is the runtime program. -/

def eraseStmt (P : Program) (S : List (Name × Ty)) : Stmt → List Stmt
  | .build x s idx from_ => if P.phantom (.adt s idx) then [] else [.build x s idx from_]
  | .open_ x binds => match S.lookup x with
    | some t => if P.phantom t then [] else [.open_ x binds]
    | none => [.open_ x binds]
  | .call f idx args out => match P.fn? f with
    | some g => if g.erase then [] else
        let keep := (g.params.zip args).filter (fun ((_, t), _) =>
          !(P.phantom t || (match t with | .ref _ u => P.phantom u | _ => false)))
        [.call f idx (keep.map (·.2)) out]
    | none => [.call f idx args out]
  | .drop x => match S.lookup x with
    | some t => if P.phantom t then [] else [.drop x]
    | none => [.drop x]
  | .loop_ b => [.loop_ b]
  | .ret xs => [.ret xs]

/-! ## The standard library pieces, as ordinary structs -/

def sealF : Field := ⟨"_seal", .unit, true⟩

/-- `std::lifetime`: `struct Alive<k: Lifetime> { _seal: () }`. -/
def alive : StructDecl :=
  { name := "Alive", file := "lifetime", params := ["k"], fields := [sealF],
    phantom := true, discard := false, hasDrop := false, fungible := true }

def aliveK : Ty := .adt "Alive" [.var "k"]

def lifetimeFns : List FnDecl := [
  { name := "begin", file := "lifetime", lparams := ["k"], params := [], needs := [],
    results := [aliveK], erase := true, trusted := true, body := [] },
  { name := "end_", file := "lifetime", lparams := ["k"], params := [("a", aliveK)], needs := [],
    results := [], erase := true, trusted := true, body := [] },
  -- `fn peek<k>(..) -> u32 needs(&Alive<k>)`: a runtime read under the lifetime.
  { name := "peek", file := "lifetime", lparams := ["k"], params := [], needs := [.ref false aliveK],
    results := [.u32], erase := false, trusted := true, body := [] } ]

/-! ## Case 1: `Alive<k>` borrowed, consumed, then refused -/

def case1 (lateUse : Bool) : Program :=
  { structs := [alive],
    fns := lifetimeFns ++ [
      { name := "main", file := "main", lparams := ["k"], params := [], needs := [], results := [],
        erase := false, trusted := false,
        body := [
          .call "begin" [.var "k"] [] ["a"],
          .call "peek" [.var "k"] [] ["x"],          -- found by type: `a`
          .call "end_" [.var "k"] [.mv "a"] [] ]
          ++ (if lateUse then [.call "peek" [.var "k"] [] ["y"]] else []) } ] }

#guard ok (case1 false)
#guard (err (case1 true)).startsWith "P0224"
-- Erased, `main` keeps only the two runtime reads: no `Alive` is left.
#guard (match (case1 true).fn? "main" with
  | some g => (g.body.flatMap (eraseStmt (case1 true) [("a", aliveK)])).length == 2
  | none => false)

/-! ## Case 2: two `Budget`s with different balances

`Budget` has runtime state, so two of them can differ: it is not
`Fungible`, and a function may not ask for one by type. Two `Alive<k>`
in scope are fine: any one serves, because every value is the same. -/

def budget : StructDecl :=
  { name := "Budget", file := "credits", params := ["pool"],
    fields := [⟨"left", .u32, true⟩],
    phantom := false, discard := true, hasDrop := false, fungible := false }

def case2Budget : Program :=
  { structs := [budget],
    fns := [
      { name := "spend", file := "main", lparams := ["pool"], params := [],
        needs := [.ref true (.adt "Budget" [.var "pool"])], results := [],
        erase := false, trusted := true, body := [] } ] }

def case2TwoAlive : Program :=
  { structs := [alive],
    fns := lifetimeFns ++ [
      { name := "main", file := "main", lparams := ["k"], params := [], needs := [], results := [],
        erase := false, trusted := false,
        body := [
          .call "begin" [.var "k"] [] ["a"],
          .call "begin" [.var "k"] [] ["b"],
          .call "peek" [.var "k"] [] ["x"],
          .call "end_" [.var "k"] [.mv "a"] [],
          .call "peek" [.var "k"] [] ["y"],          -- `b` still serves
          .call "end_" [.var "k"] [.mv "b"] [] ] } ] }

#guard (err case2Budget).startsWith "P0266"
#guard ok case2TwoAlive

/-! ## Case 3: a fractional `PointsTo` over a cell that owns a resource

The cell holds a linear `Res`, so its full `PointsTo<p, 2>` is linear too:
it must be given back by `free`, never dropped. Halves read; only the
whole writes. Fractions are literals (D20): 2 is the whole, 1 a half. -/

def res : StructDecl :=
  { name := "Res", file := "main", params := [], fields := [⟨"id", .u32, false⟩],
    phantom := false, discard := false, hasDrop := false, fungible := false }

def pointsTo : StructDecl :=
  { name := "PointsTo", file := "mem", params := ["p", "frac"], fields := [sealF],
    phantom := true, discard := false, hasDrop := false, fungible := false }

def pt (f : LT) : Ty := .adt "PointsTo" [.var "p", f]

def memFns : List FnDecl := [
  { name := "alloc", file := "mem", lparams := ["p"], params := [("v", .adt "Res" [])], needs := [],
    results := [pt (.lit 2)], erase := false, trusted := true, body := [] },
  { name := "free", file := "mem", lparams := ["p"], params := [("w", pt (.lit 2))], needs := [],
    results := [.adt "Res" []], erase := false, trusted := true, body := [] },
  { name := "split", file := "mem", lparams := ["p"], params := [("w", pt (.lit 2))], needs := [],
    results := [pt (.lit 1), pt (.lit 1)], erase := true, trusted := true, body := [] },
  { name := "join", file := "mem", lparams := ["p"], params := [("a", pt (.lit 1)), ("b", pt (.lit 1))],
    needs := [], results := [pt (.lit 2)], erase := true, trusted := true, body := [] },
  { name := "read", file := "mem", lparams := ["p", "f"], params := [("r", .ref false (pt (.var "f")))],
    needs := [], results := [.u32], erase := false, trusted := true, body := [] },
  { name := "write", file := "mem", lparams := ["p"], params := [("w", .ref true (pt (.lit 2)))],
    needs := [], results := [], erase := false, trusted := true, body := [] },
  { name := "consume", file := "main", lparams := [], params := [("r", .adt "Res" [])], needs := [],
    results := [], erase := false, trusted := true, body := [] } ]

def case3 (tail : List Stmt) : Program :=
  { structs := [res, pointsTo],
    fns := memFns ++ [
      { name := "main", file := "main", lparams := ["p"], params := [("v", .adt "Res" [])],
        needs := [], results := [], erase := false, trusted := false,
        body := [
          .call "alloc" [.var "p"] [.mv "v"] ["w"],
          .call "split" [.var "p"] [.mv "w"] ["h1", "h2"],
          .call "read" [.var "p", .lit 1] [.shr "h1"] ["x"] ] ++ tail } ] }

def rejoinAndFree : List Stmt := [
  .call "join" [.var "p"] [.mv "h1", .mv "h2"] ["w2"],
  .call "write" [.var "p"] [.excl "w2"] [],
  .call "free" [.var "p"] [.mv "w2"] ["r"],
  .call "consume" [] [.mv "r"] [] ]

#guard ok (case3 rejoinAndFree)
-- Writing through a half is refused.
#guard (err (case3 [.call "write" [.var "p"] [.excl "h1"] []])).startsWith "P0200"
-- Dropping a half loses part of the resource's ownership.
#guard (err (case3 [.drop "h1"])).startsWith "P0311"
-- Rejoined but never freed: the whole is linear, so the `Res` cannot leak.
#guard (err (case3 [.call "join" [.var "p"] [.mv "h1", .mv "h2"] ["w2"]])).startsWith "P0311"

/-! ## Case 4: a `Deed` made outside its module -/

def deed : StructDecl :=
  { name := "Deed", file := "perm", params := ["C", "asset", "stake"], fields := [sealF],
    phantom := true, discard := false, hasDrop := false, fungible := false }

def deedTy : Ty := .adt "Deed" [.var "C", .var "a", .var "v"]

def mkUnit : Stmt := .call "unit" [] [] ["u"]

def unitFn : FnDecl :=
  { name := "unit", file := "prelude", lparams := [], params := [], needs := [], results := [.unit],
    erase := true, trusted := true, body := [] }

def case4 (forgeIn : Name) : Program :=
  { structs := [deed],
    fns := [unitFn,
      { name := "create", file := forgeIn, lparams := ["C", "a", "v"], params := [], needs := [],
        results := [deedTy], erase := true, trusted := false,
        body := [mkUnit, .build "d" "Deed" [.var "C", .var "a", .var "v"] ["u"], .ret ["d"]] } ] }

-- `std::perm` makes one (D19: the defining module is trusted).
#guard ok (case4 "perm")
#guard (err (case4 "main")).startsWith "P0204"

/-! ## Case 5: an erased function over a type with an effectful `Drop` -/

def noisy : StructDecl :=
  { name := "Noisy", file := "main", params := [], fields := [⟨"tag", .unit, false⟩],
    phantom := true, discard := true, hasDrop := true, fungible := false }

def quiet : StructDecl :=
  { name := "Quiet", file := "main", params := [], fields := [⟨"tag", .unit, false⟩],
    phantom := true, discard := true, hasDrop := false, fungible := false }

def case5 (s : Name) : Program :=
  { structs := [noisy, quiet],
    fns := [
      { name := "ghost", file := "main", lparams := [], params := [("n", .adt s [])], needs := [],
        results := [], erase := true, trusted := false, body := [.drop "n"] } ] }

#guard (err (case5 "Noisy")).startsWith "P0265"
#guard ok (case5 "Quiet")

/-! ## The declaration checks themselves -/

def badPhantom : Program :=
  { structs := [{ name := "Ticket", file := "main", params := [], fields := [⟨"count", .u32, false⟩],
                  phantom := true, discard := true, hasDrop := false, fungible := false }],
    fns := [] }

#guard (err badPhantom).startsWith "P0264"

def erasedRuntimeParam : Program :=
  { structs := [], fns := [
      { name := "spin", file := "main", lparams := [], params := [("n", .u32)], needs := [], results := [],
        erase := true, trusted := false, body := [] } ] }

#guard (err erasedRuntimeParam).startsWith "P0265"

end Proto80
