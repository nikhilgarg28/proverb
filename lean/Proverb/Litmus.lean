/-
Litmus programs written directly in the core, each with the verdict the
specification requires. An accepted program is also run: it must not reach
a stuck state. A rejected program is run too, to show what the checker
prevented.
-/
import Proverb.Check
import Proverb.Dyn

namespace Proverb.Litmus
open Proverb

def u32 : Ty := .int 32
def ptrT : Ty := .ptr u32
def mv (n : String) : Operand := .move (.loc n)
def cp (n : String) : Operand := .copy (.loc n)
def tv (n : String) : Term := .var n
/-- The cell identity is stable; `.value` is state of the permission. -/
def PointsTo (p : Term) : Ty := .perm "PointsTo" p
def eq (a b : Term) : Term := Term.mk2 "eq" a b
def lt (a b : Term) : Term := Term.mk2 "lt" a b
def add (a b : Term) : Term := Term.mk2 "add" a b
def Uninit (t : Term) : Ty := .perm "Uninit" t
def Ticket : Ty := .named "Ticket"
def Box : Ty := .named "Box"
def Res : Ty := .named "Res"

/-- `var x: t; x := r` -/
def letv (x : String) (t : Ty) (r : RVal) : Stmt := .seq (.var x t) (.assign (.loc x) r)
def call (f : String) (args : List Arg) (largs : List LArg := []) (binds : List String := []) : RVal :=
  .call f args largs binds
def retU : Stmt := .ret .unit []
/-- A branch on a bool: `case o of { true => t | false => e }`. -/
def ite (o : Operand) (t e : Stmt) : Stmt := .caseE o (.cons "true" [] t (.cons "false" [] e .nil))
/-- `let h := t` for a proposition the model's search proves. -/
def prove (p : Term) : Stmt := .let_ "h" p
/-- A call of `std`'s `assert`. -/
def assertS (o : Operand) : Stmt := .seq (letv "_assert" .unit (call "assert" [.val o])) (.end_ "_assert")
def el (x : String) (i : Ix) : Place := .elem (.loc x) i
def proj (t : Term) (f : String) : Term := t.proj f
def idx (t : Term) (i : Term) : Term := Term.mk2 "index" t i

/-- `assert` of `std`, with its checked body (ops.assert). -/
def assertFn : FnDecl := {
  name := "assert", params := [⟨"c", .val, .bool⟩], givesP := [tv "c"],
  body := some (ite (cp "c") retU .abort) }

/-- The declarations of `std::lifetime` for a type `t` named `n`, in this
monomorphic model: the lending views, the references, the scopes' `enter`
and `exit`, and the accessors that read and write through a reference. All
are trusted declarations. `outer` are the logical indices `t` itself has. -/
def lifetimeDecls (n : String) (t : Ty) (outer : List String := []) : List StructDecl × List FnDecl :=
  let o := outer.map tv
  let lending := Ty.indexed s!"Lending_{n}" o
  let lendingMut := Ty.indexed s!"LendingMut_{n}" o
  let ref (k : Term) := Ty.indexed s!"Ref_{n}" (k :: o)
  let refMut (k : Term) := Ty.indexed s!"RefMut_{n}" (k :: o)
  let alive (k : Term) := Ty.perm "Alive" k
  ( [ { name := s!"Lending_{n}", fields := [], plain := true },
      { name := s!"LendingMut_{n}", fields := [], plain := true },
      { name := s!"Ref_{n}", fields := [], copy := true, plain := true },
      { name := s!"RefMut_{n}", fields := [], plain := true } ],
    [ { name := s!"lend.{n}", trusted := some "view a held place for shared lending", params := [⟨"x", .shr, t⟩], lparams := outer, retMode := .shr, ret := lending },
      { name := s!"lend_mut.{n}", trusted := some "view a held place for exclusive lending", params := [⟨"x", .mut, t⟩], lparams := outer, retMode := .mut, ret := lendingMut },
      { name := s!"Lending.enter.{n}", trusted := some "lend the held shared place under a fresh lifetime", params := [⟨"self", .shr, lending⟩], lparams := outer, lresults := ["k"],
        ret := ref (tv "k"), gives := [("alive", alive (tv "k"))] },
      { name := s!"Lending.exit.{n}", trusted := some "end the lifetime before releasing the shared hold", params := [⟨"self", .shr, lending⟩], lparams := "k" :: outer,
        needs := [⟨"alive", .val, alive (tv "k")⟩] },
      { name := s!"LendingMut.enter.{n}", trusted := some "lend the held exclusive place under a fresh lifetime", params := [⟨"self", .shr, lendingMut⟩], lparams := outer, lresults := ["k"],
        ret := refMut (tv "k"), gives := [("alive", alive (tv "k"))] },
      { name := s!"LendingMut.exit.{n}", trusted := some "end the lifetime before releasing the exclusive hold", params := [⟨"self", .shr, lendingMut⟩], lparams := "k" :: outer,
        needs := [⟨"alive", .val, alive (tv "k")⟩] },
      { name := s!"Ref.deref.{n}", trusted := some "read the referent while the shared lifetime is alive", params := [⟨"r", .val, ref (tv "k")⟩], lparams := "k" :: outer,
        needs := [⟨"a", .shr, alive (tv "k")⟩], retMode := .shr, ret := t },
      { name := s!"RefMut.deref.{n}", trusted := some "open the referent while the exclusive lifetime is alive", params := [⟨"r", .val, refMut (tv "k")⟩], lparams := "k" :: outer,
        needs := [⟨"a", .shr, alive (tv "k")⟩], retMode := .mut, ret := t } ] )

def scopesFor (n : String) : List (String × String) :=
  [(s!"Lending.enter.{n}", s!"Lending.exit.{n}"), (s!"LendingMut.enter.{n}", s!"LendingMut.exit.{n}")]

def refT (n : String) (k : Term) : Ty := .indexed s!"Ref_{n}" [k]

/-- `using r = x.lend()`: a hold of `x` by the accessor `lend`, and the
scope entered on it (elab.hold). The hold is named `e`. -/
def usingShr (n e r x alive : String) : List Stmt := [
  .holdCall e s!"lend.{n}" [.shr (.loc x)] [] [],
  .enter r s!"Lending.enter.{n}" e [alive] ]
/-- The end of that scope: `exit` with the token, then the release. -/
def endShr (n e alive : String) : List Stmt := [
  letv (e ++ "_exit") .unit (call s!"Lending.exit.{n}" [.shr (.loc e)] [.own alive]),
  .end_ (e ++ "_exit"), .release e ]
/-- `using r = x.lend_mut()`: the accessor's hold of `x` is held again by
`&` for the scope. -/
def usingMut (n e r x alive : String) : List Stmt := [
  .holdCall e s!"lend_mut.{n}" [.mut (.loc x)] [] [],
  .hold (e ++ "_s") .shr (.loc e),
  .enter r s!"LendingMut.enter.{n}" (e ++ "_s") [alive] ]
def endMut (n e alive : String) : List Stmt := [
  letv (e ++ "_exit") .unit (call s!"LendingMut.exit.{n}" [.shr (.loc (e ++ "_s"))] [.own alive]),
  .end_ (e ++ "_exit"), .release (e ++ "_s"), .release e ]
/-- A read through the reference `r` with the token `alive`, into `v`. -/
def readRef (n v r alive : String) : List Stmt := [
  .holdCall (v ++ "_at") s!"Ref.deref.{n}" [.val (cp r)] [.shr alive] [],
  letv v u32 (.use (cp (v ++ "_at"))),
  .release (v ++ "_at") ]

def lifeU32 := lifetimeDecls "u32" u32
def lifeTicket := lifetimeDecls "Ticket" Ticket

/-- The declarations every test shares: one-cell memory, a linear ticket,
`assert`, and the lifetime library for `u32` and `Ticket`. -/
def base : Program := {
  structs := [
    { name := "Ticket", fields := [], linear := true },
    { name := "Box", fields := [("p", ptrT), ("val", u32), ("own", PointsTo (tv "p"))], invariants := [eq ((tv "own").proj "value") (tv "val")] } ]
    ++ lifeU32.1 ++ lifeTicket.1,
  enums := [ { name := "Res", variants := [("Ok", []), ("Err", [Ticket])] } ],
  perms := [("PointsTo", true), ("Uninit", true), ("Alive", true)],
  scopes := scopesFor "u32" ++ scopesFor "Ticket",
  fns := lifeU32.2 ++ lifeTicket.2 ++ [assertFn,
    { name := "alloc", trusted := some "allocate an uninitialized cell", ret := ptrT, gives := [("u", Uninit (tv "result"))] },
    { name := "init", trusted := some "initialize an owned cell", params := [⟨"p", .val, ptrT⟩, ⟨"x", .val, u32⟩],
      needs := [⟨"u", .val, Uninit (tv "p")⟩], gives := [("pt", PointsTo (tv "p"))], givesP := [eq ((tv "pt").proj "value") (tv "x")] },
    { name := "read", trusted := some "read an initialized cell under its permission", params := [⟨"p", .val, ptrT⟩],
      needs := [⟨"pt", .shr, PointsTo (tv "p")⟩], ret := u32, givesP := [eq (tv "result") ((tv "pt").proj "value")] },
    { name := "take", trusted := some "take the value from an owned initialized cell", params := [⟨"p", .val, ptrT⟩],
      needs := [⟨"pt", .val, PointsTo (tv "p")⟩],
      ret := u32, gives := [("u", Uninit (tv "p"))], givesP := [eq (tv "result") ((tv "pt").proj "value")] },
    -- reads through a reference of any lifetime, given that lifetime's token
    { name := "get", params := [⟨"r", .val, refT "u32" (tv "k")⟩], lparams := ["k"],
      needs := [⟨"a", .shr, .perm "Alive" (tv "k")⟩], ret := u32,
      body := some (blk (readRef "u32" "v" "r" "a" ++ [.ret (mv "v") []])) },
    -- returns the reference it was given, at the same lifetime
    { name := "same", params := [⟨"r", .val, refT "u32" (tv "k")⟩], lparams := ["k"],
      ret := refT "u32" (tv "k"), body := some (.ret (.move (.loc "r")) []) },
    -- returns its argument; its contract says nothing, so the result is unknown to the checker
    { name := "opaque", params := [⟨"x", .val, u32⟩], ret := u32, body := some (.ret (.move (.loc "x")) []) },
    { name := "free", trusted := some "free an owned uninitialized cell", params := [⟨"p", .val, ptrT⟩], needs := [⟨"u", .val, Uninit (tv "p")⟩] },
    { name := "mint", trusted := some "test ledger creates one ticket", ret := Ticket },
    { name := "redeem", trusted := some "test ledger consumes one ticket", params := [⟨"t", .val, Ticket⟩] } ] }

def withFns (fs : List FnDecl) : Program := { base with fns := base.fns ++ fs }
def mainFn (ret : Ty) (body : List Stmt) : FnDecl := { name := "main", ret := ret, body := some (blk body) }
def prog (ret : Ty) (body : List Stmt) : Program := withFns [mainFn ret body]

/-- The lifetime library for `Ref<k0, u32>`, to lend a reference. -/
def lifeRef := lifetimeDecls "Ref_u32" (refT "u32" (tv "k0")) ["k0"]

def withLife (decls : List StructDecl × List FnDecl) (scopes : List (String × String)) (ret : Ty)
    (body : List Stmt) : Program :=
  { base with
    structs := base.structs ++ decls.1, fns := base.fns ++ decls.2 ++ [mainFn ret body],
    scopes := base.scopes ++ scopes }

structure Test where
  name : String
  rule : String
  accept : Bool
  /-- what running `main` must give, when it matters -/
  run : Option Outcome := none
  prog : Program

def allocInit (p u pt : String) (n : Nat) : List Stmt := [
  letv p ptrT (call "alloc" [] [] [u]),
  letv (p ++ "_r") .unit (call "init" [.val (cp p), .val (.nat n)] [.own u] [pt]) ]

def makeBox : FnDecl := { name := "make", ret := Box, body := some (blk (
  allocInit "p" "u" "pt" 5 ++ [
  .var "b" Box,
  .assign (.field "b" "p") (.use (mv "p")),
  .assign (.field "b" "val") (.use (.nat 5)),
  .put (.field "b" "own") "pt",
  .pack "b",
  .ret (mv "b") [] ])) }

def destroyBox : FnDecl := { name := "destroy", params := [⟨"b", .val, Box⟩], ret := u32, body := some (blk [
  .unpack "b",
  .take "k" (.field "b" "own"),
  letv "p" ptrT (.use (.move (.field "b" "p"))),
  letv "w" u32 (call "take" [.val (cp "p")] [.own "k"] ["u"]),
  letv "r" .unit (call "free" [.val (cp "p")] [.own "u"]),
  .ret (mv "w") [] ]) }

def recip : FnDecl := { name := "recip", params := [⟨"d", .val, u32⟩], needsP := [lt (.nat 0) (tv "d")], ret := u32, body := some (blk [
    letv "r" u32 (.prim "div" (.nat 100) (cp "d")),
    .ret (mv "r") [] ]) }

def bump : FnDecl := { name := "bump", params := [⟨"x", .mut, u32⟩], givesP := [eq (tv "final x") (add (tv "x") (.nat 1))], body := some (blk [
  letv "t" u32 (.prim "add" (mv "x") (.nat 1)),
  .assign (.loc "x") (.use (mv "t")),
  retU ]) }

def fail : FnDecl := { name := "fail", params := [⟨"t", .val, Ticket⟩], ret := Res, body := some (blk [
  letv "r" Res (.enum "Res" "Err" [mv "t"]),
  .ret (mv "r") [] ]) }

/-- Finite u32 bits and proved shift/remainder boundaries (ops.int.bits, ops.split). -/
def integerTests : List Test :=
  let values : List (String × String × Nat × Nat × Nat) := [
    ("remainder of the largest u32", "mod", 4294967295, 31, 3),
    ("remainder by one", "mod", 4294967295, 1, 0),
    ("left shift discards high bits", "shl32", 4294967295, 1, 4294967294),
    ("left shift into the top bit", "shl32", 1, 31, 2147483648),
    ("left shift can discard every bit", "shl32", 2147483648, 1, 0),
    ("right shift inserts zero bits", "shr32", 2147483648, 31, 1),
    ("left shift by zero", "shl32", 4294967295, 0, 4294967295),
    ("right shift by zero", "shr32", 4294967295, 0, 4294967295),
    ("integer bitwise and", "band", 2863311530, 1431655765, 0),
    ("integer bitwise or", "bor", 2863311530, 1431655765, 4294967295),
    ("integer bitwise xor", "bxor", 4294967295, 2147483648, 2147483647)]
  let good := values.map fun (name,op,x,y,want) =>
    { name, rule := if op == "mod" then "ops.split" else "ops.int.bits", accept := true, run := some (.returned (toString want)),
      prog := prog u32 [letv "r" u32 (.prim op (.nat x) (.nat y)),
        prove (eq (tv "r") (.nat want)), .ret (cp "r") []] : Test }
  let bad := [("mod",0), ("shl32",32), ("shr32",32), ("shl32",33), ("shr32",4294967295)] |>.map fun (op,count) =>
    { name := s!"{op} rejects count {count}", rule := "ops.split", accept := false,
      prog := prog u32 [letv "r" u32 (.prim op (.nat 1) (.nat count)), .ret (cp "r") []] : Test }
  let bools := ["band", "bor", "bxor"].flatMap fun op =>
    [false,true].flatMap fun x => [false,true].map fun y =>
      let want := if op == "band" then x && y else if op == "bor" then x || y else x != y
      { name := s!"{op} on bool {x} {y}", rule := "ops.int.bits", accept := true,
        run := some (.returned (toString want)),
        prog := prog .bool [letv "r" .bool (.prim op (.bool x) (.bool y)),
          prove (eq (tv "r") (.bool want)), .ret (cp "r") []] : Test }
  let bounds := [32,33].map fun divisor =>
    { name := s!"remainder by {divisor} supplies its exact result bound", rule := "ops.result-facts",
      accept := divisor == 32, run := if divisor == 32 then some (.returned "2147483648") else none,
      prog := withFns [
        { name := "shiftRemainder", params := [⟨"x", .val, u32⟩], ret := u32,
          body := some (blk [letv "count" u32 (.prim "mod" (cp "x") (.nat divisor)),
            letv "r" u32 (.prim "shl32" (.nat 1) (cp "count")), .ret (cp "r") []]) },
        mainFn u32 [letv "r" u32 (call "shiftRemainder" [.val (.nat 63)]), .ret (cp "r") []]] : Test }
  good ++ bad ++ bools ++ bounds ++ [
    { name := "a shift proof describes the count before mutation", rule := "ops.split", accept := false,
      prog := prog u32 [letv "n" u32 (.use (.nat 31)),
        letv "ok" .bool (.prim "lt" (cp "n") (.nat 32)), assertS (cp "ok"),
        .assign (.loc "n") (.use (.nat 32)),
        letv "r" u32 (.prim "shl32" (.nat 1) (cp "n")), .ret (cp "r") []] },
    { name := "a shift requires the strict bound", rule := "ops.split", accept := false,
      prog := prog u32 [letv "n" u32 (.use (.nat 32)),
        letv "ok" .bool (.prim "lt" (cp "n") (.nat 33)), assertS (cp "ok"),
        letv "r" u32 (.prim "shr32" (.nat 1) (cp "n")), .ret (cp "r") []] },
    { name := "bitwise integer result cannot be a bool", rule := "core.check.prim", accept := false,
      prog := prog .bool [letv "r" .bool (.prim "band" (.nat 1) (.nat 1)), .ret (cp "r") []] },
    { name := "bool operands cannot be shifted", rule := "core.check.prim", accept := false,
      prog := prog .bool [letv "r" .bool (.prim "shl32" (.bool true) (.bool false)), .ret (cp "r") []] }]

/-- Every width/sign, including resolved target widths, with boundary mistakes. -/
def wideIntegerTests : List Test :=
  [8,16,32,64,128].flatMap fun bits => [false,true].flatMap fun signed =>
  (if bits == 32 || bits == 64 then [false,true] else [false]).flatMap fun target =>
    let ty := if target then Ty.targetInt bits signed else if signed then .sint bits else .int bits
    let operand := if target then Operand.targetInteger bits signed else Operand.integer bits signed
    let suffix := s!"{if signed then "i" else "u"}{bits}"
    let low : Int := if signed then -(2 ^ (bits-1)) else 0
    let high : Int := (if signed then 2 ^ (bits-1) else 2 ^ bits) - 1
    let samples : List (String × Int × Int × Int) := [
      ("add", 20, 22, 42), ("sub", high, 1, high-1), ("mul", 6, 7, 42),
      ("div", if signed then -43 else 43, 2, if signed then -21 else 21),
      ("mod", if signed then -43 else 43, 2, if signed then -1 else 1),
      ("shl", high, 1, if signed then -2 else high-1),
      ("shr", if signed then -3 else high, 1, if signed then -2 else high/2),
      ("band", high, 1, 1), ("bor", low, high, if signed then -1 else high),
      ("bxor", high, high, 0)]
    let good := samples.map fun (op,x,y,want) =>
      { name := s!"wide {suffix} target {target} {op}", rule := "ops.int.bits", accept := true,
        run := some (.returned (toString want)),
        prog := prog ty [letv "r" ty (.prim (op ++ "_" ++ suffix) (operand x)
          (if op == "shl" || op == "shr" then .nat y.toNat else operand y)),
          prove (eq (tv "r") (Term.ofInt want)), .ret (cp "r") []] : Test }
    let overflow := [("add",high,1),("sub",low,1),("mul",high,2)] ++
      (if signed then [("div",low,-1)] else [])
    let aborts := overflow.map fun (op,x,y) =>
      { name := s!"wide {suffix} target {target} {op} overflow", rule := "ops.split", accept := true,
        run := some .aborted,
        prog := prog ty [letv "r" ty (.prim (op ++ "_" ++ suffix) (operand x) (operand y)), .ret (cp "r") []] : Test }
    let bad := [("mod",low,0),("shl",1,Int.ofNat bits),("shr",1,Int.ofNat bits)] ++
      (if signed then [("mod",low,-1)] else [])
    good ++ aborts ++ bad.map fun (op,x,y) =>
      { name := s!"wide {suffix} target {target} rejects {op} {y}", rule := "ops.split", accept := false,
        prog := prog ty [letv "r" ty (.prim (op ++ "_" ++ suffix) (operand x)
          (if op == "shl" || op == "shr" then .nat y.toNat else operand y)), .ret (cp "r") []] : Test }

def integerSignatureTests : List Test :=
  [ ("add_i8", Operand.integer 8 false 1, Operand.integer 8 false 1, Ty.int 8),
    ("add_u8", .integer 16 false 1, .integer 16 false 1, .int 16),
    ("add_i64", .integer 64 true 1, .integer 64 false 1, .sint 64),
    ("shl_i8", .integer 8 true 1, .integer 8 true 1, .sint 8),
    ("shr_u64", .integer 64 false 1, .integer 64 false 1, .int 64),
    ("shl_u08", .integer 8 false 1, .nat 1, .int 8) ].map fun (op,x,y,ty) =>
      { name := s!"integer tag rejects mismatched operands {op}", rule := "core.check.prim", accept := false,
        prog := prog ty [letv "r" ty (.prim op x y), .ret (cp "r") []] : Test }

def primitiveTests : List Test := integerSignatureTests ++ wideIntegerTests ++ integerTests ++ [
  { name := "arithmetic on bool is not a primitive", rule := "core.check.prim", accept := false,
    prog := prog .bool [letv "x" .bool (.prim "add" (.bool true) (.bool false)), .ret (cp "x") []] },
  { name := "an unknown runtime primitive", rule := "core.check.prim", accept := false,
    prog := prog u32 [letv "x" u32 (.prim "mystery" (.nat 1) (.nat 2)), .ret (cp "x") []] },
  { name := "a runtime literal outside u32", rule := "core.check.prim", accept := false,
    prog := prog u32 [.ret (.nat 4294967296) []] },
  { name := "the largest runtime u32 literal", rule := "core.check.prim", accept := true,
    run := some (.returned "4294967295"), prog := prog u32 [.ret (.nat 4294967295) []] },
  { name := "inequality returns a bool", rule := "core.check.prim", accept := true,
    run := some (.returned "true"),
    prog := prog .bool [letv "x" .bool (.prim "ne" (.nat 1) (.nat 2)), .ret (cp "x") []] },
  { name := "inequality does not return an integer", rule := "core.check.prim", accept := false,
    prog := prog u32 [letv "x" u32 (.prim "ne" (.nat 1) (.nat 2)), .ret (cp "x") []] },
  { name := "equality on bool", rule := "core.check.prim", accept := true,
    run := some (.returned "false"),
    prog := prog .bool [letv "x" .bool (.prim "eq" (.bool true) (.bool false)), .ret (cp "x") []] },
  { name := "subtraction underflow aborts", rule := "core.check.prim", accept := true,
    run := some .aborted,
    prog := prog u32 [letv "x" u32 (.prim "sub" (.nat 0) (.nat 1)), .ret (cp "x") []] },
  { name := "multiplication overflow aborts", rule := "core.check.prim", accept := true,
    run := some .aborted,
    prog := prog u32 [letv "x" u32 (.prim "mul" (.nat 65536) (.nat 65536)), .ret (cp "x") []] }
]

def pairProgram (body : List Stmt) : Program := { base with
  structs := base.structs ++ [{ name := "Pair", fields := [("a", u32), ("b", u32)], copy := true, plain := true }],
  fns := base.fns ++ [bump, mainFn u32 body] }

private def fieldlessLinearMatch (abandon explicit : Bool) (value := 42) : Program :=
  let ty := Ty.named "LinearTicket"
  let consume := .caseE (mv "ticket")
    (.cons "Standing" [] (.ret (.nat value) []) (.cons "Seat" ["kept"] (.ret (mv "kept") []) .nil))
  let standing := if abandon then .ret (.nat value) [] else consume
  let inspect := .casePlace .moveBound (.loc "ticket")
    (.cons "Standing" [] standing (.cons "Seat" ["row"] (.ret (mv "row") []) .nil))
  { enums := [{name := "LinearTicket",variants := [("Standing",[]),("Seat",[u32])]}],
    fns := [mainFn u32 [letv "ticket" ty (.enum "LinearTicket" "Standing" []),
      if explicit then consume else inspect]] }

def generatedFieldlessLinearMatch (seed : Nat) : Program × Bool :=
  let abandon := seed % 3 == 1
  let explicit := seed % 3 == 2
  (fieldlessLinearMatch abandon explicit (seed / 3 + 1), !abandon)

private def fieldlessLinearTests : List Test := [
  { name := "a fieldless constructor arm keeps its explicitly linear place", rule := "core.check.case",
    accept := true, prog := fieldlessLinearMatch false false, run := some (.returned "42") },
  { name := "a fieldless constructor arm cannot abandon its explicitly linear place", rule := "core.check.case",
    accept := false, prog := fieldlessLinearMatch true false },
  { name := "an explicit whole enum move can consume a fieldless linear value", rule := "core.check.case",
    accept := true, prog := fieldlessLinearMatch false true, run := some (.returned "42") }]

def loweringTests : List Test := fieldlessLinearTests ++ [
  { name := "a struct literal and a borrowed field", rule := "core.check.call", accept := true,
    run := some (.returned "5"), prog := pairProgram [
      letv "pair" (.named "Pair") (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      .unpack "pair", letv "unit" .unit (call "bump" [.mut (.field "pair" "a")]),
      .pack "pair", .ret (.copy (.field "pair" "a")) []] },
  { name := "an empty runtime struct literal", rule := "core.check.end", accept := true,
    run := some (.returned "()"), prog := prog .unit [
      letv "t" Ticket (.struct "Ticket" []), .destruct "t", .end_ "t", retU] },
  { name := "an enum arm with no runtime payload", rule := "core.check.case", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      letv "r" Res (.enum "Res" "Ok" []),
      .caseE (mv "r") (.cons "Ok" [] (.ret (.nat 7) [])
        (.cons "Err" ["ticket"] (blk [letv "u" .unit (call "redeem" [.val (mv "ticket")]), .ret (.nat 9) []]) .nil))] },
  { name := "two borrowed enum tag reads preserve a linear payload", rule := "core.check.case", accept := true,
    run := some (.returned "42"), prog := {
      structs := [{name := "Ticket", fields := [], linear := true}],
      enums := [{name := "Res", variants := [("Ok",[]),("Err",[Ticket])]}],
      fns := [mainFn u32 [
        letv "t" Ticket (.struct "Ticket" []), letv "r" Res (.enum "Res" "Err" [mv "t"]),
        .var "seen" u32,
        .casePlace .shr (.loc "r") (.cons "Ok" [] .abort (.cons "Err" [] .skip .nil)),
        .casePlace .mut (.loc "r") (.cons "Err" [] (.assign (.loc "seen") (.use (.nat 42)))
          (.cons "Ok" [] .abort .nil)),
        .caseE (mv "r") (.cons "Ok" [] .abort (.cons "Err" ["kept"] (blk [.destruct "kept", .end_ "kept"]) .nil)),
        .ret (cp "seen") []]]} },
  { name := "a selected enum arm transfers its linear payload", rule := "core.check.case", accept := true,
    run := some (.returned "42"), prog := {
      structs := [{name := "Ticket", fields := [], linear := true}],
      enums := [{name := "Res", variants := [("Ok",[]),("Err",[Ticket])]}],
      fns := [mainFn u32 [
        letv "t" Ticket (.struct "Ticket" []), letv "r" Res (.enum "Res" "Err" [mv "t"]),
        .casePlace .moveBound (.loc "r") (.cons "Ok" [] .abort (.cons "Err" ["t1"]
          (blk [.destruct "t1", .end_ "t1", .ret (.nat 42) []]) .nil))]]} },
  { name := "an enum payload move makes its parent unavailable", rule := "core.check.case", accept := false,
    prog := prog u32 [letv "t" Ticket (call "mint" []), letv "r" Res (.enum "Res" "Err" [mv "t"]),
      .casePlace .moveBound (.loc "r") (.cons "Ok" [] .abort (.cons "Err" ["t1"]
        (.casePlace .shr (.loc "r") (.cons "Ok" [] .abort (.cons "Err" [] .abort .nil))) .nil))] },
  { name := "a borrowed enum case cannot bind a linear payload by value", rule := "core.check.case", accept := false,
    prog := prog u32 [letv "t" Ticket (.struct "Ticket" []), letv "r" Res (.enum "Res" "Err" [mv "t"]),
      .casePlace .shr (.loc "r") (.cons "Ok" [] .abort (.cons "Err" ["forged"] .abort .nil))] },
  { name := "an enum case cannot upgrade a shared borrow", rule := "core.check.case", accept := false,
    prog := withFns [{
      name := "inspect", params := [⟨"r", .shr, Res⟩], ret := u32,
      body := some (.casePlace .mut (.loc "r") (.cons "Ok" [] (.ret (.nat 0) []) (.cons "Err" [] (.ret (.nat 1) []) .nil)))}] },
  { name := "a duplicate enum case cannot cover a missing variant", rule := "core.check.case", accept := false,
    prog := prog u32 [letv "t" Ticket (call "mint" []), letv "r" Res (.enum "Res" "Err" [mv "t"]),
      .caseE (mv "r") (.cons "Ok" [] (.ret (.nat 7) [])
        (.cons "Ok" [] (.ret (.nat 8) []) .nil))] },
  { name := "an exhaustive enum case rejects an additional duplicate arm", rule := "core.check.case", accept := false,
    prog := prog u32 [letv "r" Res (.enum "Res" "Ok" []),
      .caseE (mv "r") (.cons "Ok" [] (.ret (.nat 7) [])
        (.cons "Err" ["ticket"] (blk [letv "u" .unit (call "redeem" [.val (mv "ticket")]), .ret (.nat 9) []])
          (.cons "Ok" [] (.ret (.nat 8) []) .nil)))] },
  { name := "nested references retain their runtime addresses", rule := "life.lend", accept := true,
    run := some (.returned "5"), prog := withLife lifeRef (scopesFor "Ref_u32") u32 ([
      letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      usingShr "Ref_u32" "ee" "rr" "r" "b" ++ [
      .holdCall "w" "Ref.deref.Ref_u32" [.val (cp "rr")] [.shr "b"] [],
      .holdCall "v" "Ref.deref.u32" [.val (cp "w")] [.shr "a"] [],
      letv "n" u32 (.use (cp "v")),
      .release "v", .release "w"] ++
      endShr "Ref_u32" "ee" "b" ++ endShr "u32" "e" "a" ++ [.ret (cp "n") []]) },
  { name := "a local introduced by both branches", rule := "core.check.join", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      ite (.bool true) (letv "x" u32 (.use (.nat 7))) (letv "x" u32 (.use (.nat 9))),
      .ret (cp "x") []] },
  { name := "only the returning branch introduces a local", rule := "core.check.join", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      ite (.bool true) (letv "x" u32 (.use (.nat 7))) (.ret (.nat 9) []),
      .ret (cp "x") []] },
  { name := "a local name reused with another type", rule := "core.check.end", accept := true,
    run := some (.returned "true"), prog := prog .bool [
      letv "x" u32 (.use (.nat 7)), .end_ "x", letv "x" .bool (.use (.bool true)), .ret (cp "x") []] },
  { name := "a local introduced before a loop exit", rule := "core.check.loop", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      .loop "L" (blk [letv "x" u32 (.use (.nat 7)), .brk "L"]), .ret (cp "x") []] },
  { name := "unreachable statements have no runtime effect", rule := "core.dyn.steps", accept := true,
    run := some (.returned "7"), prog := prog u32 [.ret (.nat 7) [], .abort] },
  { name := "an assertion that succeeds", rule := "ops.assert", accept := true,
    run := some (.returned "7"), prog := prog u32 [assertS (.bool true), .ret (.nat 7) []] },
  { name := "explicit abort", rule := "core.dyn.steps", accept := true,
    run := some .aborted, prog := prog .unit [.abort] }
]

def externIdentity : FnDecl := {
  name := "foreign_identity", linkage := .exported "proverb_identity",
  params := [⟨"x", .val, u32⟩], ret := u32, body := some (.ret (cp "x") []) }

def externProgram (f : FnDecl) : Program := withFns [f, mainFn u32 [
  letv "answer" u32 (.use (.nat 7)), .ret (cp "answer") []]]

def guardedDivision (wrong : Bool := false) : FnDecl :=
  { name := "guarded", linkage := .exported "guarded", params := [⟨"x", .val, u32⟩], ret := u32,
    body := some (blk [
      letv "zero" .bool (.prim "eq" (cp "x") (.nat 0)),
      ite (cp "zero")
        (if wrong then blk [letv "r" u32 (.prim "div" (.nat 100) (cp "x")), .ret (mv "r") []] else .ret (.nat 0) [])
        (if wrong then .ret (.nat 0) [] else blk [letv "r" u32 (.prim "div" (.nat 100) (cp "x")), .ret (mv "r") []]) ]) }

def foreignTests : List Test := [
  { name := "an explicit extern guard establishes inequality", rule := "core.check.case", accept := true,
    run := some (.returned "20"), prog := withFns [guardedDivision, mainFn u32 [
      letv "r" u32 (call "guarded" [.val (.nat 5)]), .ret (mv "r") [] ]] },
  { name := "an explicit extern guard handles zero", rule := "core.check.case", accept := true,
    run := some (.returned "0"), prog := withFns [guardedDivision, mainFn u32 [
      letv "r" u32 (call "guarded" [.val (.nat 0)]), .ret (mv "r") [] ]] },
  { name := "the zero branch does not establish inequality", rule := "core.check.case", accept := false,
    prog := withFns [guardedDivision true, mainFn .unit [retU]] },
  { name := "a standalone published struct and aliases", rule := "trust.abi", accept := true,
    prog := { (prog u32 [.ret (.nat 7) []]) with
      structs := base.structs ++ [{ name := "Pair", linkage := .exported "ProverbPair", copy := true, plain := true, fields := [("value", u32), ("flag", .bool)] }],
      typeExports := [("ProverbCount", u32), ("ProverbAlias", .named "Pair")] } },
  { name := "nested extern types qualify recursively", rule := "trust.abi", accept := true,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Outer"⟩], ret := .named "Outer", body := some (.ret (cp "x") []) }) with structs := base.structs ++ [
      { name := "Inner", linkage := .c, copy := true, plain := true, fields := [("value", u32)] },
      { name := "Outer", linkage := .exported "ProverbOuter", copy := true, plain := true, fields := [("inner", .named "Inner")] }] } },
  { name := "a scalar struct still needs extern opt in", rule := "trust.abi", accept := false,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Pair"⟩], body := some (.ret (.copy (.field "x" "value")) []) }) with
      structs := base.structs ++ [{ name := "Pair", copy := true, plain := true, fields := [("value", u32)] }] } },
  { name := "a named scalar foreign export", rule := "trust.abi", accept := true,
    prog := externProgram externIdentity },
  { name := "a private C callback", rule := "trust.abi.callback", accept := true,
    prog := externProgram { externIdentity with linkage := .c } },
  { name := "an extern function with a pure postcondition", rule := "trust.abi", accept := true,
    prog := externProgram { externIdentity with givesP := [.bool true] } },
  { name := "a void foreign export", rule := "trust.abi", accept := true,
    prog := externProgram { externIdentity with params := [], ret := .unit, body := some retU } },
  { name := "a private extern with logical parameters", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with linkage := .c, lparams := ["k"] } },
  { name := "an extern with a true needs proposition", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with needsP := [.bool true] } },
  { name := "an extern with a permission need", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with needs := [⟨"own", .shr, .perm "K" (.nat 0)⟩] } },
  { name := "an extern with a borrowed argument", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with params := [⟨"x", .mut, u32⟩] } },
  { name := "an extern with a pointer argument", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with params := [⟨"x", .val, ptrT⟩], body := some (.ret (.nat 0) []) } },
  { name := "an extern with nested permission fields", rule := "trust.abi", accept := false,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Outer"⟩], body := some (.ret (.nat 0) []) }) with structs := base.structs ++ [
        { name := "Inner", linkage := .c, copy := true, plain := true, fields := [("proof", .perm "K" (.nat 0))] },
        { name := "Outer", linkage := .c, copy := true, plain := true, fields := [("inner", .named "Inner")] }] } },
  { name := "an extern with a linear runtime argument", rule := "trust.abi", accept := false,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Linear"⟩], ret := .named "Linear", body := some (.ret (mv "x") []) }) with
      structs := base.structs ++ [{ name := "Linear", linkage := .c, copy := true, plain := false, fields := [("value", u32)] }] } },
  { name := "an extern cannot return a permission", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with gives := [("own", .perm "K" (.nat 0))], body := some .abort } },
  { name := "an extern cannot return a pointer", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with ret := ptrT, body := some .abort } },
  { name := "an empty runtime aggregate is not a foreign value", rule := "trust.abi", accept := false,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Empty"⟩], body := some (.ret (.nat 0) []) }) with
      structs := base.structs ++ [{ name := "Empty", linkage := .c, fields := [], copy := true, plain := true }] } },
  { name := "an extern scalar struct by value", rule := "trust.abi", accept := true,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Pair"⟩], body := some (.ret (.copy (.field "x" "value")) []) }) with
      structs := base.structs ++ [{ name := "Pair", linkage := .exported "ProverbPair", copy := true, plain := true, fields := [("value", u32), ("flag", .bool)] }] } },
  { name := "a named export requires a body", rule := "trust.abi", accept := false,
    prog := externProgram { externIdentity with body := none } } ]

def pairT : Ty := .named "Pair"
def pairDecl : StructDecl := { name := "Pair", fields := [("a", u32), ("b", u32)], copy := true, plain := true }

/-- Returns its argument; its contract says nothing about the result. -/
def opaqueBool : FnDecl := {
  name := "opaque_bool", params := [⟨"x", .val, .bool⟩], ret := .bool,
  body := some (.ret (.move (.loc "x")) []) }

def doubleFn : FnDecl := { name := "double", params := [⟨"x", .val, u32⟩], ret := u32, body := some (blk [
  letv "r" u32 (.prim "mul" (mv "x") (.nat 2)), .ret (mv "r") [] ]) }

/-- `std::mem::replace`, with its checked body. -/
def replaceFn : FnDecl := {
  name := "replace", params := [⟨"p", .mut, u32⟩, ⟨"x", .val, u32⟩], ret := u32,
  givesP := [eq (tv "result") (tv "p"), eq (tv "final p") (tv "x")], body := some (blk [
    letv "old" u32 (.use (mv "p")),
    .assign (.loc "p") (.use (mv "x")),
    .ret (mv "old") [] ]) }

def swapFn : FnDecl := { name := "swap", params := [⟨"a", .mut, u32⟩, ⟨"b", .mut, u32⟩], body := some (blk [
  letv "t" u32 (.use (mv "a")),
  .assign (.loc "a") (.use (mv "b")),
  .assign (.loc "b") (.use (mv "t")),
  retU ]) }

def touchFn : FnDecl := { name := "touch", params := [⟨"x", .mut, u32⟩], body := some retU }

def twoFn : FnDecl := { name := "two", params := [⟨"a", .mut, u32⟩, ⟨"b", .mut, u32⟩], body := some retU }

/-- `fn right(p: &mut Pair)`: bumps `p.a`, and promises `p.b` is unchanged. -/
def rightFn : FnDecl := {
  name := "right", params := [⟨"p", .mut, pairT⟩],
  givesP := [eq (proj (tv "final p") "b") (proj (tv "p") "b")], body := some (blk [
    letv "u" .unit (call "bump" [.mut (.field "p" "a")]), .end_ "u", retU ]) }

def firstFn : FnDecl := {
  name := "first", params := [⟨"xs", .shr, .slice u32⟩],
  needsP := [lt (.nat 0) (.app (.const "len") (tv "xs"))], ret := u32,
  body := some (.ret (.copy (el "xs" (.lit 0))) []) }

def sizeFn : FnDecl := {
  name := "size", params := [⟨"xs", .shr, .slice u32⟩], ret := u32,
  body := some (blk [letv "n" u32 (.len (.loc "xs")), .ret (mv "n") []]) }

def coreFns : List FnDecl := [bump, doubleFn, replaceFn, swapFn, touchFn, twoFn, rightFn, firstFn, sizeFn, recip]

def withCore (ret : Ty) (body : List Stmt) (statics : List StaticDecl := []) : Program :=
  { base with
    structs := base.structs ++ [pairDecl], fns := base.fns ++ coreFns ++ [mainFn ret body],
    statics := statics }

def arr3 : Stmt := letv "a" (.array u32 3) (.array [.nat 1, .nat 2, .nat 3])

def squares : StaticDecl := {
  name := "SQUARES", ty := .array u32 4,
  init := [Term.nat 0, .nat 1, .nat 4, .nat 9].foldl Term.app (.const "arr") }
def countMut : StaticDecl := { name := "COUNT", ty := u32, init := .nat 0, isMut := true }

private def sharedEnvelope (names : List String) (selected : Stmt) : Program :=
  let ty := Ty.named "Envelope"
  { (withCore u32 [
      letv "value" ty (.enum "Envelope" "Pair" [.nat 3, .nat 42]),
      .casePlace .shareBound (.loc "value") (.cons "Empty" [] (.ret (.nat 0) []) (.cons "Pair" names selected .nil))])
    with enums := base.enums ++ [{name := "Envelope", plain := true, variants := [("Empty", []), ("Pair", [u32, u32])]}] }

/-- The forms of the core revision (design/core-contents.md). -/
private def sharedSelector : FnDecl := {
  name := "select", params := [⟨"pair", .shr, .named "Pair"⟩, ⟨"left", .val, .bool⟩],
  retMode := .shr, ret := u32,
  body := some (.caseE (cp "left") (.cons "true" [] (.returnPlace (.field "pair" "a") [])
    (.cons "false" [] (.returnPlace (.field "pair" "b") []) .nil))) }

private def selectorProgram (selector : FnDecl) : Program := {
  structs := [{name := "Pair", fields := [("a",u32),("b",u32)], plain := true}],
  fns := [selector, mainFn u32 [
    letv "p" (.named "Pair") (.struct "Pair" [("a", .nat 7), ("b", .nat 42)]),
    .holdCall "held" "select" [.shr (.loc "p"), .val (.bool false)] [] [],
    letv "value" u32 (.use (cp "held")), .release "held", .ret (mv "value") [] ]] }

private def elementSelector (bound : Nat) : FnDecl := {
  name := "select", params := [⟨"values", .shr, .array u32 2⟩, ⟨"i", .val, u32⟩],
  retMode := .shr, ret := u32, needsP := [Term.mk2 "lt" (.var "i") (.nat bound)],
  body := some (.returnPlace (.elem (.loc "values") (.loc "i")) []) }

private def elementSelectorProgram (index bound : Nat) : Program := {
  fns := [elementSelector bound, mainFn u32 [
    letv "values" (.array u32 2) (.array [.nat 7, .nat 42]),
    .holdCall "element" "select" [.shr (.loc "values"), .val (.nat index)] [] [],
    letv "read" u32 (.use (cp "element")), .release "element", .ret (mv "read") [] ]] }

private def payloadSelectorProgram (mode : Mode) : Program :=
  let ty := Ty.named "Envelope"
  let select : FnDecl := {
    name := "select", params := [⟨"input",mode,ty⟩], retMode := .shr, ret := u32,
    body := some (.casePlace .shareBound (.loc "input")
      (.cons "Pair" ["a","b"] (.returnPlace (.loc "b") []) .nil)) }
  let arg := if mode == .shr then Arg.shr (.loc "p") else Arg.val (mv "p")
  { enums := [{name := "Envelope", plain := true, variants := [("Pair",[u32,u32])]}],
    fns := [select, mainFn u32 [
      letv "p" ty (.enum "Envelope" "Pair" [.nat 7,.nat 42]),
      .holdCall "held" "select" [arg] [] [], letv "answer" u32 (.use (cp "held")),
      .release "held", .ret (mv "answer") [] ]] }

private def exclusivePayloadSelector (mode : Mode) (returned : String) : Program :=
  let ty := Ty.named "Envelope"
  let select : FnDecl := {
    name := "select", params := [⟨"input",mode,ty⟩], retMode := .mut, ret := u32,
    body := some (.casePlace .mut (.loc "input")
      (.cons "Full" ["v"] (.returnPlace (.loc returned) []) .nil)) }
  let arg := if mode == .shr then Arg.shr (.loc "p") else Arg.mut (.loc "p")
  { enums := [{name := "Envelope", plain := true, variants := [("Full",[u32])]}],
    fns := [select, mainFn u32 [
      letv "p" ty (.enum "Envelope" "Full" [.nat 7]),
      .holdCall "held" "select" [arg] [] [], .drop (.loc "held"),
      .assign (.loc "held") (.use (.nat 42)), .release "held",
      .caseE (mv "p") (.cons "Full" ["x"] (.ret (mv "x") []) .nil) ]] }

private def editPair (body : List Stmt) : Program :=
  let ty := Ty.named "Envelope"
  { enums := [{name := "Envelope", plain := true, variants := [("Pair",[u32,u32])]}],
    fns := [mainFn u32 [
      letv "p" ty (.enum "Envelope" "Pair" [.nat 3,.nat 7]),
      .casePlace .mut (.loc "p") (.cons "Pair" ["a","b"] (blk body) .nil),
      .caseE (mv "p") (.cons "Pair" ["x","y"] (.ret (mv "y") []) .nil) ]] }

private def guardedNestedPayload (releaseParentFirst : Bool) (guardPasses := false) (value := 42) : Program :=
  let inner := Ty.named "GuardInner"
  let outer := Ty.named "GuardOuter"
  let releases := if releaseParentFirst then [.release "held", .release "item"]
    else [.release "item", .release "held"]
  let test := blk ([.drop (.loc "item"), .assign (.loc "item") (.use (.nat value)),
    letv "passed" .bool (.use (.bool guardPasses)),
    .caseE (cp "passed") (.cons "true" [] (.assign (.loc "answer") (.use (.nat 0)))
      (.cons "false" [] (.assign (.loc "answer") (.use (cp "item"))) .nil)), .end_ "passed"] ++ releases)
  let innerCase := .casePlace .mut (.loc "held")
    (.cons "Full" ["item"] test (.cons "Empty" [] (blk [
      .assign (.loc "answer") (.use (.nat 0)), .release "held"]) .nil))
  { enums := [{name := "GuardInner",plain := true,variants := [("Full",[u32]),("Empty",[])]},
      {name := "GuardOuter",plain := true,variants := [("Wrapped",[inner])]}],
    fns := [mainFn u32 [letv "before" inner (.enum "GuardInner" "Full" [.nat 7]),
      letv "parent" outer (.enum "GuardOuter" "Wrapped" [mv "before"]),
      .var "answer" u32,
      .casePlace .mut (.loc "parent") (.cons "Wrapped" ["held"] innerCase .nil),
      .end_ "parent", .ret (mv "answer") []]] }

def generatedNestedMutableGuard (seed : Nat) : Program × Bool :=
  let releaseParentFirst := seed % 2 == 1
  (guardedNestedPayload releaseParentFirst (seed / 2 % 2 == 1) (seed / 4 + 1), !releaseParentFirst)

private def nestedTerminalWrite (keepParent : Bool) (guardPasses := false) : Program :=
  let inner := Ty.named "TerminalInner"
  let outer := Ty.named "TerminalOuter"
  let replace := (if keepParent then [] else [.release "held"]) ++
    [.drop (.loc "parent"), .assign (.loc "parent") (.enum "TerminalOuter" "Vacant" [])]
  let guarded : Stmt := blk [letv "passed" .bool (.use (.bool guardPasses)),
    .caseE (cp "passed") (.cons "true" [] (blk [.release "item", .release "held"])
      (.cons "false" [] (blk ([.release "item"] ++ replace)) .nil)), .end_ "passed"]
  let inside := .casePlace .mut (.loc "held")
    (.cons "Full" ["item"] guarded (.cons "Empty" [] (.release "held") .nil))
  let inspect := .casePlace .mut (.loc "parent")
    (.cons "Wrapped" ["held"] inside (.cons "Vacant" [] .skip .nil))
  let result := .caseE (mv "parent") (.cons "Wrapped" ["remaining"] (blk [
    .end_ "remaining", .ret (.nat 0) []]) (.cons "Vacant" [] (.ret (.nat 42) []) .nil))
  {enums := [{name := "TerminalInner",plain := true,variants := [("Full",[u32]),("Empty",[])]},
    {name := "TerminalOuter",plain := true,variants := [("Wrapped",[inner]),("Vacant",[])]}],
    fns := [mainFn u32 [letv "before" inner (.enum "TerminalInner" "Full" [.nat 7]),
      letv "parent" outer (.enum "TerminalOuter" "Wrapped" [mv "before"]), inspect,result]]}

def generatedNestedTerminalWrite (seed : Nat) : Program × Bool :=
  let keepParent := seed % 2 == 1
  (nestedTerminalWrite keepParent (seed / 2 % 2 == 1), !keepParent)

private def nestedTerminalWriteTests : List Test := [
  {name := "a terminal nested fallback can replace the root after releasing both holds", rule := "core.check.case",
   prog := nestedTerminalWrite false, accept := true, run := some (.returned "42")},
  {name := "releasing a nested payload alone does not allow replacing its root", rule := "core.check.hold",
   prog := nestedTerminalWrite true, accept := false}]

private def nestedPayloadGuardTests : List Test := nestedTerminalWriteTests ++ [
  {name := "a failed nested mutable guard retains the updated payload for the next arm", rule := "core.check.case",
   prog := guardedNestedPayload false, accept := true, run := some (.returned "42")},
  {name := "a nested mutable guard must end the child hold before its parent", rule := "core.check.release",
   prog := guardedNestedPayload true, accept := false}]

private def selectorTests : List Test := nestedPayloadGuardTests ++ [
  {name := "an exclusive accessor updates its unary payload in place", rule := "core.check.accessor-def",
   accept := true, run := some (.returned "42"), prog := exclusivePayloadSelector .mut "v"},
  {name := "an exclusive payload accessor requires an exclusive parent", rule := "core.check.accessor-def",
   accept := false, prog := exclusivePayloadSelector .shr "v"},
  {name := "an exclusive payload accessor cannot substitute its parent for the selected field", rule := "core.check.accessor-def",
   accept := false, prog := exclusivePayloadSelector .mut "input"},
  {name := "exclusive enum bindings restore the latest payload", rule := "core.check.case",
   accept := true, run := some (.returned "42"), prog := editPair [
     .drop (.loc "b"), .assign (.loc "b") (.use (.nat 42)), .release "b", .release "a"]},
  {name := "a remaining exclusive sibling keeps the enum inaccessible", rule := "core.check.hold",
   accept := false, prog := editPair [.release "b", .drop (.loc "p"), .release "a"]},
  {name := "an exclusive enum field must be restored before release", rule := "core.check.release",
   accept := false, prog := editPair [.drop (.loc "b"), .release "b", .release "a"]},
  {name := "an exclusive enum field outlives its reborrow", rule := "core.check.release",
   accept := false, prog := editPair [.hold "inner" .shr (.loc "a"), .release "a", .release "inner", .release "b"]},
  {name := "a shared accessor returns the selected enum payload address", rule := "core.check.accessor-def",
   accept := true, run := some (.returned "42"), prog := payloadSelectorProgram .shr},
  {name := "a shared accessor cannot escape a payload of an owned parameter", rule := "core.check.accessor-def",
   accept := false, prog := payloadSelectorProgram .val},
  {name := "a shared accessor returns a bounded element", rule := "core.check.accessor-def",
   accept := true, run := some (.returned "42"), prog := elementSelectorProgram 1 2},
  {name := "an accessor element requires its own upper bound", rule := "core.check.accessor-def",
   accept := false, prog := elementSelectorProgram 1 3},
  {name := "the caller must establish the element accessor bound", rule := "core.check.call",
   accept := false, prog := elementSelectorProgram 2 2},
  {name := "a shared accessor returns the selected field address", rule := "core.check.accessor-def",
   accept := true, run := some (.returned "42"), prog := selectorProgram sharedSelector},
  {name := "a shared accessor cannot return its by-value argument", rule := "core.check.accessor-def",
   accept := false, prog := { fns := [{
     name := "escape", params := [⟨"owned", .val, u32⟩], ret := u32, retMode := .shr, body := some (.returnPlace (.loc "owned") [])}] }},
  {name := "a shared accessor must return a place of its declared type", rule := "core.check.accessor-def",
   accept := false, prog := { fns := [{
     name := "wrong", params := [⟨"p", .shr, u32⟩], ret := .bool, retMode := .shr, body := some (.returnPlace (.loc "p") [])}] }},
  {name := "a shared accessor cannot return a copied operand", rule := "core.check.accessor-def",
   accept := false, prog := selectorProgram {sharedSelector with body := some (.ret (.copy (.field "pair" "a")) [])}},
  {name := "a value function cannot return a place", rule := "core.check.return",
   accept := false, prog := {fns := [{
      name := "plain", params := [⟨"p",.shr,u32⟩], ret := u32, body := some (.returnPlace (.loc "p") [])}]}} ]

def holdTests : List Test := selectorTests ++ [
  {name := "a shared enum case reads the selected second field", rule := "core.check.case", accept := true,
   run := some (.returned "42"), prog := sharedEnvelope ["a", "b"] (blk [
     letv "answer" u32 (.use (cp "b")), .release "b", .release "a", .ret (mv "answer") []])},
  {name := "a shared enum case cannot move even a Copy payload through its alias", rule := "core.check.case", accept := false,
   prog := sharedEnvelope ["a", "b"] (blk [letv "taken" u32 (.use (mv "b")), .abort])},
  {name := "shared enum fields cannot bind the same hold twice", rule := "core.check.case", accept := false,
   prog := sharedEnvelope ["first", "first"] .abort},
  {name := "the whole enum cannot change while a shared payload is held", rule := "core.check.hold", accept := false,
   prog := sharedEnvelope ["a", "b"] (blk [.drop (.loc "value"), .abort])},
  { name := "a hold of &mut writes back at its release", rule := "core.check.release", accept := true,
    run := some (.returned "7"), prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .mut (.loc "x"),
      letv "old" u32 (.use (mv "h")),
      .assign (.loc "h") (.use (.nat 7)),
      .release "h",
      prove (eq (tv "x") (.nat 7)),
      .end_ "old", .ret (mv "x") [] ] },
  { name := "a place held by &mut used directly", rule := "core.check.hold", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .mut (.loc "x"),
      letv "v" u32 (.use (cp "x")),
      .release "h", .ret (mv "v") [] ] },
  { name := "a place held by & is read", rule := "core.check.hold", accept := true,
    run := some (.returned "1"), prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      letv "v" u32 (.use (cp "x")),
      letv "w" u32 (.use (cp "h")),
      .release "h", .end_ "w", .ret (mv "v") [] ] },
  { name := "a place held by & is changed", rule := "core.check.hold", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      letv "u" .unit (call "bump" [.mut (.loc "x")]),
      .release "h", .ret (mv "x") [] ] },
  { name := "a name held by & is not written through", rule := "core.check.hold", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      letv "u" .unit (call "bump" [.mut (.loc "h")]),
      .release "h", .ret (mv "x") [] ] },
  { name := "a hold still in force at return", rule := "core.check.hold.exit", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      .ret (cp "x") [] ] },
  { name := "a hold released on one path only", rule := "core.check.hold.exit", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      ite (.bool true) (.release "h") .skip,
      .ret (mv "x") [] ] },
  { name := "a hold that spans a loop", rule := "core.check.hold.exit", accept := true,
    run := some (.returned "3"), prog := withCore u32 [
      letv "x" u32 (.use (.nat 0)),
      .hold "h" .mut (.loc "x"),
      .loop "L" (blk [
        letv "c" .bool (.prim "lt" (cp "h") (.nat 3)),
        ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "L"]),
        letv "u" .unit (call "bump" [.mut (.loc "h")]),
        .end_ "u",
        .cont "L" ]),
      .release "h",
      .ret (mv "x") [] ] },
  { name := "a &mut hold is whole at its release", rule := "core.check.release", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .mut (.loc "x"),
      letv "old" u32 (.use (mv "h")),
      .release "h",
      .end_ "old", .ret (mv "x") [] ] },
  { name := "a held name does not go out of scope", rule := "core.check.end", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      .end_ "h", .ret (mv "x") [] ] },
  { name := "a local that is held does not go out of scope", rule := "core.check.end", accept := false,
    prog := withCore u32 [
      letv "x" u32 (.use (.nat 1)),
      .hold "h" .shr (.loc "x"),
      .end_ "x", .release "h", .ret (.nat 0) [] ] }
]

def partTests : List Test := [
  { name := "the other fields are known after &mut of one", rule := "core.check.call.part", accept := true,
    run := some (.returned "5"), prog := withCore u32 [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      letv "u" .unit (call "right" [.mut (.loc "pair")]),
      .end_ "u", .ret (.copy (.field "pair" "a")) [] ] },
  { name := "the caller learns a field's new value", rule := "core.check.call.part", accept := true,
    run := some (.returned "5"), prog := withCore u32 [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      letv "u" u32 (call "replace" [.mut (.field "pair" "a"), .val (.nat 5)]),
      prove (eq (proj (tv "pair") "a") (.nat 5)),
      .end_ "u", .ret (.copy (.field "pair" "a")) [] ] },
  { name := "&mut of a field another field's type mentions", rule := "core.check.call.part", accept := false,
    prog := withFns [makeBox, destroyBox, bump, mainFn u32 [
      letv "b" Box (call "make" []),
      letv "u" .unit (call "bump" [.mut (.field "b" "val")]),
      letv "r" u32 (call "destroy" [.val (mv "b")]),
      .end_ "u", .ret (mv "r") [] ]] },
  { name := "two fields of one struct passed by &mut", rule := "core.check.apart", accept := true,
    run := some (.returned "()"), prog := withCore .unit [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      letv "u" .unit (call "two" [.mut (.field "pair" "a"), .mut (.field "pair" "b")]),
      .end_ "u", retU ] },
  { name := "one field passed twice by &mut", rule := "core.check.apart", accept := false,
    prog := withCore .unit [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      letv "u" .unit (call "two" [.mut (.field "pair" "a"), .mut (.field "pair" "a")]),
      .end_ "u", retU ] }
]

private def writeAtHeldIndex (claimIndex : Nat) : Program := withCore u32 [
  arr3, letv "i" u32 (.use (.nat 0)), .hold "cell" .mut (el "a" (.loc "i")),
  .drop (.loc "i"), .assign (.loc "i") (.use (.nat 2)),
  .drop (.loc "cell"), .assign (.loc "cell") (.use (.nat 42)), .release "cell",
  prove (eq (idx (tv "a") (.nat claimIndex)) (.nat 42)),
  .ret (.copy (el "a" (.lit 0))) [] ]

def elementTests : List Test := [
  { name := "an element index cannot read through an exclusive hold on the index", rule := "core.check.hold", accept := false,
    prog := withCore u32 [
      arr3, letv "i" u32 (.use (.nat 0)), .hold "index" .mut (.loc "i"),
      letv "bad" u32 (.use (.copy (el "a" (.loc "i")))), .release "index", .ret (mv "bad") [] ] },
  { name := "an index can be borrowed from a field", rule := "core.check.hold", accept := true,
    run := some (.returned "2"), prog := withCore u32 [
      arr3, letv "pair" pairT (.struct "Pair" [("a", .nat 1), ("b", .nat 0)]),
      .hold "index" .shr (.field "pair" "a"),
      letv "ok" .bool (.prim "lt" (cp "index") (.nat 3)),
      ite (cp "ok")
        (blk [letv "good" u32 (.use (.copy (el "a" (.loc "index")))), .release "index", .ret (mv "good") []])
        (blk [.release "index", .ret (.nat 0) []]) ] },
  { name := "a held index may be used through its exclusive alias", rule := "core.check.hold", accept := true,
    run := some (.returned "3"), prog := withCore u32 [
      arr3, letv "i" u32 (.use (.nat 0)), .hold "index" .mut (.loc "i"),
      .drop (.loc "index"), .assign (.loc "index") (.use (.nat 2)),
      letv "good" u32 (.use (.copy (el "a" (.loc "index")))), .release "index", .ret (mv "good") [] ] },
  { name := "release proves the write at the captured index", rule := "core.check.release", accept := true,
    run := some (.returned "42"), prog := writeAtHeldIndex 0 },
  { name := "release cannot prove a write at a later index", rule := "core.check.release", accept := false,
    prog := writeAtHeldIndex 2 },
  { name := "a held array element retains its original index", rule := "core.check.hold", accept := true,
    run := some (.returned "1"), prog := withCore u32 [
      arr3, letv "i" u32 (.use (.nat 0)),
      .hold "cell" .shr (el "a" (.loc "i")),
      .drop (.loc "i"), .assign (.loc "i") (.use (.nat 2)),
      letv "result" u32 (.use (cp "cell")), .release "cell", .ret (mv "result") [] ] },
  { name := "reassigning an index cannot free an exclusively held element", rule := "core.check.apart", accept := false,
    prog := withCore u32 [
      arr3, letv "i" u32 (.use (.nat 0)), .hold "cell" .mut (el "a" (.loc "i")),
      .drop (.loc "i"), .assign (.loc "i") (.use (.nat 2)),
      letv "bad" u32 (.use (.copy (el "a" (.lit 0)))), .release "cell", .ret (mv "bad") [] ] },
  { name := "a held range stays disjoint from its reassigned bound", rule := "core.check.apart", accept := true,
    run := some (.returned "3"), prog := withCore u32 [
      arr3, letv "hi" u32 (.use (.nat 1)), .hold "prefix" .mut (.range (.loc "a") (.lit 0) (.loc "hi")),
      .drop (.loc "hi"), .assign (.loc "hi") (.use (.nat 3)),
      letv "last" u32 (.use (.copy (el "a" (.lit 2)))), .release "prefix", .ret (mv "last") [] ] },
  { name := "a target width array index proved by the length", rule := "core.check.element", accept := true,
    run := some (.returned "2"), prog := { (prog u32 [
      arr3,
      letv "n" (.targetInt 64 false) (.len (.loc "a")),
      letv "i" (.targetInt 64 false) (.use (.targetInteger 64 false 1)),
      letv "ok" .bool (.prim "lt" (cp "i") (cp "n")),
      ite (cp "ok") (.ret (.copy (el "a" (.loc "i"))) []) (.ret (.nat 0) []) ]) with pointerBits := some 64 } },
  { name := "a repeated array evaluates to copies of the element", rule := "core.check.element", accept := true,
    run := some (.returned "42"), prog := withCore u32 [
      letv "a" (.array u32 5) (.arrayRepeat (.nat 42) 5),
      .ret (.copy (el "a" (.lit 4))) [] ] },
  { name := "array repetition cannot duplicate a linear element", rule := "core.check.element", accept := false,
    prog := withCore .unit [
      letv "t" Ticket (call "mint" []),
      letv "a" (.array Ticket 2) (.arrayRepeat (mv "t") 2),
      .abort ] },
  { name := "a typed empty array has length zero", rule := "core.check.len", accept := true,
    run := some (.returned "0"), prog := withCore u32 [
      letv "a" (.array u32 0) (.emptyArray u32),
      letv "n" u32 (.len (.loc "a")), .ret (mv "n") [] ] },
  { name := "a signed target index is rejected", rule := "core.check.element", accept := false,
    prog := withCore u32 [
      arr3,
      letv "i" (.targetInt 64 true) (.use (.targetInteger 64 true 1)),
      .ret (.copy (el "a" (.loc "i"))) [] ] },
  { name := "an element read in bounds", rule := "core.check.element", accept := true,
    run := some (.returned "3"), prog := withCore u32 [arr3, .ret (.copy (el "a" (.lit 2))) []] },
  { name := "an element read out of bounds", rule := "core.check.element", accept := false,
    prog := withCore u32 [arr3, .ret (.copy (el "a" (.lit 3))) []] },
  { name := "an index known in bounds from a test", rule := "core.check.element", accept := true,
    run := some (.returned "2"), prog := withCore u32 [
      arr3,
      letv "i" u32 (call "opaque" [.val (.nat 1)]),
      letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
      ite (cp "c") (.ret (.copy (el "a" (.loc "i"))) []) (.ret (.nat 0) []) ] },
  { name := "an index with no fact about it", rule := "core.check.element", accept := false,
    prog := withCore u32 [
      arr3,
      letv "i" u32 (call "opaque" [.val (.nat 1)]),
      .ret (.copy (el "a" (.loc "i"))) [] ] },
  { name := "an element is never moved out", rule := "core.check.element", accept := false,
    prog := withCore .unit [
      letv "t1" Ticket (call "mint" []), letv "t2" Ticket (call "mint" []),
      letv "ts" (.array Ticket 2) (.array [mv "t1", mv "t2"]),
      letv "t" Ticket (.use (.move (el "ts" (.lit 0)))),
      letv "r" .unit (call "redeem" [.val (mv "t")]),
      retU ] },
  { name := "an element is never assigned", rule := "core.check.element", accept := false,
    prog := withCore u32 [arr3, .assign (el "a" (.lit 0)) (.use (.nat 7)), .ret (.copy (el "a" (.lit 0))) []] },
  { name := "an element exchanged by replace", rule := "core.check.call.part", accept := true,
    run := some (.returned "9"), prog := withCore u32 [
      arr3,
      letv "o" u32 (call "replace" [.mut (el "a" (.lit 1)), .val (.nat 9)]),
      prove (eq (idx (tv "a") (.nat 1)) (.nat 9)),
      prove (eq (tv "o") (.nat 2)),
      .end_ "o", .ret (.copy (el "a" (.lit 1))) [] ] },
  { name := "an exchange leaves the other elements known", rule := "core.check.call.part", accept := true,
    run := some (.returned "3"), prog := withCore u32 [
      arr3,
      letv "o" u32 (call "replace" [.mut (el "a" (.lit 1)), .val (.nat 9)]),
      prove (eq (idx (tv "a") (.nat 2)) (.nat 3)),
      .end_ "o", .ret (.copy (el "a" (.lit 2))) [] ] },
  { name := "two elements at different literal indices passed by &mut", rule := "core.check.apart", accept := true,
    run := some (.returned "3"), prog := withCore u32 [
      arr3,
      letv "u" .unit (call "swap" [.mut (el "a" (.lit 0)), .mut (el "a" (.lit 2))]),
      .end_ "u", .ret (.copy (el "a" (.lit 0))) [] ] },
  { name := "two elements that may be the same passed by &mut", rule := "core.check.apart", accept := false,
    prog := withCore .unit [
      arr3,
      letv "i" u32 (call "opaque" [.val (.nat 1)]),
      letv "j" u32 (call "opaque" [.val (.nat 1)]),
      letv "ci" .bool (.prim "lt" (cp "i") (.nat 3)), assertS (cp "ci"),
      letv "cj" .bool (.prim "lt" (cp "j") (.nat 3)), assertS (cp "cj"),
      letv "u" .unit (call "swap" [.mut (el "a" (.loc "i")), .mut (el "a" (.loc "j"))]),
      retU ] },
  { name := "two elements known to differ passed by &mut", rule := "core.check.apart", accept := true,
    run := some (.returned "()"), prog := withCore .unit [
      arr3,
      letv "i" u32 (call "opaque" [.val (.nat 0)]),
      letv "j" u32 (call "opaque" [.val (.nat 1)]),
      letv "ci" .bool (.prim "lt" (cp "i") (.nat 3)), assertS (cp "ci"),
      letv "cj" .bool (.prim "lt" (cp "j") (.nat 3)), assertS (cp "cj"),
      letv "d" .bool (.prim "ne" (cp "i") (cp "j")), assertS (cp "d"),
      letv "u" .unit (call "swap" [.mut (el "a" (.loc "i")), .mut (el "a" (.loc "j"))]),
      retU ] },
  { name := "a slice reads within its length", rule := "core.check.element", accept := true,
    run := some (.returned "1"), prog := withCore u32 [
      arr3,
      letv "v" u32 (call "first" [.shr (.range (.loc "a") (.lit 0) (.lit 2))]),
      .ret (mv "v") [] ] },
  { name := "a slice read with nothing known of its length", rule := "core.check.element", accept := false,
    prog := withFns [{ firstFn with needsP := [] }, mainFn u32 [.ret (.nat 0) []]] },
  { name := "a call needs the slice's length", rule := "core.check.call", accept := false,
    prog := withCore u32 [
      arr3,
      letv "v" u32 (call "first" [.shr (.range (.loc "a") (.lit 0) (.lit 0))]),
      .ret (mv "v") [] ] },
  { name := "the length of a range", rule := "core.check.len", accept := true,
    run := some (.returned "2"), prog := withCore u32 [
      arr3,
      letv "n" u32 (call "size" [.shr (.range (.loc "a") (.lit 1) (.lit 3))]),
      .ret (mv "n") [] ] },
  { name := "a range out of bounds", rule := "core.check.element", accept := false,
    prog := withCore u32 [
      arr3,
      letv "n" u32 (call "size" [.shr (.range (.loc "a") (.lit 1) (.lit 4))]),
      .ret (mv "n") [] ] },
  { name := "a local of an unsized type", rule := "core.ctx.unsized", accept := false,
    prog := withCore .unit [.var "s" (.slice u32), retU] }
]

def pointerTests : List Test := [
  { name := "a call through a function pointer", rule := "core.check.call-pointer", accept := true,
    run := some (.returned "42"), prog := withCore u32 [
      letv "f" (.fnPtr [(.val, u32)] u32) (.use (.fnAddr "double")),
      letv "r" u32 (.callPtr (cp "f") [.val (.nat 21)]),
      .ret (mv "r") [] ] },
  { name := "a call through a pointer learns nothing of its result", rule := "core.check.call-pointer", accept := false,
    prog := withCore u32 [
      letv "f" (.fnPtr [(.val, u32)] u32) (.use (.fnAddr "double")),
      letv "r" u32 (.callPtr (cp "f") [.val (.nat 21)]),
      prove (eq (tv "r") (.nat 42)),
      .ret (mv "r") [] ] },
  { name := "the address of a function with a contract", rule := "core.check.fn-address", accept := false,
    prog := withCore .unit [
      letv "f" (.fnPtr [(.val, u32)] u32) (.use (.fnAddr "recip")),
      retU ] },
  { name := "a function pointer of the wrong type", rule := "core.check.fn-address", accept := false,
    prog := withCore .unit [
      letv "f" (.fnPtr [(.mut, u32)] .unit) (.use (.fnAddr "double")),
      retU ] },
  { name := "a call through a pointer with an argument by the wrong mode", rule := "core.check.call-pointer", accept := false,
    prog := withCore .unit [
      letv "x" u32 (.use (.nat 1)),
      letv "f" (.fnPtr [(.mut, u32)] .unit) (.use (.fnAddr "touch")),
      letv "u" .unit (.callPtr (cp "f") [.val (cp "x")]),
      retU ] },
  { name := "a value of an extern fn type is not called", rule := "core.check.call-pointer", accept := false,
    prog := withFns [externIdentity, mainFn u32 [
      letv "f" (.externFn [u32] u32) (.use (.fnAddr "foreign_identity")),
      letv "r" u32 (.callPtr (cp "f") [.val (.nat 7)]),
      .ret (mv "r") [] ]] }
]

def staticTests : List Test := [
  { name := "a static is read", rule := "core.check.static", accept := true,
    run := some (.returned "9"), prog := withCore u32 (statics := [squares]) [
      letv "v" u32 (.use (.copy (.elem (.stat "SQUARES") (.lit 3)))),
      prove (eq (tv "v") (.nat 9)),
      .ret (mv "v") [] ] },
  { name := "a static is never written", rule := "core.check.static", accept := false,
    prog := withCore u32 (statics := [squares]) [
      .assign (.elem (.stat "SQUARES") (.lit 0)) (.use (.nat 7)),
      .ret (.nat 0) [] ] },
  { name := "a static is never passed by &mut", rule := "core.check.static", accept := false,
    prog := withCore u32 (statics := [squares]) [
      letv "u" .unit (call "bump" [.mut (.elem (.stat "SQUARES") (.lit 0))]),
      .ret (.nat 0) [] ] },
  { name := "a static mut is not a place", rule := "core.check.static-mut", accept := false,
    prog := withCore u32 (statics := [countMut]) [.ret (.copy (.stat "COUNT")) []] }
]

/-- Takes a lifetime's token by value; a trusted declaration. -/
def consumeFn : FnDecl := { name := "consume", trusted := some "test primitive consumes its declared permission", lparams := ["k"], needs := [⟨"t", .val, .perm "Alive" (tv "k")⟩] }

def scopeTests : List Test := [
  { name := "a scope entered on a place held by &mut", rule := "core.check.enter", accept := false,
    prog := prog .unit ([letv "x" u32 (.use (.nat 5)),
      .holdCall "e" "lend_mut.u32" [.mut (.loc "x")] [] [],
      .enter "r" "LendingMut.enter.u32" "e" ["a"]] ++ [retU]) },
  { name := "a scope entered twice", rule := "core.check.enter", accept := false,
    prog := prog .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      [.enter "r2" "Lending.enter.u32" "e" ["b"]] ++ endShr "u32" "e" "a" ++ [retU]) },
  { name := "a scope's enter called as a function", rule := "core.check.enter", accept := false,
    prog := withFns [consumeFn, mainFn .unit [letv "x" u32 (.use (.nat 5)),
      .holdCall "e" "lend.u32" [.shr (.loc "x")] [] [],
      letv "r" (.named "_") (call "Lending.enter.u32" [.shr (.loc "e")] [] ["a"]),
      .release "e",
      letv "u" .unit (call "consume" [] [.own "a"]), retU]] },
  { name := "the token passed by value to another function", rule := "core.check.enter.token", accept := false,
    prog := withFns [
      consumeFn,
      mainFn .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
        [letv "u" .unit (call "consume" [] [.own "a"])] ++ [.release "e", retU])] },
  { name := "a release before the scope's exit", rule := "core.check.release", accept := false,
    prog := withFns [
      consumeFn,
      mainFn .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
        [.release "e", letv "u" .unit (call "consume" [] [.own "a"]), retU])] },
  { name := "an exit with the token of another scope", rule := "core.check.enter.token", accept := false,
    prog := prog .unit ([letv "x" u32 (.use (.nat 5)), letv "y" u32 (.use (.nat 6))] ++
      usingShr "u32" "e" "r" "x" "a" ++ usingShr "u32" "f" "s" "y" "b" ++ [
      letv "u" .unit (call "Lending.exit.u32" [.shr (.loc "f")] [.own "a"]),
      letv "w" .unit (call "Lending.exit.u32" [.shr (.loc "e")] [.own "b"]),
      .release "f", .release "e", retU]) },
  { name := "a scope's exit on a place never entered", rule := "core.check.enter.token", accept := false,
    prog := prog .unit [letv "x" u32 (.use (.nat 5)),
      .holdCall "e" "lend.u32" [.shr (.loc "x")] [] [],
      letv "u" .unit (call "Lending.exit.u32" [.shr (.loc "e")] []),
      .release "e", retU] }
]

/-- A struct with a field that holds a lifetime's token. -/
def stashDecl : StructDecl := { name := "Stash", fields := [("a", .perm "Alive" (tv "k"))] }

def consumeStep : FnDecl := { name := "spend", resourceStep := true, trusted := some "test primitive consumes its declared permission", lparams := ["k"], needs := [⟨"t", .val, .perm "Alive" (tv "k")⟩] }

/-- `fn f(p: &mut Pair) needs(@(p.a === 1))`, with `body` after a bump of `p.a`. -/
def staleFn (after : List Stmt) : FnDecl := {
  name := "f", params := [⟨"p", .mut, pairT⟩],
  needsP := [eq (proj (tv "p") "a") (.nat 1)], body := some (blk ([
    letv "before" pairT (.use (cp "p")),
    letv "u" .unit (call "bump" [.mut (.field "p" "a")]), .end_ "u"] ++ after ++ [.end_ "before", retU])) }

/-- Hidden escapes of the token, cleanup missing on one path, nested holds,
and facts about a version a write has replaced. -/
def reviewTests : List Test := [
  { name := "the token put in a field of a struct", rule := "core.check.enter.token", accept := false,
    prog := { (prog .unit []) with structs := base.structs ++ [stashDecl], fns := base.fns ++ [
      mainFn .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ [
        .var "s" (.named "Stash"), .put (.field "s" "a") "a", retU])] } },
  { name := "the token passed to a resource step", rule := "core.check.enter.token", accept := false,
    prog := withFns [consumeStep, mainFn .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      [.step "spend" [.own "a"] [], .release "e", retU])] },
  { name := "the scope exited on one branch only", rule := "core.check.hold.exit", accept := false,
    prog := prog .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ [
      letv "c" .bool (call "opaque_bool" [.val (.bool true)]),
      ite (cp "c") (blk [letv "u" .unit (call "Lending.exit.u32" [.shr (.loc "e")] [.own "a"]), .end_ "u"]) .skip,
      .release "e", retU]) |> fun p => { p with fns := p.fns ++ [opaqueBool] } },
  { name := "the scope exited on both branches", rule := "core.check.hold.exit", accept := true,
    run := some (.returned "()"),
    prog := prog .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ [
      letv "c" .bool (call "opaque_bool" [.val (.bool true)]),
      ite (cp "c") (blk [letv "u" .unit (call "Lending.exit.u32" [.shr (.loc "e")] [.own "a"]), .end_ "u"])
        (blk [letv "u" .unit (call "Lending.exit.u32" [.shr (.loc "e")] [.own "a"]), .end_ "u"]),
      .release "e", retU]) |> fun p => { p with fns := p.fns ++ [opaqueBool] } },
  { name := "a write through a hold of a part of a hold", rule := "core.check.release", accept := true,
    run := some (.returned "7"), prog := withCore u32 [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      .hold "o" .mut (.loc "pair"),
      .hold "i" .mut (.field "o" "a"),
      letv "old" u32 (.use (mv "i")),
      .assign (.loc "i") (.use (.nat 7)),
      .release "i",
      letv "m" u32 (.use (.copy (.field "o" "b"))),
      .release "o",
      prove (eq (proj (tv "pair") "a") (.nat 7)),
      .end_ "old", .end_ "m", .ret (.copy (.field "pair" "a")) [] ] },
  { name := "an outer hold released while an inner one keeps it", rule := "core.check.release", accept := false,
    prog := withCore u32 [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      .hold "o" .mut (.loc "pair"),
      .hold "i" .mut (.field "o" "a"),
      .release "o", .release "i",
      .ret (.copy (.field "pair" "a")) [] ] },
  { name := "the part an inner hold keeps used through the outer one", rule := "core.check.hold", accept := false,
    prog := withCore u32 [
      letv "pair" pairT (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      .hold "o" .mut (.loc "pair"),
      .hold "i" .mut (.field "o" "a"),
      letv "m" u32 (.use (.copy (.field "o" "a"))),
      .release "i", .release "o",
      .ret (mv "m") [] ] },
  { name := "a fact about a field's old value after it is changed", rule := "core.check.call.part", accept := false,
    prog := withFns [bump, staleFn [prove (eq (proj (tv "p") "a") (.nat 1))], mainFn .unit [retU]] |>
      fun p => { p with structs := p.structs ++ [pairDecl] } },
  { name := "a fact about the version before a change", rule := "core.check.call.part", accept := true,
    run := some (.returned "()"),
    prog := withFns [bump, staleFn [prove (eq (proj (tv "before") "a") (.nat 1))], mainFn .unit [retU]] |>
      fun p => { p with structs := p.structs ++ [pairDecl] } }
]

def previousTests : List Test := primitiveTests ++ loweringTests ++ foreignTests ++ holdTests ++ partTests ++
    elementTests ++ pointerTests ++ staticTests ++ scopeTests ++ reviewTests ++ [
  { name := "plain values", rule := "core.check.copy", accept := true, run := some (.returned "3"),
    prog := prog u32 [
      letv "a" u32 (.use (.nat 1)),
      letv "b" u32 (.prim "add" (cp "a") (.nat 2)),
      .ret (mv "b") [] ] },
  { name := "use after move", rule := "core.check.move", accept := false,
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      letv "u" Ticket (.use (mv "t")),
      letv "w" Ticket (.use (mv "t")),
      retU ] },
  { name := "linear value dropped at return", rule := "core.check.return", accept := false,
    prog := prog .unit [ letv "t" Ticket (call "mint" []), retU ] },
  { name := "linear value consumed", rule := "core.check.return", accept := true, run := some (.returned "()"),
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      letv "r" .unit (call "redeem" [.val (mv "t")]),
      retU ] },
  { name := "allocate, write, read, free", rule := "core.check.call", accept := true, run := some (.returned "7"),
    prog := prog u32 (allocInit "p" "u" "pt" 7 ++ [
      letv "v" u32 (call "read" [.val (cp "p")] [.shr "pt"]),
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      .ret (mv "w") [] ]) },
  { name := "double free", rule := "core.check.call", accept := false,
    prog := prog .unit (allocInit "p" "u" "pt" 7 ++ [
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      letv "r2" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      retU ]) },
  { name := "use after free", rule := "core.check.call", accept := false,
    prog := prog u32 (allocInit "p" "u" "pt" 7 ++ [
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      letv "v" u32 (call "read" [.val (cp "p")] [.shr "pt"]),
      .ret (mv "v") [] ]) },
  { name := "permission for another pointer", rule := "core.check.call", accept := false,
    prog := prog .unit [
      letv "p" ptrT (call "alloc" [] [] ["u"]),
      letv "q" ptrT (call "alloc" [] [] ["v"]),
      letv "r" .unit (call "init" [.val (cp "q"), .val (.nat 7)] [.own "u"] ["pt"]),
      retU ] },
  { name := "two frees with the permissions swapped", rule := "core.check.call", accept := false,
    prog := prog .unit [
      letv "p" ptrT (call "alloc" [] [] ["u"]),
      letv "q" ptrT (call "alloc" [] [] ["v"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "v"]),
      letv "r2" .unit (call "free" [.val (cp "q")] [.own "u"]),
      retU ] },
  { name := "leaked allocation", rule := "core.check.return", accept := false,
    prog := prog .unit [ letv "p" ptrT (call "alloc" [] [] ["u"]), retU ] },
  { name := "a struct that owns its cell", rule := "core.check.pack", accept := true, run := some (.returned "5"),
    prog := withFns [makeBox, destroyBox, mainFn u32 [
      letv "b" Box (call "make" []),
      letv "r" u32 (call "destroy" [.val (mv "b")]),
      .ret (mv "r") [] ]] },
  { name := "pack with a stale permission", rule := "core.check.pack", accept := false,
    prog := prog .unit (allocInit "p" "u" "pt" 5 ++ allocInit "q" "v" "pt2" 6 ++ [
      .var "b" Box,
      .assign (.field "b" "p") (.use (mv "p")),
      .assign (.field "b" "val") (.use (.nat 6)),
      .put (.field "b" "own") "pt2",
      .pack "b",
      retU ]) },
  { name := "struct dropped while it owns a cell", rule := "core.check.end", accept := false,
    prog := withFns [makeBox, mainFn .unit [ letv "b" Box (call "make" []), .end_ "b", retU ]] },
  { name := "branches disagree on a linear value", rule := "core.check.join", accept := false,
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      ite (.bool true) (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"]) .skip,
      retU ] },
  { name := "branches agree", rule := "core.check.join", accept := true, run := some (.returned "()"),
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      ite (.bool true)
        (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"])
        (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"]),
      retU ] },
  { name := "counting loop", rule := "core.check.loop", accept := true, run := some (.returned "3"),
    prog := prog u32 [
      letv "i" u32 (.use (.nat 0)),
      .loop "L" (blk [
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "L"]),
        letv "j" u32 (.prim "add" (mv "i") (.nat 1)),
        .assign (.loc "i") (.use (mv "j")),
        .end_ "j",
        .cont "L" ]),
      .ret (mv "i") [] ] },
  { name := "loop consumes a linear value each time round", rule := "core.check.loop", accept := false,
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      .loop "L" (blk [
        letv "r" .unit (call "redeem" [.val (mv "t")]),
        .end_ "r",
        .cont "L" ]),
      retU ] },
  { name := "a loop keeps a fact about a local it changes", rule := "core.check.loop", accept := false,
    prog := prog u32 [
      letv "i" u32 (.use (.nat 0)),
      .loop "L" (blk [
        prove (eq (tv "i") (.nat 0)),
        letv "j" u32 (.prim "add" (mv "i") (.nat 1)),
        .assign (.loc "i") (.use (mv "j")),
        .end_ "j",
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "L"]),
        .cont "L" ]),
      .ret (mv "i") [] ] },
  { name := "continue to an outer loop from an inner one", rule := "core.check.loop", accept := true, run := some (.returned "3"),
    prog := prog u32 [
      letv "i" u32 (.use (.nat 0)),
      .loop "A" (.loop "B" (blk [
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "A"]),
        letv "j" u32 (.prim "add" (mv "i") (.nat 1)),
        .assign (.loc "i") (.use (mv "j")),
        .end_ "j",
        .cont "A" ])),
      .ret (mv "i") [] ] },
  { name := "continue to an outer loop after consuming a linear value", rule := "core.check.loop", accept := false,
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      .loop "A" (.loop "B" (blk [
        letv "r" .unit (call "redeem" [.val (mv "t")]),
        .end_ "r",
        .cont "A" ])),
      retU ] },
  { name := "write through &mut", rule := "core.check.call", accept := true, run := some (.returned "2"),
    prog := withFns [bump, mainFn u32 [
      letv "a" u32 (.use (.nat 1)),
      letv "r" .unit (call "bump" [.mut (.loc "a")]),
      .ret (mv "a") [] ]] },
  { name := "&mut parameter left moved-out", rule := "core.check.return", accept := false,
    prog := withFns [
      { name := "steal", params := [⟨"x", .mut, Ticket⟩], body := some (blk [
          letv "r" .unit (call "redeem" [.val (mv "x")]), retU ]) },
      mainFn .unit [ retU ]] },
  { name := "one place passed twice by &mut", rule := "core.check.call", accept := false,
    prog := withFns [
      { name := "two", params := [⟨"a", .mut, u32⟩, ⟨"b", .mut, u32⟩], body := some retU },
      mainFn .unit [
        letv "a" u32 (.use (.nat 1)),
        letv "r" .unit (call "two" [.mut (.loc "a"), .mut (.loc "a")]),
        retU ]] },
  { name := "overflow aborts", rule := "core.check.prim", accept := true, run := some .aborted,
    prog := prog u32 [
      letv "a" u32 (.prim "add" (.nat 4294967295) (.nat 1)),
      .ret (mv "a") [] ] },
  { name := "linear payload handled in its arm", rule := "core.check.case", accept := true, run := some (.returned "()"),
    prog := withFns [fail, mainFn .unit [
      letv "t" Ticket (call "mint" []),
      letv "e" Res (call "fail" [.val (mv "t")]),
      .caseE (mv "e") (.cons "Ok" [] .skip (.cons "Err" ["t2"]
        (blk [letv "r" .unit (call "redeem" [.val (mv "t2")]), .end_ "r", .end_ "t2"]) .nil)),
      retU ]] },
  { name := "linear payload ignored", rule := "core.check.end", accept := false,
    prog := withFns [fail, mainFn .unit [
      letv "t" Ticket (call "mint" []),
      letv "e" Res (call "fail" [.val (mv "t")]),
      .caseE (mv "e") (.cons "Ok" [] .skip (.cons "Err" ["t2"] (.end_ "t2") .nil)),
      retU ]] },
  { name := "a read returns what was written", rule := "core.check.call", accept := true, run := some (.returned "7"),
    prog := prog u32 (allocInit "p" "u" "pt" 7 ++ [
      letv "v" u32 (call "read" [.val (cp "p")] [.shr "pt"]),
      prove (eq (tv "v") (.nat 7)),
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      .ret (mv "v") [] ]) },
  { name := "a false claim about a cell", rule := "logic.prove", accept := false,
    prog := prog u32 (allocInit "p" "u" "pt" 7 ++ [
      letv "v" u32 (call "read" [.val (cp "p")] [.shr "pt"]),
      prove (eq (tv "v") (.nat 8)),
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      .ret (mv "v") [] ]) },
  { name := "the caller learns what &mut did", rule := "fn.accessor.final", accept := true, run := some (.returned "2"),
    prog := withFns [bump, mainFn u32 [
      letv "a" u32 (.use (.nat 1)),
      letv "r" .unit (call "bump" [.mut (.loc "a")]),
      prove (eq (tv "a") (.nat 2)),
      .ret (mv "a") [] ]] },
  { name := "a postcondition the body does not meet", rule := "core.check.return", accept := false,
    prog := withFns [
      { name := "bump2", params := [⟨"x", .mut, u32⟩],
        givesP := [eq (tv "final x") (add (tv "x") (.nat 1))], body := some (blk [
          letv "t" u32 (.prim "add" (mv "x") (.nat 2)),
          .assign (.loc "x") (.use (mv "t")),
          retU ]) },
      mainFn .unit [ retU ]] },
  { name := "division guarded by a test", rule := "ops.proved.flow", accept := true, run := some (.returned "()"),
    prog := prog .unit [
      letv "x" u32 (call "opaque" [.val (.nat 0)]),
      letv "c" .bool (.prim "lt" (.nat 0) (cp "x")),
      ite (cp "c") (blk [letv "d" u32 (.prim "div" (.nat 100) (cp "x")), .end_ "d"]) .skip,
      retU ] },
  { name := "division by a value not known to be non-zero", rule := "ops.split", accept := false,
    prog := prog .unit [
      letv "x" u32 (call "opaque" [.val (.nat 0)]),
      letv "d" u32 (.prim "div" (.nat 100) (cp "x")),
      retU ] },
  { name := "a fact from one branch used after the branches meet", rule := "core.check.join", accept := false,
    prog := prog .unit [
      letv "x" u32 (call "opaque" [.val (.nat 0)]),
      letv "c" .bool (.prim "lt" (.nat 0) (cp "x")),
      ite (cp "c") .skip .skip,
      letv "d" u32 (.prim "div" (.nat 100) (cp "x")),
      retU ] },
  { name := "assert, then divide", rule := "ops.assert", accept := true, run := some .aborted,
    prog := prog .unit [
      letv "x" u32 (call "opaque" [.val (.nat 0)]),
      letv "c" .bool (.prim "lt" (.nat 0) (cp "x")),
      assertS (cp "c"),
      letv "d" u32 (.prim "div" (.nat 100) (cp "x")),
      retU ] },
  { name := "a precondition met by a literal", rule := "core.check.call", accept := true, run := some (.returned "20"),
    prog := withFns [recip, mainFn u32 [
      letv "r" u32 (call "recip" [.val (.nat 5)]),
      .ret (mv "r") [] ]] },
  { name := "a precondition not met", rule := "core.check.call", accept := false,
    prog := withFns [recip, mainFn u32 [
      letv "r" u32 (call "recip" [.val (.nat 0)]),
      .ret (mv "r") [] ]] },
  { name := "read through a reference inside its lifetime", rule := "life.lend", accept := true, run := some (.returned "5"),
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      readRef "u32" "v" "r" "a" ++ endShr "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "reference used after its lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      endShr "u32" "e" "a" ++ readRef "u32" "v" "r" "a" ++ [.ret (mv "v") []]) },
  { name := "lent local goes out of scope", rule := "ops.using", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      [.end_ "x"] ++ readRef "u32" "v" "r" "a" ++ endShr "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "a lifetime that is never ended", rule := "ops.using.token", accept := false,
    prog := prog .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ [retU]) },
  { name := "lent local moved", rule := "ops.using", accept := false,
    prog := prog .unit ([letv "t" Ticket (call "mint" [])] ++ usingShr "Ticket" "e" "r" "t" "a" ++
      [letv "s" .unit (call "redeem" [.val (mv "t")])] ++ endShr "Ticket" "e" "a" ++ [retU]) },
  { name := "write through an exclusive reference", rule := "life.lend.final", accept := true, run := some (.returned "9"),
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingMut "u32" "e" "r" "x" "a" ++ [
      .holdCall "w" "RefMut.deref.u32" [.val (mv "r")] [.shr "a"] [],
      letv "old" u32 (.use (mv "w")),
      .assign (.loc "w") (.use (.nat 9)),
      .release "w", .end_ "old"] ++ endMut "u32" "e" "a" ++ [.ret (mv "x") []]) },
  { name := "exclusively lent local read", rule := "ops.using", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingMut "u32" "e" "r" "x" "a" ++
      [letv "v" u32 (.use (cp "x"))] ++ endMut "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "the token of another lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5)), letv "y" u32 (.use (.nat 6))] ++
      usingShr "u32" "e" "r" "x" "a" ++ usingShr "u32" "f" "s" "y" "b" ++
      endShr "u32" "e" "a" ++ readRef "u32" "v" "r" "b" ++ endShr "u32" "f" "b" ++ [.ret (mv "v") []]) },
  { name := "a lifetime opened in one branch only", rule := "core.check.join", accept := false,
    prog := prog .unit [
      letv "x" u32 (.use (.nat 5)),
      ite (.bool true) (blk (usingShr "u32" "e" "r" "x" "a")) .skip,
      retU ] },
  { name := "a lifetime inside a loop", rule := "ops.using", accept := true, run := some (.returned "5"),
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .loop "L" (blk (usingShr "u32" "e" "r" "x" "a" ++ readRef "u32" "v" "r" "a" ++
        endShr "u32" "e" "a" ++ [.end_ "v", .end_ "r", .brk "L"])),
      .ret (mv "x") [] ] },
  { name := "a reference passed to a function", rule := "life.alive-explicit", accept := true, run := some (.returned "5"),
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      [letv "v" u32 (call "get" [.val (cp "r")] [.shr "a"])] ++ endShr "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "a reference returned at the lifetime it came in with", rule := "life.one-lifetime", accept := true, run := some (.returned "5"),
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      [letv "r2" (.named "_") (call "same" [.val (cp "r")])] ++ readRef "u32" "v" "r2" "a" ++
      endShr "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "a function returns a reference to its own local", rule := "ops.using.key", accept := false,
    prog := withFns [
      { name := "dangle", lparams := ["k"], ret := refT "u32" (tv "k"), body := some (blk ([
          letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ endShr "u32" "e" "a" ++
          [.ret (cp "r") []])) },
      mainFn .unit [ retU ]] },
  { name := "a reference passed after its lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++
      endShr "u32" "e" "a" ++ [letv "v" u32 (call "get" [.val (cp "r")] [.shr "a"]), .ret (mv "v") []]) },
  { name := "a reference passed with another lifetime's token", rule := "life.alive-explicit", accept := false,
    prog := prog u32 ([letv "x" u32 (.use (.nat 5)), letv "y" u32 (.use (.nat 6))] ++
      usingShr "u32" "e" "r" "x" "a" ++ usingShr "u32" "f" "s" "y" "b" ++
      [letv "v" u32 (call "get" [.val (cp "r")] [.shr "b"])] ++
      endShr "u32" "f" "b" ++ endShr "u32" "e" "a" ++ [.ret (mv "v") []]) },
  { name := "field moved without unpack", rule := "core.check.move", accept := false,
    prog := withFns [makeBox, mainFn .unit [
      letv "b" Box (call "make" []),
      letv "p" ptrT (.use (.move (.field "b" "p"))),
      retU ]] } ]


/-- Boundaries of the accepted core decisions. Rejections remain rejected
when the raw interpreter can run the bytes: ownership is a static rule. -/
def decisionTests : List Test :=
  let plain : StructDecl := { name := "PlainMove", fields := [("n",u32)], plain := true }
  let lin : StructDecl := { name := "Counter", fields := [("n",u32)], linear := true }
  let p (body : List Stmt) := { (prog .unit body) with structs := base.structs ++ [plain,lin] }
  let create := letv "x" (.named "PlainMove") (.struct "PlainMove" [("n",.nat 3)])
  let moveOne := ite (.bool true) (blk [letv "y" (.named "PlainMove") (.use (mv "x")), .end_ "y"]) .skip
  [
    { name := "opening an empty linear parent does not consume it", rule := "core.check.destruct", accept := false,
      prog := prog .unit [letv "t" Ticket (.struct "Ticket" []), .unpack "t", .end_ "t", retU] },
    { name := "destruct consumes an empty linear parent", rule := "core.check.destruct", accept := true, run := some (.returned "()"),
      prog := prog .unit [letv "t" Ticket (.struct "Ticket" []), .destruct "t", .end_ "t", retU] },
    { name := "changing a plain field retains the linear parent", rule := "core.check.destruct", accept := false,
      prog := p [letv "x" (.named "Counter") (.struct "Counter" [("n",.nat 1)]), .unpack "x",
        letv "old" u32 (.use (.move (.field "x" "n"))), .assign (.field "x" "n") (.use (.nat 2)), .end_ "x", retU] },
    { name := "destruct keeps obligations of linear children", rule := "core.check.destruct", accept := false,
      prog := { (prog .unit [letv "t" Ticket (.struct "Ticket" []),
        letv "x" (.named "Outer") (.struct "Outer" [("t",mv "t")]), .destruct "x", .end_ "x", retU]) with
        structs := base.structs ++ [{ name := "Outer", fields := [("t",Ticket)], linear := true }] } },
    { name := "an unused plain local may be unavailable after a join", rule := "core.check.join", accept := true, run := some (.returned "()"),
      prog := p [create,moveOne,.end_ "x",retU] },
    { name := "an unavailable plain local cannot be read", rule := "core.check.join", accept := false,
      prog := p [create,moveOne,letv "z" (.named "PlainMove") (.use (mv "x")),retU] },
    { name := "an unavailable plain local can be initialized again", rule := "core.check.join", accept := true, run := some (.returned "()"),
      prog := p [create,moveOne,.assign (.loc "x") (.struct "PlainMove" [("n",.nat 8)]),.end_ "x",retU] },
    { name := "a linear parent cannot be consumed twice", rule := "core.check.destruct", accept := false,
      prog := prog .unit [letv "t" Ticket (.struct "Ticket" []),.destruct "t",.destruct "t",retU] }
  ] ++
  ([8,16,32,64,128].flatMap fun w =>
    [ { name := s!"the maximum u{w} literal retains its width", rule := "core.check.literal", accept := true,
        run := some (.returned (toString (2^w-1))), prog := prog (.int w) [.ret (.integer w false (Int.ofNat (2^w-1))) []] },
      { name := s!"the minimum i{w} literal is one value", rule := "core.check.literal", accept := true,
        run := some (.returned (toString (-(Int.ofNat (2^(w-1)))))), prog := prog (.sint w) [.ret (.integer w true (-(Int.ofNat (2^(w-1))))) []] },
      { name := s!"a u{w} literal never truncates", rule := "core.check.literal", accept := false,
        prog := prog (.int w) [.ret (.integer w false (Int.ofNat (2^w))) []] },
      { name := s!"an i{w} literal above its maximum is rejected", rule := "core.check.literal", accept := false,
        prog := prog (.sint w) [.ret (.integer w true (Int.ofNat (2^(w-1)))) []] }
    ])

/-- Permission state is versioned independently of its stable type. -/
def stateTests : List Test :=
  let value := fun k => (tv k).proj "value"
  let forget : FnDecl := { name := "forget", lparams := ["p"], needs := [⟨"pt",.mut,PointsTo (tv "p")⟩], body := some retU }
  let keep : FnDecl := { forget with name := "keep", givesP := [eq ((tv "final pt").proj "value") (value "pt")] }
  let touch := letv "u" .unit (call "forget" [] [.mut "pt"])
  let cleanup := [letv "taken" u32 (call "take" [.val (cp "p")] [.own "pt"] ["empty"]), letv "freed" .unit (call "free" [.val (cp "p")] [.own "empty"])]
  let double : FnDecl := { name := "double", lparams := ["p"], needs := [⟨"a",.mut,PointsTo (tv "p")⟩,⟨"b",.shr,PointsTo (tv "p")⟩], body := some retU }
  let mk := fun body => withFns [forget,keep,double,mainFn .unit (allocInit "p" "empty" "pt" 7 ++ body ++ cleanup ++ [retU])]
  [ { name := "a permission cannot be shared and consumed by the same call", rule := "core.check.apart", accept := false,
      prog := { perms := [("P",false)], fns := [
        { name := "consume", trusted := some "test primitive consumes its declared permission", needs := [⟨"a",.shr,.perm "P" (.nat 0)⟩,⟨"b",.val,.perm "P" (.nat 0)⟩] },
        { name := "main", needs := [⟨"p",.val,.perm "P" (.nat 0)⟩], body := some (blk [
          letv "u" .unit (call "consume" [] [.shr "p",.own "p"]),retU]) }] } },
    { name := "zero-sized fields add no payload to a struct", rule := "types.zero-size", accept := true, run := some (.returned "7"),
      prog := { (prog u32 [letv "x" (.named "MixedZero") (.struct "MixedZero" [("before",.unit),("n",.nat 7),("after",.unit)]),.ret (.copy (.field "x" "n")) []]) with
        structs := base.structs ++ [{ name := "MixedZero", fields := [("before",.unit),("n",u32),("after",.unit)], plain := true }] } },
    { name := "a permission exposes its value as state", rule := "core.check.call", accept := true,
      prog := mk [prove (eq (value "pt") (.nat 7))] },
    { name := "an exclusive permission argument cannot alias a shared argument", rule := "core.check.apart", accept := false,
      prog := mk [letv "u" .unit (call "double" [] [.mut "pt",.shr "pt"])] },
    { name := "a mutable permission call forgets its old state", rule := "core.check.call", accept := false,
      prog := mk [touch,prove (eq (value "pt") (.nat 7))] },
    { name := "a mutable permission postcondition restores knowledge", rule := "core.check.call", accept := true,
      prog := mk [letv "u" .unit (call "keep" [] [.mut "pt"]),prove (eq (value "pt") (.nat 7))] },
    { name := "facts about values read before a permission changes stay true", rule := "core.ctx.read", accept := true,
      prog := mk [letv "old" u32 (call "read" [.val (cp "p")] [.shr "pt"]),touch,prove (eq (tv "old") (.nat 7))] },
    { name := "permission state is merged at a branch", rule := "core.check.join", accept := false,
      prog := mk [ite (.bool true) (blk [touch,.end_ "u"]) .skip,prove (eq (value "pt") (.nat 7))] },
    { name := "permission state is fresh at a loop head", rule := "core.check.loop", accept := false,
      prog := mk [.loop "L" (blk [prove (eq (value "pt") (.nat 7)),touch,.end_ "u",.cont "L"])] },
    { name := "a reused permission name does not reuse its old state", rule := "core.check.call", accept := false,
      prog := withFns [mainFn .unit (allocInit "p" "empty" "pt" 7 ++ [
        letv "old" u32 (call "take" [.val (cp "p")] [.own "pt"] ["empty"]),
        letv "again" .unit (call "init" [.val (cp "p"),.val (.nat 9)] [.own "empty"] ["pt"]),
        prove (eq (value "pt") (.nat 7))] ++ cleanup ++ [retU])] },
    { name := "an accessor keeps a borrowed scope token until release", rule := "core.check.accessor", accept := false,
      prog := prog .unit ([letv "x" u32 (.use (.nat 5))] ++ usingShr "u32" "e" "r" "x" "a" ++ [
        .holdCall "read" "Ref.deref.u32" [.val (cp "r")] [.shr "a"] [],
        letv "done" .unit (call "Lending.exit.u32" [.shr (.loc "e")] [.own "a"]),
        .release "read",.release "e",retU]) },
    { name := "zero-sized array elements retain their logical length", rule := "types.zero-size", accept := true, run := some (.returned "3"),
      prog := prog u32 [letv "xs" (.array .unit 3) (.array [.unit,.unit,.unit]),letv "n" u32 (.len (.loc "xs")),.ret (mv "n") []] },
    { name := "zero-sized call results retain effects", rule := "types.zero-size", accept := true, run := some (.returned "2"),
      prog := withFns [
        { name := "tick", params := [⟨"n",.mut,u32⟩], body := some (blk [
          letv "old" u32 (.use (mv "n")),.assign (.loc "n") (.prim "add" (mv "old") (.nat 1)),retU]) },
        mainFn u32 [letv "n" u32 (.use (.nat 0)),letv "a" .unit (call "tick" [.mut (.loc "n")]),letv "b" .unit (call "tick" [.mut (.loc "n")]),.ret (mv "n") []] ] }
  ]

/-- A function of `u32` parameters with the hyps preconditions, whose
body proves `goal` and returns. It is checked and never called. -/
def claim (params : List String) (hyps : List Term) (goal : Term) : Program :=
  withFns [
    { name := "claim", params := params.map (fun x => ⟨x, .val, u32⟩), needsP := hyps,
      body := some (blk [prove goal, retU]) },
    mainFn .unit [retU]]

def le (a b : Term) : Term := Term.mk2 "le" a b
def ne (a b : Term) : Term := Term.mk2 "ne" a b
def sub (a b : Term) : Term := Term.mk2 "sub" a b
def mul (a b : Term) : Term := Term.mk2 "mul" a b

/-- A divisor that is a difference: `100 / (n - i)`. -/
def gap (hyps : Term) : Program :=
  withFns [
    { name := "gap", params := [⟨"i", .val, u32⟩, ⟨"n", .val, u32⟩], needsP := [hyps], ret := u32,
      body := some (blk [
        letv "d" u32 (.prim "sub" (cp "n") (cp "i")),
        letv "r" u32 (.prim "div" (.nat 100) (cp "d")),
        .ret (mv "r") [] ]) },
    mainFn .unit [retU]]

def linearTests : List Test :=
  let a := tv "a"; let b := tv "b"; let c := tv "c"; let d := tv "d"
  let n (k : Nat) : Term := .nat k
  [ { name := "linear chains two strict bounds", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c"] [lt a b, lt b c] (lt a c) },
    { name := "linear does not chain bounds that face the same way", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b", "c"] [lt a b, lt c b] (lt a c) },
    { name := "linear adds bounds", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c", "d"] [le a b, lt c d] (lt (add a c) (add b d)) },
    { name := "linear counts a strict bound as one apart", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [lt a b] (le (add a (n 1)) b) },
    { name := "linear does not make a bound strict", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b"] [le a b] (lt a b) },
    { name := "linear makes a bound strict where the ends differ", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [le a b, ne a b] (lt a b) },
    { name := "linear narrows a range one excluded value at a time", rule := "logic.hole.linear", accept := true,
      prog := claim ["a"] [lt a (n 3), ne a (n 0), ne a (n 2), le (n 0) a] (eq a (n 1)) },
    { name := "linear leaves a range with two values open", rule := "logic.hole.linear", accept := false,
      prog := claim ["a"] [lt a (n 3), ne a (n 0), le (n 0) a] (eq a (n 1)) },
    { name := "linear proves an equality from both bounds", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [le a b, le b a] (eq a b) },
    { name := "linear multiplies by a literal", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [lt a b] (lt (mul (n 3) a) (mul b (n 3))) },
    { name := "linear reasons over whole numbers", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [lt (mul (n 2) a) (add (mul (n 2) b) (n 1))] (le a b) },
    { name := "linear rounds a bound to a whole number", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c"]
        [le (mul (n 2) a) (add (mul (n 2) b) (n 1)), le (add (mul (n 2) b) (n 1)) (mul (n 2) a)] (eq c (n 7)) },
    { name := "linear sees that an even number is not odd", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c"] [eq c (mul (n 2) a)] (ne c (add (mul (n 2) b) (n 1))) },
    { name := "linear takes a product of two unknowns as an atom", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c", "d"] [lt (mul a b) c, lt c d] (lt (mul a b) d) },
    { name := "linear knows nothing of a product of two unknowns", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b"] [lt (n 0) a, lt (n 0) b] (lt (n 0) (mul a b)) },
    { name := "linear undoes a difference that is known not to go below zero", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [le b a] (eq (add (sub a b) b) a) },
    { name := "linear does not undo a difference that may go below zero", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b"] [] (eq (add (sub a b) b) a) },
    { name := "linear learns the order from a difference above zero", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b"] [lt (n 0) (sub a b)] (lt b a) },
    { name := "linear does not take an unknown to be at least zero", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b"] [] (le a (add a b)) },
    { name := "facts that contradict each other prove anything", rule := "logic.hole.linear", accept := true,
      prog := claim ["a", "b", "c"] [lt a b, lt b a] (eq c (n 7)) },
    { name := "a proposition and its negation prove anything", rule := "logic.hole.linear", accept := true,
      prog := claim ["a"] [.app (.const "even") a, (Term.app (.const "even") a).not_] (eq a (n 7)) },
    { name := "linear does not look inside an atom", rule := "logic.hole.linear", accept := false,
      prog := claim ["a", "b"] [le a b, le b a] (eq (.app (.const "f") a) (.app (.const "f") b)) },
    { name := "division by a difference known to be positive", rule := "logic.hole.linear", accept := true,
      prog := gap (lt (tv "i") (tv "n")) },
    { name := "division by a difference that may be zero", rule := "logic.hole.linear", accept := false,
      prog := gap (le (tv "i") (tv "n")) } ]

/-- Logical naturals are unbounded, independently of the bounded linear
procedure. -/
def naturalTests : List Test := Id.run do
  let huge := 2^128
  let q (name : String) (goal : Term) (accept : Bool) : Test :=
    { name := name, rule := "logic.hole", accept := accept,
      prog := prog .unit [prove goal, retU] }
  return [
    q "a logical product exceeds u64" (eq (Term.mk2 "mul" (.nat (2^63)) (.nat 2)) (.nat (2^64))) true,
    q "a logical sum exceeds u128" (eq (add (.nat huge) (.nat 9)) (.nat (huge + 9))) true,
    q "a logical product does not wrap" (eq (Term.mk2 "mul" (.nat (2^63)) (.nat 2)) (.nat 0)) false,
    q "large logical comparison" (lt (.nat (huge - 1)) (.nat huge)) true,
    q "large logical comparison is strict" (lt (.nat huge) (.nat huge)) false,
    q "large logical division" (eq (Term.mk2 "div" (.nat (huge + 17)) (.nat huge)) (.nat 1)) true,
    q "large logical subtraction" (eq (Term.mk2 "sub" (.nat (huge + 17)) (.nat huge)) (.nat 17)) true ]

def booleanTests : List Test := [false,true].flatMap fun x =>
  [false,true].map fun y =>
    { name := s!"boolean order {x} before {y}", rule := "gen.std.bool", accept := true,
      run := some (.returned (if !x && y then "true" else "false")),
      prog := prog .bool [letv "b" .bool (.prim "lt" (.bool x) (.bool y)),
        prove (eq (tv "b") (.bool (!x && y))), .ret (cp "b") []] }

def textTests : List Test :=
  let text : StaticDecl := { name := "TEXT", ty := .str, init := .bytes ("é" ++ String.singleton (Char.ofNat 0) ++ "🙂") }
  [
    { name := "a text literal length counts UTF-8 bytes", rule := "text.str", accept := true,
      run := some (.returned "7"), prog := withCore u32 [
        letv "n" u32 (.len (.stat text.name)), prove (eq (tv "n") (.nat 7)), .ret (mv "n") [] ] [text] },
    { name := "a text literal is immutable", rule := "text.static", accept := false,
      prog := withCore .unit [retU] [{text with isMut := true}] }
  ]

def charTests : List Test := [
  { name := "a character converts to its scalar code", rule := "text.char", accept := true,
    run := some (.returned "128512"), prog := prog u32 [
      letv "c" .char (.use (.char 0x1F600)),
      letv "n" u32 (.unary .charCode (cp "c")),
      prove (Term.mk2 "le" (tv "n") (.nat 0x10FFFF)),
      .ret (mv "n") [] ] },
  { name := "a character from a proved scalar code", rule := "text.char", accept := true,
    run := some (.returned "42"), prog := prog u32 [
      letv "c" .char (.unary .charFrom (.nat 42)),
      letv "n" u32 (.unary .charCode (mv "c")),
      .ret (mv "n") [] ] },
  { name := "a surrogate is not a character literal", rule := "text.char", accept := false,
    prog := prog .unit [letv "c" .char (.use (.char 0xD800)), retU] },
  { name := "a surrogate cannot be converted to a character", rule := "text.char", accept := false,
    prog := prog .unit [letv "c" .char (.unary .charFrom (.nat 0xD800)), retU] }
]

def floatTests : List Test := [
  { name := "a float preserves a NaN payload in a bit round trip", rule := "ops.float.bits", accept := true,
    run := some (.returned "2143363909"), prog := prog u32 [
      letv "x" (.float 32) (.unary .floatFromBits (.nat 0x7FC12345)),
      letv "bits" u32 (.unary .floatToBits (mv "x")),
      prove (eq (tv "bits") (.nat 0x7FC12345)),
      .ret (mv "bits") [] ] },
  { name := "a float is not an integer arithmetic operand", rule := "types.float.opaque", accept := false,
    prog := prog .unit [
      letv "x" (.float 32) (.unary .floatFromBits (.nat 0)),
      letv "wrong" u32 (.prim "add" (cp "x") (cp "x")),
      retU ] }
]

def tests : List Test := floatTests ++ charTests ++ textTests ++ previousTests ++ decisionTests ++ stateTests ++ linearTests ++ naturalTests ++ booleanTests

structure Report where
  test : Test
  verdict : Except String Unit
  outcome : Outcome

def _root_.Proverb.Outcome.show : Outcome → String
  | .returned v => s!"returns {v}"
  | .aborted => "aborts"
  | .stuck why => s!"STUCK: {why}"
  | .outOfFuel => "out of fuel"

def _root_.Proverb.Outcome.isStuck : Outcome → Bool
  | .stuck _ => true
  | _ => false

def runTest (t : Test) (kernelEnvironment : Option Lean.Environment := none) : Report :=
  { test := t, verdict := checkProgram t.prog kernelEnvironment, outcome := runMain t.prog }

/-- A test passes when the checker gives the required verdict and, if the
program is accepted, running it is not stuck and gives the expected result. -/
def Report.ok (r : Report) : Bool :=
  let accepted := match r.verdict with | .ok _ => true | .error _ => false
  accepted == r.test.accept
  && (!accepted || (!r.outcome.isStuck && (match r.test.run with
        | some o => o == r.outcome
        | none => true)))

def Report.line (r : Report) : String :=
  let v := match r.verdict with
    | .ok _ => "accept"
    | .error e => s!"reject ({e})"
  let mark := if r.ok then "ok  " else "FAIL"
  s!"{mark} {r.test.name} [{r.test.rule}]\n       checker: {v}\n       run:     {r.outcome.show}"

end Proverb.Litmus
