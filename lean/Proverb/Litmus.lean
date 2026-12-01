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
/-- `PointsTo(p, v)`: the cell at `p` holds `v`. -/
def PointsTo (p v : Term) : Ty := .perm "PointsTo" (Term.mk2 "at" p v)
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

/-- The declarations every test shares: one-cell memory, a linear ticket. -/
def base : Program := {
  structs := [
    { name := "Ticket", fields := [] },
    { name := "Box", fields := [("p", ptrT), ("val", u32), ("own", PointsTo (tv "p") (tv "val"))] } ],
  enums := [ { name := "Res", variants := [("Ok", []), ("Err", [Ticket])] } ],
  perms := [("PointsTo", true), ("Uninit", true)],
  fns := [
    { name := "alloc", ret := ptrT, gives := [("u", Uninit (tv "result"))] },
    { name := "init", params := [⟨"p", .val, ptrT⟩, ⟨"x", .val, u32⟩],
      needs := [⟨"u", .val, Uninit (tv "p")⟩], gives := [("pt", PointsTo (tv "p") (tv "x"))] },
    { name := "read", params := [⟨"p", .val, ptrT⟩], lparams := ["v"],
      needs := [⟨"pt", .shr, PointsTo (tv "p") (tv "v")⟩], ret := u32, givesP := [eq (tv "result") (tv "v")] },
    { name := "take", params := [⟨"p", .val, ptrT⟩], lparams := ["v"],
      needs := [⟨"pt", .val, PointsTo (tv "p") (tv "v")⟩],
      ret := u32, gives := [("u", Uninit (tv "p"))], givesP := [eq (tv "result") (tv "v")] },
    -- reads through a reference of any lifetime, given that lifetime's token
    { name := "get", params := [⟨"r", .val, .ref (tv "k") false u32⟩], lparams := ["k"],
      needs := [⟨"a", .shr, .perm "Alive" (tv "k")⟩], ret := u32,
      body := some (blk [letv "v" u32 (.deref "r" "a"), .ret (mv "v") []]) },
    -- returns the reference it was given, at the same lifetime
    { name := "same", params := [⟨"r", .val, .ref (tv "k") false u32⟩], lparams := ["k"],
      ret := .ref (tv "k") false u32, body := some (.ret (.move (.loc "r")) []) },
    -- returns its argument; its contract says nothing, so the result is unknown to the checker
    { name := "opaque", params := [⟨"x", .val, u32⟩], ret := u32, body := some (.ret (.move (.loc "x")) []) },
    { name := "free", params := [⟨"p", .val, ptrT⟩], needs := [⟨"u", .val, Uninit (tv "p")⟩] },
    { name := "mint", ret := Ticket },
    { name := "redeem", params := [⟨"t", .val, Ticket⟩] } ] }

def withFns (fs : List FnDecl) : Program := { base with fns := base.fns ++ fs }
def mainFn (ret : Ty) (body : List Stmt) : FnDecl := { name := "main", ret := ret, body := some (blk body) }
def prog (ret : Ty) (body : List Stmt) : Program := withFns [mainFn ret body]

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

def primitiveTests : List Test := [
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

def loweringTests : List Test := [
  { name := "a struct literal and a borrowed field", rule := "core.check.call", accept := true,
    run := some (.returned "5"), prog := pairProgram [
      letv "pair" (.named "Pair") (.struct "Pair" [("a", .nat 4), ("b", .nat 9)]),
      .unpack "pair", letv "unit" .unit (call "bump" [.mut (.field "pair" "a")]),
      .pack "pair", .ret (.copy (.field "pair" "a")) []] },
  { name := "an empty runtime struct literal", rule := "core.check.end", accept := true,
    run := some (.returned "()"), prog := prog .unit [
      letv "t" Ticket (.struct "Ticket" []), .unpack "t", .end_ "t", retU] },
  { name := "an enum arm with no runtime payload", rule := "core.check.case", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      letv "r" Res (.enum "Res" "Ok" []),
      .caseE (mv "r") (.cons "Ok" [] (.ret (.nat 7) [])
        (.cons "Err" ["ticket"] (blk [letv "u" .unit (call "redeem" [.val (mv "ticket")]), .ret (.nat 9) []]) .nil))] },
  { name := "nested references retain their runtime addresses", rule := "life.lend", accept := true,
    run := some (.returned "5"), prog := prog u32 [
      letv "x" u32 (.use (.nat 5)), .lend "r" "x" "a" false,
      .lend "rr" "r" "b" false, .lend "rrr" "rr" "c" false,
      letv "v" (.named "_") (.deref "rrr" "c"),
      letv "w" (.named "_") (.deref "v" "b"),
      letv "n" u32 (.deref "w" "a"),
      .unlend "rr" "c", .unlend "r" "b", .unlend "x" "a", .ret (cp "n") []] },
  { name := "a local introduced by both branches", rule := "core.check.join", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      .ite (.bool true) (letv "x" u32 (.use (.nat 7))) (letv "x" u32 (.use (.nat 9))),
      .ret (cp "x") []] },
  { name := "only the returning branch introduces a local", rule := "core.check.join", accept := true,
    run := some (.returned "7"), prog := prog u32 [
      .ite (.bool true) (letv "x" u32 (.use (.nat 7))) (.ret (.nat 9) []),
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
    run := some (.returned "7"), prog := prog u32 [.assert (.bool true), .ret (.nat 7) []] },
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
      .ite (cp "zero")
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
  { name := "a published alias cannot qualify its target", rule := "trust.abi", accept := false,
    prog := { (prog u32 [.ret (.nat 7) []]) with
      structs := base.structs ++ [{ name := "Pair", copy := true, plain := true, fields := [("value", u32)] }],
      typeExports := [("ProverbPair", .named "Pair")] } },
  { name := "nested extern type opt in is required", rule := "trust.abi", accept := false,
    prog := { (prog u32 [.ret (.nat 7) []]) with structs := base.structs ++ [
      { name := "Inner", copy := true, plain := true, fields := [("value", u32)] },
      { name := "Outer", linkage := .c, copy := true, plain := true, fields := [("inner", .named "Inner")] }] } },
  { name := "nested extern types qualify recursively", rule := "trust.abi", accept := true,
    prog := { (externProgram { externIdentity with params := [⟨"x", .val, .named "Outer"⟩], ret := .named "Outer", body := some (.ret (cp "x") []) }) with structs := base.structs ++ [
      { name := "Inner", linkage := .c, copy := true, plain := true, fields := [("value", u32)] },
      { name := "Outer", linkage := .exported "ProverbOuter", copy := true, plain := true, fields := [("inner", .named "Inner")] }] } },
  { name := "an unused extern enum has no admitted representation", rule := "trust.abi", accept := false,
    prog := { (prog u32 [.ret (.nat 7) []]) with enums := [
      { name := "Choice", linkage := .c, copy := true, plain := true, variants := [("A", []), ("B", [])] }] } },
  { name := "an unused extern type cannot contain a permission", rule := "trust.abi", accept := false,
    prog := { (prog u32 [.ret (.nat 7) []]) with structs := base.structs ++ [
      { name := "Hidden", linkage := .c, copy := true, plain := true, fields := [("own", .perm "K" (.nat 0))] }] } },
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
    prog := externProgram { externIdentity with body := none } },
  { name := "duplicate foreign export names", rule := "trust.abi.export", accept := false,
    prog := withFns [externIdentity, { externIdentity with name := "other" }, mainFn .unit [retU]] } ]

def tests : List Test := primitiveTests ++ loweringTests ++ foreignTests ++ [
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
      .ite (.bool true) (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"]) .skip,
      retU ] },
  { name := "branches agree", rule := "core.check.join", accept := true, run := some (.returned "()"),
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      .ite (.bool true)
        (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"])
        (blk [letv "r" .unit (call "redeem" [.val (mv "t")]), .end_ "r"]),
      retU ] },
  { name := "counting loop", rule := "core.check.loop", accept := true, run := some (.returned "3"),
    prog := prog u32 [
      letv "i" u32 (.use (.nat 0)),
      .loop "L" (blk [
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        .ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "L"]),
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
        .prove (eq (tv "i") (.nat 0)),
        letv "j" u32 (.prim "add" (mv "i") (.nat 1)),
        .assign (.loc "i") (.use (mv "j")),
        .end_ "j",
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        .ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "L"]),
        .cont "L" ]),
      .ret (mv "i") [] ] },
  { name := "continue to an outer loop from an inner one", rule := "core.check.loop", accept := true, run := some (.returned "3"),
    prog := prog u32 [
      letv "i" u32 (.use (.nat 0)),
      .loop "A" (.loop "B" (blk [
        letv "c" .bool (.prim "lt" (cp "i") (.nat 3)),
        .ite (cp "c") (.end_ "c") (blk [.end_ "c", .brk "A"]),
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
      .prove (eq (tv "v") (.nat 7)),
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      .ret (mv "v") [] ]) },
  { name := "a false claim about a cell", rule := "logic.prove", accept := false,
    prog := prog u32 (allocInit "p" "u" "pt" 7 ++ [
      letv "v" u32 (call "read" [.val (cp "p")] [.shr "pt"]),
      .prove (eq (tv "v") (.nat 8)),
      letv "w" u32 (call "take" [.val (cp "p")] [.own "pt"] ["u2"]),
      letv "r" .unit (call "free" [.val (cp "p")] [.own "u2"]),
      .ret (mv "v") [] ]) },
  { name := "the caller learns what &mut did", rule := "fn.accessor.final", accept := true, run := some (.returned "2"),
    prog := withFns [bump, mainFn u32 [
      letv "a" u32 (.use (.nat 1)),
      letv "r" .unit (call "bump" [.mut (.loc "a")]),
      .prove (eq (tv "a") (.nat 2)),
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
      .ite (cp "c") (blk [letv "d" u32 (.prim "div" (.nat 100) (cp "x")), .end_ "d"]) .skip,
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
      .ite (cp "c") .skip .skip,
      letv "d" u32 (.prim "div" (.nat 100) (cp "x")),
      retU ] },
  { name := "assert, then divide", rule := "ops.assert", accept := true, run := some .aborted,
    prog := prog .unit [
      letv "x" u32 (call "opaque" [.val (.nat 0)]),
      letv "c" .bool (.prim "lt" (.nat 0) (cp "x")),
      .assert (cp "c"),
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
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      letv "v" u32 (.deref "r" "a"),
      .unlend "x" "a",
      .ret (mv "v") [] ] },
  { name := "reference used after its lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      .unlend "x" "a",
      letv "v" u32 (.deref "r" "a"),
      .ret (mv "v") [] ] },
  { name := "lent local goes out of scope", rule := "ops.using", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      .end_ "x",
      letv "v" u32 (.deref "r" "a"),
      .unlend "x" "a",
      .ret (mv "v") [] ] },
  { name := "a lifetime that is never ended", rule := "ops.using.token", accept := false,
    prog := prog .unit [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      retU ] },
  { name := "lent local moved", rule := "ops.using", accept := false,
    prog := prog .unit [
      letv "t" Ticket (call "mint" []),
      .lend "r" "t" "a" false,
      letv "s" .unit (call "redeem" [.val (mv "t")]),
      .unlend "t" "a",
      retU ] },
  { name := "write through an exclusive reference", rule := "life.lend.final", accept := true, run := some (.returned "9"),
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" true,
      .store "r" (.nat 9) "a",
      .unlend "x" "a",
      .ret (mv "x") [] ] },
  { name := "exclusively lent local read", rule := "ops.using", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" true,
      letv "v" u32 (.use (cp "x")),
      .unlend "x" "a",
      .ret (mv "v") [] ] },
  { name := "the token of another lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      letv "y" u32 (.use (.nat 6)),
      .lend "r" "x" "a" false,
      .lend "s" "y" "b" false,
      .unlend "x" "a",
      letv "v" u32 (.deref "r" "b"),
      .unlend "y" "b",
      .ret (mv "v") [] ] },
  { name := "a lifetime opened in one branch only", rule := "core.check.join", accept := false,
    prog := prog .unit [
      letv "x" u32 (.use (.nat 5)),
      .ite (.bool true) (.lend "r" "x" "a" false) .skip,
      retU ] },
  { name := "a lifetime inside a loop", rule := "ops.using", accept := true, run := some (.returned "5"),
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .loop "L" (blk [
        .lend "r" "x" "a" false,
        letv "v" u32 (.deref "r" "a"),
        .unlend "x" "a",
        .end_ "v", .end_ "r",
        .brk "L" ]),
      .ret (mv "x") [] ] },
  { name := "a reference passed to a function", rule := "life.alive-explicit", accept := true, run := some (.returned "5"),
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      letv "v" u32 (call "get" [.val (cp "r")] [.shr "a"]),
      .unlend "x" "a",
      .ret (mv "v") [] ] },
  { name := "a reference returned at the lifetime it came in with", rule := "life.one-lifetime", accept := true, run := some (.returned "5"),
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      letv "r2" (.named "_") (call "same" [.val (cp "r")]),
      letv "v" u32 (.deref "r2" "a"),
      .unlend "x" "a",
      .ret (mv "v") [] ] },
  { name := "a function returns a reference to its own local", rule := "ops.using.key", accept := false,
    prog := withFns [
      { name := "dangle", lparams := ["k"], ret := .ref (tv "k") false u32, body := some (blk [
          letv "x" u32 (.use (.nat 5)),
          .lend "r" "x" "a" false,
          .unlend "x" "a",
          .ret (cp "r") [] ]) },
      mainFn .unit [ retU ]] },
  { name := "a reference passed after its lifetime", rule := "life.alive-explicit", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      .lend "r" "x" "a" false,
      .unlend "x" "a",
      letv "v" u32 (call "get" [.val (cp "r")] [.shr "a"]),
      .ret (mv "v") [] ] },
  { name := "a reference passed with another lifetime's token", rule := "life.alive-explicit", accept := false,
    prog := prog u32 [
      letv "x" u32 (.use (.nat 5)),
      letv "y" u32 (.use (.nat 6)),
      .lend "r" "x" "a" false,
      .lend "s" "y" "b" false,
      letv "v" u32 (call "get" [.val (cp "r")] [.shr "b"]),
      .unlend "x" "a",
      .unlend "y" "b",
      .ret (mv "v") [] ] },
  { name := "field moved without unpack", rule := "core.check.move", accept := false,
    prog := withFns [makeBox, mainFn .unit [
      letv "b" Box (call "make" []),
      letv "p" ptrT (.use (.move (.field "b" "p"))),
      retU ]] } ]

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

def runTest (t : Test) : Report :=
  { test := t, verdict := checkProgram t.prog, outcome := runMain t.prog }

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
