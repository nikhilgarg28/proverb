import Proverb.CoreSpec.StaticMutLitmus

/-!
# Atomic steps (`mach.atomic`)

```
struct Relaxed {}   struct Acquire {}   struct Release {}   struct SeqCst {}   // the orders
struct Permission {}                                                           // no run-time part

fn load<T, O>(p: Ptr<T>, o: O, by: &Permission) -> (T, Permission)
fn store<T, O>(p: Ptr<T>, v: T, o: O, by: &Permission)
fn swap<T, O>(p: Ptr<T>, v: T, o: O, by: &Permission) -> (T, Permission)       // and the arithmetic
fn compare_exchange<T, O, F>(p: Ptr<T>, expected: T, v: T, o: O, f: F, by: &Permission) -> (bool, T, Permission)
fn fence<O>(o: O, by: &Permission)
```

`Permission` stands for what the library's steps take and give: the core
checks only that it has no run-time part.
-/
namespace Proverb.CoreSpec.Kernel.AtomicLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (u32 u64 unit usize permission memSig let_ op p_ un)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int T)
open Proverb.CoreSpec.Kernel.StaticMutLitmus (static_ acquire release)

def i8 : Ty := .int 8 true false
def O : Ty := .param "O"
def F : Ty := .param "F"

def orderName : Order → String
  | .relaxed => "Relaxed" | .acquire => "Acquire" | .release => "Release" | .acqRel => "AcqRel" | .seqCst => "SeqCst"
def orders : List Order := [.relaxed, .acquire, .release, .acqRel, .seqCst]
def orderTy (o : Order) : Ty := .named (orderName o) [] [] []
def orderDecls : List StructDecl :=
  orders.map fun o => { name := orderName o, fields := [], copy := true, plain := true, order := some o }

def ops : List (String × AtomicOp) :=
  [("load", .load), ("store", .store), ("swap", .swap), ("compare_exchange", .compareExchange),
   ("fetch_add", .add), ("fetch_sub", .sub), ("fetch_and", .and), ("fetch_or", .or), ("fetch_xor", .xor),
   ("fetch_min", .min), ("fetch_max", .max), ("fence", .fence)]

def bound (n : String) : TyParam := { name := n }

/-- The signature of a step. -/
def stepSig (op : AtomicOp) : KernelLitmus.Sig :=
  let place : List (String × Mode × Ty) := if op == .fence then [] else [("p", .val, .ptr T)]
  let values : List (String × Mode × Ty) := (["expected", "v"].drop (2 - op.values)).map fun x => (x, .val, T)
  let orders : List (String × Mode × Ty) := [("o", .val, O), ("f", .val, F)].take op.orders
  let given : Ty := match op with
    | .store | .fence => unit
    | .compareExchange => .tuple [.bool, T, permission]
    | _ => .tuple [T, permission]
  { typeParams := (if op == .fence then [] else [bound "T"]) ++ (["O", "F"].take op.orders).map bound
    params := place ++ values ++ orders ++ [("by", .shr, permission)]
    ret := .owned given, intrinsic := some (.atomic op) }

/-- `let x = f::<t, ..orders>(p, ..values, ..orders, &by); rest`, where `p` is
the pointer in `pa`, `by` is in `by`, and each order is in a variable of its
name. The type arguments `types` are those of the call. -/
def stepAt (x f : String) (types : List Ty) (ret : Ty) (values : List (Operand KTm KTy)) (orders : List String)
    (rest : S) : S :=
  let place := if f == "fence" then [] else [p_ "pa"]
  let_ x ret (.call { callee := .fn f, types }
    (place ++ values.map .val ++ orders.map (fun o => .val (.copy (loc o))) ++ [.shr (loc "by")]) [] [] []) rest

/-- A step whose value goes to `x`. -/
def fetch (x f : String) (t : Ty) (values : List (Operand KTm KTy)) (o : Order) (rest : S) : S :=
  stepAt s!"r{x}" f [t, orderTy o] (.tuple [t, permission]) values [orderName o] <| .destruct (loc s!"r{x}") <|
  let_ x t (.use (.copy (.field (loc s!"r{x}") "0"))) <|
  let_ s!"g{x}" permission (.use (.copy (.field (loc s!"r{x}") "1"))) rest
def store (u : String) (t : Ty) (v : Operand KTm KTy) (o : Order) (rest : S) : S :=
  stepAt u "store" [t, orderTy o] unit [v] [orderName o] rest
def fence (u : String) (o : Order) (rest : S) : S := stepAt u "fence" [orderTy o] unit [] [orderName o] rest
/-- Whether it wrote goes to `done`, what it found to `x`. -/
def exchange (done x : String) (t : Ty) (expected v : Operand KTm KTy) (o f : Order) (rest : S) : S :=
  stepAt s!"r{x}" "compare_exchange" [t, orderTy o, orderTy f] (.tuple [.bool, t, permission]) [expected, v]
    [orderName o, orderName f] <| .destruct (loc s!"r{x}") <|
  let_ done .bool (.use (.copy (.field (loc s!"r{x}") "0"))) <|
  let_ x t (.use (.copy (.field (loc s!"r{x}") "1"))) <|
  let_ s!"g{x}" permission (.use (.copy (.field (loc s!"r{x}") "2"))) rest

/-- `body` with the orders and the permission in variables. -/
def given (body : S) : S :=
  orders.foldr (fun o rest => let_ (orderName o) (orderTy o) (.struct (orderTy o) [] []) rest) <|
    let_ "by" permission (.struct permission [] []) body

def byte (n : Int) (signed := false) : Operand KTm KTy := int n 8 signed
def give (x : String) : S := .ret (.copy (loc x)) []

/-- `fn bump<T, O>(p: Ptr<T>, v: T, o: O) -> T { fetch_add(p, v, o, &Permission {}).0 }` -/
def bumpSig : KernelLitmus.Sig :=
  { typeParams := [bound "T", { bound "O" with copy := true }], params := [("pa", .val, .ptr T), ("v", .val, T), ("o", .val, O)], ret := .owned T }
def bumpBody : S :=
  let_ "by" permission (.struct permission [] []) <|
  stepAt "r" "fetch_add" [T, O] (.tuple [T, permission]) [.move (loc "v")] ["o"] <| .destruct (loc "r") <|
  let_ "x" T (.use (.move (.field (loc "r") "0"))) <|
  let_ "g" permission (.use (.copy (.field (loc "r") "1"))) <| .ret (.move (loc "x")) []

def fns (sigs : List (String × KernelLitmus.Sig)) : List (String × KernelLitmus.Sig) :=
  sigs ++ (ops.map fun (n, op) => (n, stepSig op)).filter (fun (n, _) => !sigs.any (·.1 == n))

/-- A step on a static `CELL` of type `t`, which starts as `init`. -/
def case_ (name : String) (body : S) (expect := "ok") (t : Ty := u8) (init : Const := .int 7 8 false false)
    (ret : Ty := t) (sigs : List (String × KernelLitmus.Sig) := []) (structs : List StructDecl := orderDecls) : TraitCase :=
  let base := StaticMutLitmus.case_ name (given body) expect (ret := ret) (statics := [static_ "CELL" t (.const init)])
  { base with
    structs := base.structs ++ { name := "Permission", fields := [], phantom := true, copy := true, plain := true } :: structs
    fns := base.fns.filter (fun (n, _) => n != "load" && n != "store") ++ fns sigs ++
      [("bump", bumpSig), ("plain_store", memSig .store), ("cast", memSig .ptrCast)]
    bodies := base.bodies ++ [("bump", bumpBody)] }

/-- `body` with the pointer to `CELL` in `pa`, then `return x`. -/
def with_ (x : String) (body : S → S) (t : Ty := u8) (other : Operand KTm KTy := byte 99) : S :=
  acquire "a" "CELL" (.ret other []) (t := t) <| body <| release "a" "CELL" (t := t) <| give x

/-- One step on 7, and what is there afterwards. -/
def leaves (name f : String) (v : Int) (o : Order) (n : Int) : TraitCase × Option Int :=
  (case_ name (with_ "now" fun rest => fetch "old" f u8 [byte v] o <| fetch "now" "load" u8 [] .relaxed rest), some n)
/-- One step on 7 gives 7. -/
def finds (name f : String) (v : Int) (o : Order) : TraitCase × Option Int :=
  (case_ name (with_ "old" fun rest => fetch "old" f u8 [byte v] o rest), some 7)

def signed (name f : String) (v : Int) (n : Int) : TraitCase × Option Int :=
  (case_ name (t := i8) (init := .int (-3) 8 true false)
    (with_ "now" (t := i8) (other := byte 99 true) (fun rest =>
      fetch "old" f i8 [byte v true] .seqCst <| fetch "now" "load" i8 [] .seqCst rest)), some n)

/-- The bools `true` and `v` by `f`, as 1 or 0. -/
def bools (name f : String) (v : Bool) (n : Int) : TraitCase × Option Int :=
  (case_ name (t := .bool) (init := .bool true) (ret := u8)
    (acquire "a" "CELL" (.ret (byte 99) []) (t := .bool) <|
      fetch "old" f .bool [.const (.bool v)] .acqRel <| fetch "now" "load" .bool [] .acquire <|
      release "a" "CELL" (t := .bool) <|
      .case (.copy (loc "now")) "h" [("true", none, .ret (byte 1) []), ("false", none, .ret (byte 0) [])]), some n)

/-- A signature of the step `n` that the core refuses. -/
def refused (name n : String) (sig : KernelLitmus.Sig) : TraitCase × Option Int :=
  (case_ name (.ret (byte 0) []) "core.check.prim" (sigs := [(n, sig)]), none)

def loadSig := stepSig .load
def casSig := stepSig .compareExchange

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "a load" (with_ "now" fun rest => fetch "now" "load" u8 [] .acquire rest), some 7),
  (case_ "a store" (with_ "now" fun rest => store "u" u8 (byte 40) .release <| fetch "now" "load" u8 [] .relaxed rest), some 40),
  finds "a swap finds the old value" "swap" 40 .acqRel,
  leaves "a swap leaves the new value" "swap" 40 .acqRel 40,
  finds "an addition finds the old value" "fetch_add" 5 .relaxed,
  leaves "an addition" "fetch_add" 5 .relaxed 12,
  leaves "an addition wraps" "fetch_add" 250 .relaxed 1,
  leaves "a subtraction" "fetch_sub" 5 .release 2,
  leaves "a subtraction wraps" "fetch_sub" 8 .release 255,
  leaves "a bitwise and" "fetch_and" 13 .acquire 5,
  leaves "a bitwise or" "fetch_or" 13 .seqCst 15,
  leaves "a bitwise xor" "fetch_xor" 13 .seqCst 10,
  leaves "a minimum" "fetch_min" 200 .relaxed 7,
  leaves "a maximum" "fetch_max" 200 .relaxed 200,
  signed "a minimum of signed numbers" "fetch_min" 2 (-3),
  signed "a maximum of signed numbers" "fetch_max" 2 2,
  signed "a sum of signed numbers wraps" "fetch_sub" 127 126,
  bools "a bool's and" "fetch_and" false 0,
  bools "a bool's or" "fetch_or" false 1,
  bools "a bool's xor" "fetch_xor" true 0,
  bools "a bool's swap" "swap" false 0,
  (case_ "an exchange of the value that is there"
    (with_ "now" fun rest => exchange "done" "old" u8 (byte 7) (byte 40) .acqRel .relaxed <|
      fetch "now" "load" u8 [] .relaxed rest), some 40),
  (case_ "an exchange of another value"
    (with_ "now" fun rest => exchange "done" "old" u8 (byte 8) (byte 40) .acqRel .acquire <|
      fetch "now" "load" u8 [] .relaxed rest), some 7),
  (case_ "an exchange tells whether it wrote" (ret := .bool)
    (acquire "a" "CELL" (.ret (.const (.bool false)) []) <|
      exchange "done" "old" u8 (byte 7) (byte 40) .seqCst .seqCst <| release "a" "CELL" <| give "done"), none),
  (case_ "fences" (with_ "now" fun rest => fence "u" .relaxed <| fence "w" .acquire <| fence "y" .seqCst <|
      fetch "now" "load" u8 [] .relaxed rest), some 7),
  (case_ "a step on a wider number" (t := u64) (init := .int 7 64 false false)
    (with_ "now" (t := u64) (other := int 99 64 false) (fun rest =>
      fetch "old" "fetch_add" u64 [int 4294967296 64 false] .acqRel <| fetch "now" "load" u64 [] .acquire rest)), some 4294967303),
  -- A step needs its type and its order, so a function that is generic over
  -- them has a body of its own for each.
  (case_ "a step in a generic function"
    (with_ "now" fun rest =>
      let_ "old" u8 (.call { callee := .fn "bump", types := [u8, orderTy .relaxed] }
        [p_ "pa", .val (byte 5), .val (.copy (loc "Relaxed"))] [] [] []) <|
      let_ "older" u8 (.call { callee := .fn "bump", types := [u8, orderTy .seqCst] }
        [p_ "pa", .val (byte 6), .val (.copy (loc "SeqCst"))] [] [] []) <|
      fetch "now" "load" u8 [] .relaxed rest), some 18),
  (case_ "a step on a pointer" (t := u64) (init := .int 0 64 false false) (ret := u8)
    (acquire "a" "CELL" (.ret (byte 99) []) (t := u64) <|
      let_ "cell" (.ptr (.ptr u64)) (.call { callee := .fn "cast", types := [u64, .ptr u64] } [p_ "pa"] [] [] []) <|
      op "s" "plain_store" (.ptr u64) [p_ "cell", p_ "pa"] <|
      let_ "r" (.tuple [.bool, .ptr u64, permission])
        (.call { callee := .fn "compare_exchange", types := [.ptr u64, orderTy .acqRel, orderTy .acquire] }
          [p_ "cell", p_ "pa", p_ "pa", .val (.copy (loc "AcqRel")), .val (.copy (loc "Acquire")), .shr (loc "by")] [] [] []) <|
      let_ "done" .bool (.use (.copy (.field (loc "r") "0"))) <|
      release "a" "CELL" (t := u64) <|
      .case (.copy (loc "done")) "h" [("true", none, .ret (byte 1) []), ("false", none, .ret (byte 0) [])]), some 1),
  -- `fn.erase`: the call of an erased accessor is removed, and what it lends
  -- has no run-time part.
  (case_ "a step by what an erased function lends"
    (sigs := [("part_of", { params := [("by", .shr, permission)], ret := .places [(false, permission)], erased := true })])
    (with_ "now" fun rest =>
      .holdCall "part" { callee := .fn "part_of" } [.shr (loc "by")] [] [] [] <|
      let_ "r" (.tuple [u8, permission]) (.call { callee := .fn "load", types := [u8, orderTy .acquire] }
        [p_ "pa", .val (.copy (loc "Acquire")), .shr (loc "part")] [] [] []) <|
      .release "part" [] <| let_ "now" u8 (.use (.copy (.field (loc "r") "0"))) rest), some 7),
  -- `mach.value`: a value with no run-time part is stored without bytes.
  (case_ "a store of a value that has no run-time part"
    (with_ "now" fun rest =>
      let_ "cell" (.ptr permission) (.call { callee := .fn "cast", types := [u8, permission] } [p_ "pa"] [] [] []) <|
      op "s" "plain_store" permission [p_ "cell", .val (.copy (loc "by"))] <|
      fetch "now" "load" u8 [] .relaxed rest), some 7),
  refused "a load that takes no order" "load" { loadSig with params := [("p", .val, .ptr T), ("by", .shr, permission)] },
  refused "a load whose order is the value's type" "load"
    { loadSig with params := [("p", .val, .ptr T), ("o", .val, T), ("by", .shr, permission)] },
  refused "a load whose order is lent" "load"
    { loadSig with params := [("p", .val, .ptr T), ("o", .shr, O), ("by", .shr, permission)] },
  refused "a load that takes a value more" "load"
    { loadSig with params := [("p", .val, .ptr T), ("o", .val, O), ("n", .val, u8)] },
  refused "a load that changes a claim" "load"
    { loadSig with params := [("p", .val, .ptr T), ("o", .val, O), ("by", .mut, permission)] },
  refused "a load that gives nothing" "load" { loadSig with ret := .owned unit },
  refused "a load of another type" "load" { loadSig with ret := .owned (.tuple [u8, permission]) },
  refused "a load that gives a value more" "load" { loadSig with ret := .owned (.tuple [T, u8, permission]) },
  refused "a load at one type" "load"
    { loadSig with params := [("p", .val, .ptr u8), ("o", .val, O)], ret := .owned u8 },
  refused "an erased load" "load" { loadSig with erased := true },
  refused "a store that gives a value" "store" { stepSig .store with ret := .owned T },
  refused "an exchange with one order" "compare_exchange"
    { casSig with params := casSig.params.filter (·.1 != "f") },
  refused "an exchange that does not tell whether it wrote" "compare_exchange"
    { casSig with ret := .owned (.tuple [T, permission]) },
  refused "a fence that gives a value" "fence" { stepSig .fence with ret := .owned .bool },
  (case_ "an order with a field" (.ret (byte 0) []) "core.check.prim"
    (structs := orderDecls ++ [{ name := "Odd", fields := [("n", u8)], copy := true, plain := true, order := some .relaxed }]), none),
  (case_ "an order with a type parameter" (.ret (byte 0) []) "core.check.prim"
    (structs := orderDecls ++ [{ name := "Odd", typeParams := [bound "T"], fields := [], copy := true, plain := true, order := some .relaxed }]), none)]

/-- Steps that the library's bounds rule out, which are not built. -/
def notBuilt : List TraitCase := [
  case_ "a load that would release" (with_ "now" fun rest => fetch "now" "load" u8 [] .release rest),
  case_ "a store that would acquire" (with_ "now" fun rest => store "u" u8 (byte 1) .acquire <| fetch "now" "load" u8 [] .relaxed rest),
  case_ "a failed exchange that would release"
    (with_ "old" fun rest => exchange "done" "old" u8 (byte 7) (byte 40) .acqRel .release rest),
  case_ "an order that is none"
    (with_ "now" fun rest => stepAt "r" "load" [u8, permission] (.tuple [u8, permission]) [] ["by"] <|
      let_ "now" u8 (.use (.copy (.field (loc "r") "0"))) rest)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"atomics, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.AtomicLitmus
