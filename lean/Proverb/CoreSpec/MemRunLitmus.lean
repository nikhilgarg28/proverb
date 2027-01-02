import Proverb.CoreSpec.GenericRunLitmus

/-!
# Chapter 13 programs that run the machine's memory operations

RFC 0082 step 1b: programs whose `main` gets a block from the C allocator
(`aligned_alloc`, `free`: the environment, `env.birth`) and uses the memory
operations of `mach.model` on it at concrete and generic types. They are
written to `litmus-chapter13/` by `Export.lean`, so `cargo xtask diff-run
--core` runs each by the model of chapter 13, by the model of its erased IR
and on every backend.

The operations are bodyless functions marked with their `MemOp`; their
contracts belong to `foundation` and are not written here (the core checks
only their runtime shape), so these programs show what a run does, not
what a checked program may do.
-/
namespace Proverb.CoreSpec.Kernel.MemRunLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.GenericRunLitmus (T int call gpair gopt Sg)

def u32 : Ty := .int 32 false false
def u64 : Ty := .int 64 false false

def usize : Ty := .int 64 false true
def u8 : Ty := .int 8 false false
def unit : Ty := .tuple []

def un (n : Int) : Operand KTm KTy := .const (.int n 64 false true)

/-- What an offset or a borrow takes to show that it may use the memory:
nothing at run time. -/
def permission : Ty := .named "Permission" [] [] []

/-- A memory operation at `T`: the runtime shape `memOpOk` checks. -/
def memSig (op : MemOp) : Sg :=
  let ptr : Ty := .ptr T
  let one (params : List (String × Mode × Ty)) (ret : Result KTm KTy) : Sg :=
    { typeParams := [{ name := "T", maybeLinear := true }], params, ret, intrinsic := some (.mem op) }
  let tagged : Ty := .named "foundation::mem::Tagged" [T, .const (.param "M")] [] []
  let opt : Ty := .named "foundation::option::Option" [ptr] [] []
  let tag (src dst : Ty) : Sg :=
    { typeParams := [{ name := "T", maybeLinear := true }, { name := "M", const := true }]
      params := [("p", .val, src), ("n", .val, usize)], ret := .owned dst, intrinsic := some (.mem op) }
  match op with
  | .load | .take => one [("p", .val, ptr)] (.owned T)
  | .store => one [("p", .val, ptr), ("v", .val, T)] (.owned unit)
  | .copy | .move => one [("src", .val, ptr), ("dst", .val, ptr), ("n", .val, usize)] (.owned unit)
  | .writeBytes => one [("dst", .val, ptr), ("b", .val, u8), ("n", .val, usize)] (.owned unit)
  | .reserveSystem | .returnSystem | .enterInline | .leaveInline | .inlineBytes | .inlineBlock
  | .staticMark | .staticStorage | .staticUnmark
  | .freshEmpty => { params := [], ret := .owned unit, intrinsic := some (.mem op) }
  | .zeroed =>
    { typeParams := [{ name := "T" }], params := [], ret := .owned T, intrinsic := some (.mem op) }
  | .coerceRef | .coerceMut | .view | .viewMut =>
    { typeParams := [{ name := "T" }, { name := "U" }]
      params := [("x", if op == .view || op == .coerceRef then .shr else .mut, T)]
      ret := .places [(op == .viewMut || op == .coerceMut, .param "U")]
      intrinsic := some (.mem op) }
  | .grantsAligned =>
    { typeParams := [{ name := "T" }], erased := true, params := [("g", .shr, permission)]
      ret := .owned unit, intrinsic := some (.mem op) }
  | .recast =>
    { typeParams := [{ name := "T" }, { name := "U" }], erased := true
      params := [("g", .val, permission), ("rest", .val, permission)]
      ret := .owned (.tuple [permission, permission]), intrinsic := some (.mem op) }
  | .convert =>
    { typeParams := ["T", "U", "S", "K"].map fun x => { name := x }, erased := true
      params := [("h", .val, permission)], ret := .owned permission, intrinsic := some (.mem op) }
  | .common =>
    { typeParams := [{name := "T"}, {name := "U"}], params := [("x", .shr, T), ("o", .val, usize)]
      ret := .owned (.param "U"), intrinsic := some (.mem .common) }
  | .coerce | .transmute =>
    { typeParams := [{ name := "T" }, { name := "U" }]
      params := [("x", if op == .coerce then .val else .shr, T)], ret := .owned (.param "U")
      intrinsic := some (.mem op) }
  | .sameType =>
    { typeParams := [{name := "T"}, {name := "U"}], params := [], ret := .owned .bool
      intrinsic := some (.mem .sameType) }
  | .tagSet => tag opt tagged
  | .tagClear => tag tagged opt
  | .tagBits => tag tagged usize
  | .ptrAddress => one [("p", .val, ptr)] (.owned usize)
  | .ptrCast =>
    { typeParams := [{ name := "T" }, { name := "U" }]
      params := [("p", .val, ptr)], ret := .owned (.ptr (.param "U"))
      intrinsic := some (.mem .ptrCast) }
  | .offset => one [("p", .val, ptr), ("g", .shr, permission), ("i", .val, usize)] (.owned ptr)
  | .via =>
    { typeParams := [{ name := "T" }]
      params := [("p", .val, ptr), ("c", .shr, permission)], ret := .places [(false, T)]
      intrinsic := some (.mem .via) }
  | .viaMut =>
    { typeParams := [{ name := "T" }]
      params := [("p", .val, ptr), ("c", .mut, permission)], ret := .places [(true, T)]
      intrinsic := some (.mem .viaMut) }
  | .staticGet => { one [("h", .val, .static T)] (.places [(false, T)]) with typeParams := [{ name := "T" }] }
  | .sharedStatic _ | .cellNew | .cellInto | .cellAt | .cellGet | .cellGetMut => { params := [], ret := .owned unit, intrinsic := some (.mem op) }
  | .sliceBound => one [("s", .shr, .slice T)] (.owned unit)
  | .sizeOf | .alignOf | .viewStride => one [] (.owned usize)

example : memOpOk .common (memSig .common) (fun _ => false) = true := by decide
example : memOpOk .common (memSig .transmute) (fun _ => false) = false := by decide
example : memOpOk .tagSet (memSig .tagSet) (fun _ => false) = true := by decide
example : memOpOk .tagClear (memSig .tagClear) (fun _ => false) = true := by decide
example : memOpOk .tagBits (memSig .tagBits) (fun _ => false) = true := by decide
example : memOpOk .tagSet (memSig .tagClear) (fun _ => false) = false := by decide

example : memOpOk .grantsAligned (memSig .grantsAligned)
    (fun t => t matches .named "Permission" ..) = true := by decide
example : memOpOk .grantsAligned (memSig .grantsAligned) (fun _ => false) = false := by decide

-- The casts move only permissions. Neither an ordinary call nor a
-- recast without the carve has the signature of this operation.
example : memOpOk .convert (memSig .convert) (fun t => t matches .named "Permission" ..) = true := by decide
example : memOpOk .recast (memSig .recast) (fun t => t matches .named "Permission" ..) = true := by decide
example : memOpOk .recast (memSig .convert) (fun t => t matches .named "Permission" ..) = false := by decide
example : memOpOk .convert (memSig .recast) (fun t => t matches .named "Permission" ..) = false := by decide
example : memOpOk .convert (memSig .convert) (fun _ => false) = false := by decide
example : memOpOk .convert { memSig .convert with erased := false }
    (fun t => t matches .named "Permission" ..) = false := by decide

def memFns : List (String × Sg) :=
  [("load", memSig .load), ("take", memSig .take), ("store", memSig .store), ("copy", memSig .copy),
   ("move", memSig .move), ("write_bytes", memSig .writeBytes), ("via", memSig .via),
   ("via_mut", memSig .viaMut), ("size_of", memSig .sizeOf), ("align_of", memSig .alignOf)]

/-- `aligned_alloc(align: usize, size: usize) -> Ptr<E>` and
`free(p: Ptr<E>)` from the C library, at the element type `E` the program
uses. -/
def envFns (E : Ty) : List (String × Sg) :=
  [("aligned_alloc",
     { params := [("align", .val, usize), ("size", .val, usize)], ret := .owned (.ptr E), cAbi := true }),
   ("free", { params := [("p", .val, .ptr E)], ret := .owned unit, cAbi := true })]

/-- `fn swap_in<T>(p: Ptr<T>, v: T) -> T { let old = take(p); store(p, v); old }`:
memory operations at a type parameter. -/
def swapInSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("p", .val, .ptr T), ("v", .val, T)], ret := .owned T }
def swapInBody : S :=
  .var "old" T <| .assign (loc "old") (call "take" [T] [.val (.copy (loc "p"))]) <|
  .var "u" (.tuple []) <| .assign (loc "u") (call "store" [T] [.val (.copy (loc "p")), .val (.move (loc "v"))]) <|
  .ret (.move (loc "old")) []

/-- `fn dup<T>(p: Ptr<T>, q: Ptr<T>) { copy(p, q, 1); write_bytes(p, 0, 1) }` -/
def dupSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("p", .val, .ptr T), ("q", .val, .ptr T)], ret := .owned (.tuple []) }
def dupBody : S :=
  .var "u" (.tuple []) <| .assign (loc "u")
    (call "copy" [T] [.val (.copy (loc "p")), .val (.copy (loc "q")), .val (.const (.int 1 64 false true))]) <|
  .var "w" (.tuple []) <| .assign (loc "w")
    (call "write_bytes" [T] [.val (.copy (loc "p")), .val (.const (.int 0 8 false false)), .val (.const (.int 1 64 false true))]) <|
  .ret (.const .unit) []

/-- Drops the permission `c` a borrow was given. -/
def endPermission (rest : S) : S :=
  .var "dropped" unit <| .assign (loc "dropped") (call "drop" [permission] [.val (.move (loc "c"))]) rest

/-- `fn peek<T: Copy>(p: Ptr<T>) -> T { let c = Permission {}; let h = via(p, &c); *h }` -/
def peekSig : Sg :=
  { typeParams := [{ name := "T", copy := true }], params := [("p", .val, .ptr T)], ret := .owned T }
def peekBody : S :=
  .var "c" permission <| .assign (loc "c") (.struct permission [] []) <|
  .holdCall "h" { callee := .fn "via", types := [T] } [.val (.copy (loc "p")), .shr (loc "c")] [] [] [] <|
  .var "r" T <| .assign (loc "r") (.use (.copy (loc "h"))) <|
  .release "h" [] <| endPermission <| .ret (.copy (loc "r")) []

/-- `fn layout<T>() -> usize { size_of::<T>() + 100 * align_of::<T>() }`:
the layout queries at a type parameter. -/
def layoutSig : Sg :=
  { typeParams := [{ name := "T", maybeLinear := true }], params := [], ret := .owned usize }
def layoutBody : S :=
  .var "s" usize <| .assign (loc "s") (call "size_of" [T] []) <|
  .var "a" usize <| .assign (loc "a") (call "align_of" [T] []) <|
  .var "h" usize <| .assign (loc "h") (call "mulSize" [] [.val (.copy (loc "a")), .val (un 100)]) <|
  .var "r" usize <| .assign (loc "r") (call "addSize" [] [.val (.copy (loc "s")), .val (.copy (loc "h"))]) <|
  .ret (.copy (loc "r")) []

def sizeOp (op : ArithOp) : Sg :=
  { params := [("a0", .val, usize), ("a1", .val, usize)], ret := .owned usize, intrinsic := some (.arith op .wrapping) }

def add64Sig : Sg :=
  { params := [("a0", .val, .int 64 false false), ("a1", .val, .int 64 false false)]
    ret := .owned (.int 64 false false), intrinsic := some (.arith .add .wrapping) }

def genericFns : List (String × Sg × S) :=
  [("swap_in", swapInSig, swapInBody), ("dup", dupSig, dupBody), ("peek", peekSig, peekBody),
   ("layout", layoutSig, layoutBody)]

/-- A program over blocks of `E` whose `main` returns `R` and runs `body`. -/
def program (P : Program) (E R : Ty) (body : S) : Program :=
  let P := GenericRunLitmus.withGenerics P
  { P with
    structs := { name := "Permission", fields := [], phantom := true } :: P.structs
    fns := P.fns.filter (fun (n, _) => !(memFns.any (·.1 == n)) && n != "aligned_alloc" && n != "free")
      ++ memFns ++ envFns E ++ [("add64", add64Sig), ("addSize", sizeOp .add), ("mulSize", sizeOp .mul)] ++ genericFns.map (fun (n, g, _) => (n, g))
      ++ [("main", { params := [], ret := .owned R })]
    bodies := P.bodies ++ genericFns.map (fun (n, _, b) => (n, b)) ++ [("main", body)] }

/-- `let x = f(args); rest` for a value of type `t`. -/
def let_ (x : String) (t : Ty) (v : RVal KTm KTy) (rest : S) : S :=
  .var x t (.assign (loc x) v rest)

/-- `let p = aligned_alloc(al, size); rest` -/
def alloc (p : String) (E : Ty) (al size : Int) (rest : S) : S :=
  let_ p (.ptr E) (call "aligned_alloc" [] [.val (un al), .val (un size)]) rest

/-- A call of a memory operation at `E` whose result is `()`. -/
def op (u : String) (f : String) (E : Ty) (args : List (Arg KTm KTy)) (rest : S) : S :=
  let_ u unit (call f [E] args) rest

def freeP (p : String) (rest : S) : S :=
  let_ s!"freed_{p}" unit (call "free" [] [.val (.copy (loc p))]) rest

def p_ (x : String) : Arg KTm KTy := .val (.copy (loc x))

/-- `struct GPair<u64>` holds two `u64`s: 16 bytes, aligned to 8. -/
def pairU64 : Ty := gpair u64

/-- `size_of::<t>() + 100 * align_of::<t>()` for each of `ts`, at the
concrete type (`concrete`) or through the generic `layout`, summed with
weights `1, 1000, 1000000, ...` so each type's part reads apart. -/
def layouts (concrete : Bool) (ts : List Ty) : S :=
  let one (i : Nat) (t : Ty) (rest : S) : S :=
    let x := s!"l{i}"
    if concrete then
      .var s!"s{i}" usize <| .assign (loc s!"s{i}") (call "size_of" [t] []) <|
      .var s!"a{i}" usize <| .assign (loc s!"a{i}") (call "align_of" [t] []) <|
      .var s!"h{i}" usize <| .assign (loc s!"h{i}") (call "mulSize" [] [.val (.copy (loc s!"a{i}")), .val (un 100)]) <|
      .var x usize <| .assign (loc x) (call "addSize" [] [.val (.copy (loc s!"s{i}")), .val (.copy (loc s!"h{i}"))]) rest
    else
      .var x usize <| .assign (loc x) (call "layout" [t] []) rest
  let rec go (i : Nat) : List Ty → S
    | [] =>
      let sum := (List.range ts.length).foldr (fun j (acc : S → S) => fun k =>
        .var s!"w{j}" usize <| .assign (loc s!"w{j}") (call "mulSize" [] [.val (.copy (loc s!"l{j}")), .val (un (1000 ^ j))]) <|
        .var s!"t{j}" usize <| .assign (loc s!"t{j}")
          (call "addSize" [] [.val (.copy (loc s!"w{j}")), .val (if j == 0 then un 0 else .copy (loc s!"t{j-1}"))]) <|
        acc k) id
      sum (.ret (.copy (loc s!"t{ts.length - 1}")) [])
    | t :: rest => one i t (go (i + 1) rest)
  go 0 ts

def scalars : List Ty := [u8, u64, .bool]
def composites : List Ty := [unit, pairU64, gopt u32]

def cases : List (String × Ty × Ty × S) := [
  ("the layouts of scalars", u32, usize, layouts true scalars),
  ("the layouts of composite types", u32, usize, layouts true composites),
  ("the layouts of scalars at a type parameter", u32, usize, layouts false scalars),
  ("the layouts of composite types at a type parameter", u32, usize, layouts false composites),
  ("a value stored and loaded back", u32, u32,
    alloc "p" u32 4 4 <|
    op "s" "store" u32 [p_ "p", .val (int 7 32 false)] <|
    let_ "x" u32 (call "load" [u32] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("a value stored and taken out", u64, u64,
    alloc "p" u64 8 8 <|
    op "s" "store" u64 [p_ "p", .val (int 41 64 false)] <|
    let_ "x" u64 (call "take" [u64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("a struct stored, read through via and taken out", pairU64, u64,
    alloc "p" pairU64 8 16 <|
    let_ "v" pairU64 (call "mk" [u64] [.val (int 3 64 false), .val (int 4 64 false)]) <|
    op "s" "store" pairU64 [p_ "p", .val (.move (loc "v"))] <|
    let_ "c" permission (.struct permission [] []) <|
    .holdCall "h" { callee := .fn "via", types := [pairU64] } [p_ "p", .shr (loc "c")] [] [] [] <|
    let_ "b" u64 (.use (.copy (.field (loc "h") "b"))) <|
    .release "h" [] <|
    endPermission <|
    let_ "q" pairU64 (call "take" [pairU64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "b")) []),
  ("a value written through via_mut", pairU64, u64,
    alloc "p" pairU64 8 16 <|
    let_ "v" pairU64 (call "mk" [u64] [.val (int 3 64 false), .val (int 4 64 false)]) <|
    op "s" "store" pairU64 [p_ "p", .val (.move (loc "v"))] <|
    let_ "c" permission (.struct permission [] []) <|
    .holdCall "h" { callee := .fn "via_mut", types := [pairU64] } [p_ "p", .mut (loc "c")] [] [] [] <|
    .clear (loc "h") <|
    .assign (loc "h") (call "mk" [u64] [.val (int 9 64 false), .val (int 4 64 false)]) <|
    .release "h" [] <|
    endPermission <|
    let_ "q" pairU64 (call "take" [pairU64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (.field (loc "q") "a")) []),
  ("two values copied to another block", u32, u32,
    alloc "p" u32 4 8 <| alloc "q" u32 4 8 <|
    op "s0" "store" u32 [p_ "p", .val (int 5 32 false)] <|
    op "c" "copy" u32 [p_ "p", p_ "q", .val (un 1)] <|
    let_ "x" u32 (call "load" [u32] [p_ "q"]) <|
    freeP "p" <| freeP "q" <| .ret (.copy (loc "x")) []),
  ("a value moved within its block", u32, u32,
    alloc "p" u32 4 4 <|
    op "s" "store" u32 [p_ "p", .val (int 6 32 false)] <|
    op "m" "move" u32 [p_ "p", p_ "p", .val (un 1)] <|
    let_ "x" u32 (call "load" [u32] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("bytes written and loaded as an integer", u32, u32,
    alloc "p" u32 4 4 <|
    op "w" "write_bytes" u32 [p_ "p", .val (int 1 8 false), .val (un 1)] <|
    let_ "x" u32 (call "load" [u32] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("an enum written as zero bytes is its first variant", gopt u64, u32,
    alloc "p" (gopt u64) 8 16 <|
    op "w" "write_bytes" (gopt u64) [p_ "p", .val (int 0 8 false), .val (un 1)] <|
    let_ "o" (gopt u64) (call "take" [gopt u64] [p_ "p"]) <|
    freeP "p" <|
    .case (.move (loc "o")) "h"
      [("None", some [], .ret (int 1 32 false) []),
       ("Some", some ["x"], .ret (int 2 32 false) [])]),
  ("a value swapped in by a generic function", u64, u64,
    alloc "p" u64 8 8 <|
    op "s" "store" u64 [p_ "p", .val (int 1 64 false)] <|
    let_ "old" u64 (call "swap_in" [u64] [p_ "p", .val (int 2 64 false)]) <|
    let_ "new" u64 (call "take" [u64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "new")) []),
  ("a struct swapped in by a generic function", pairU64, u64,
    alloc "p" pairU64 8 16 <|
    let_ "v" pairU64 (call "mk" [u64] [.val (int 3 64 false), .val (int 4 64 false)]) <|
    op "s" "store" pairU64 [p_ "p", .val (.move (loc "v"))] <|
    let_ "w" pairU64 (call "mk" [u64] [.val (int 5 64 false), .val (int 6 64 false)]) <|
    let_ "old" pairU64 (call "swap_in" [pairU64] [p_ "p", .val (.move (loc "w"))]) <|
    let_ "new" pairU64 (call "take" [pairU64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (.field (loc "new") "b")) []),
  ("a generic copy and zeroing", pairU64, u64,
    alloc "p" pairU64 8 16 <| alloc "q" pairU64 8 16 <|
    let_ "v" pairU64 (call "mk" [u64] [.val (int 3 64 false), .val (int 4 64 false)]) <|
    op "s" "store" pairU64 [p_ "p", .val (.move (loc "v"))] <|
    op "d" "dup" pairU64 [p_ "p", p_ "q"] <|
    let_ "x" pairU64 (call "take" [pairU64] [p_ "q"]) <|
    let_ "z" pairU64 (call "take" [pairU64] [p_ "p"]) <|
    freeP "p" <| freeP "q" <|
    let_ "r" u64 (call "add64" [] [.val (.copy (.field (loc "x") "b")), .val (.copy (.field (loc "z") "a"))]) <|
    .ret (.copy (loc "r")) []),
  ("a value read by a generic via", u64, u64,
    alloc "p" u64 8 8 <|
    op "s" "store" u64 [p_ "p", .val (int 12 64 false)] <|
    let_ "x" u64 (call "peek" [u64] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("an empty block allocated and freed", u32, u32,
    alloc "p" u32 4 0 <| freeP "p" <| .ret (int 0 32 false) []),
  -- Faults (`mach.model`): what a contract rules out, run anyway.
  ("a load of memory never stored is stuck", u32, u32,
    alloc "p" u32 4 4 <|
    let_ "x" u32 (call "load" [u32] [p_ "p"]) <|
    freeP "p" <| .ret (.copy (loc "x")) []),
  ("a store past the end of its block is stuck", u64, u32,
    alloc "p" u64 8 4 <|
    op "s" "store" u64 [p_ "p", .val (int 1 64 false)] <|
    freeP "p" <| .ret (int 0 32 false) []),
  ("a store into a block aligned for less is stuck", u64, u32,
    alloc "p" u64 4 8 <|
    op "s" "store" u64 [p_ "p", .val (int 1 64 false)] <|
    freeP "p" <| .ret (int 0 32 false) []),
  ("a load after the block is freed is stuck", u32, u32,
    alloc "p" u32 4 4 <|
    op "s" "store" u32 [p_ "p", .val (int 7 32 false)] <|
    freeP "p" <|
    let_ "x" u32 (call "load" [u32] [p_ "p"]) <| .ret (.copy (loc "x")) []),
  ("a copy between overlapping ranges is stuck", u32, u32,
    alloc "p" u32 4 4 <|
    op "s" "store" u32 [p_ "p", .val (int 6 32 false)] <|
    op "c" "copy" u32 [p_ "p", p_ "p", .val (un 1)] <|
    freeP "p" <| .ret (int 0 32 false) [])]

/-- The second field starts at 1 for a byte and 8 for a word.
The same operand travels through specialization and a shared body. -/
def offsets (base : Program) : Program :=
  let row : StructDecl :=
    { name := "Row", typeParams := [{ name := "T" }],
      fields := [("first", u8), ("second", T)], plain := true }
  let sig : Sg := { typeParams := [{ name := "T" }], params := [], ret := .owned usize }
  let body : S := .ret (.offsetOf (.named "Row" [T] [] []) "second") []
  let main := let_ "b" usize (call "second" [u8] []) <|
    let_ "w" usize (call "second" [u64] []) <|
    let_ "r" usize (call "addSize" [] [.val (.copy (loc "b")), .val (.copy (loc "w"))]) <|
    .ret (.copy (loc "r")) []
  { base with
    structs := row :: base.structs
    fns := base.fns ++ [("addSize", sizeOp .add), ("second", sig), ("main", { params := [], ret := .owned usize })]
    bodies := base.bodies ++ [("second", body), ("main", main)] }

/-- The first copy is unaligned for the result, the second goes
through a shared function. Both preserve the float payload. -/
def bits (base : Program) : Program :=
  let bytes : Ty := .array u8 (.lit 4)
  let f : Ty := .float 32
  let sig : Sg :=
    { typeParams := [{ name := "T" }, { name := "U" }],
      params := [("x", .val, T)], ret := .owned (.param "U") }
  let read (x : String) (a b : Ty) := call "read" [a, b] [.shr (loc x)]
  let body := let_ "y" (.param "U") (call "take" [T, .param "U"] [.val (.move (loc "x"))]) <| .ret (.move (loc "y")) []
  let main := let_ "b" bytes (.array u8 ([52, 18, 192, 127].map fun v => int v 8 false)) <|
    let_ "f" f (read "b" bytes f) <|
    let_ "n" u32 (call "convert" [f, u32] [.val (.copy (loc "f"))]) <|
    .ret (.copy (loc "n")) []
  { base with
    fns := base.fns ++ [("read", memSig .transmute), ("take", {sig with intrinsic := some (.mem .transmute)}),
      ("convert", sig), ("main", { params := [], ret := .owned u32 })]
    bodies := base.bodies ++ [("convert", body), ("main", main)] }

/-- A loan of a loan still points to the original bytes. Check both
directions, including an individual byte of a slice. -/
def views (base : Program) : Program :=
  let f : Ty := .float 32
  let bytes : Ty := .slice u8
  let four : Ty := .named "Octets" [] [] []
  let octets : StructDecl := {
    name := "Octets", plain := true, copy := true,
    fields := [("a", u8), ("b", u8), ("c", u8), ("d", u8)]}
  let loan (x y : String) (a b : Ty) (s : S) :=
    Stmt.holdCall x { callee := .fn "view_mut", types := [a, b] } [.mut (loc y)] [] [] [] s
  let main := let_ "word" u32 (call "zeroed" [u32] []) <|
    loan "float" "word" u32 f <|
    loan "octets" "float" f four <|
    let_ "old" u8 (.replace (.field (loc "octets") "b") (int 42 8 false)) <|
    .release "octets" [] <|
    .release "float" [] <|
    .holdCall "b" { callee := .fn "view", types := [u32, bytes] } [.shr (loc "word")] [] [] [] <|
    .holdCall "c" { callee := .fn "view", types := [bytes, four] } [.shr (loc "b")] [] [] [] <|
    let_ "out" u8 (.use (.copy (.field (loc "c") "b"))) <|
    .release "c" [] <|
    .release "b" [] <|
    .ret (.copy (loc "out")) []
  { base with
    structs := octets :: base.structs
    fns := base.fns ++ [("zeroed", memSig .zeroed), ("view", memSig .view), ("view_mut", memSig .viewMut),
      ("main", { params := [], ret := .owned u8 })]
    bodies := base.bodies ++ [("main", main)] }

/-- Replace a whole array obtained from a proper subrange, then borrow
an empty trailing range. The return must read the replacement in the
original storage. Neither projection allocates a new array. -/
def arrayLoans (base : Program) : Program :=
  let four : Ty := .array u32 (.lit 4)
  let two : Ty := .array u32 (.lit 2)
  let part (lo hi : Nat) : Place KTm KTy :=
    let inside := apps (c "And.intro") [natLe (.nat lo) (.nat hi), natLe (.nat hi) (.nat 4),
      embed (numeralLe lo hi), embed (numeralLe hi 4)]
    .fixed (.range (loc "xs") (ixc lo) (ixc hi) inside) (.lit (hi - lo))
      (refl (c "Nat") (.nat (hi - lo)))
  let main : S := let_ "xs" four (.array u32 [u32c 7, u32c 8, u32c 9, u32c 10]) <|
    .hold "a" true (part 1 3) [] <|
    let_ "new" two (.array u32 [u32c 41, u32c 42]) <|
    let_ "old" two (.replace (loc "a") (.copy (loc "new"))) <|
    .release "a" [] <|
    .hold "empty" false (part 4 4) [] <|
    .release "empty" [] <|
    let_ "out" u32 (.use (.copy (.elem (loc "xs") (ixc 2) (embed (numeralLe 3 4))))) <|
    .ret (.copy (loc "out")) []
  { base with
    fns := base.fns ++ [("main", { params := [], ret := .owned u32 })]
    bodies := base.bodies ++ [("main", main)] }

/-- The observable difference between pointers is in bytes. Allocation
addresses themselves need not agree between runs. -/
def addresses (base : Program) : Program :=
  let body := alloc "p" u32 16 64 <|
    let_ "c" permission (.struct permission [] []) <|
    let_ "q" (.ptr u32) (call "advance" [u32] [p_ "p", .shr (loc "c"), .val (un 3)]) <|
    endPermission <|
    let_ "a" usize (call "address" [u32] [p_ "p"]) <|
    let_ "b" usize (call "address" [u32] [p_ "q"]) <|
    let_ "delta" usize (call "subSize" [] [p_ "b", p_ "a"]) <|
    freeP "p" <| .ret (.copy (loc "delta")) []
  let P := program base u32 usize body
  { P with fns := P.fns ++ [("advance", memSig .offset), ("address", memSig .ptrAddress),
                            ("subSize", sizeOp .sub)] }

/-- Compare through a generic caller. Neither size nor alignment
distinguishes a signed from an unsigned word. -/
def sameTypes (base : Program) : Program :=
  let isWord : Sg := { typeParams := [{name := "T"}], params := [], ret := .owned .bool }
  let test := let_ "b" .bool (call "same" [T, u32] []) <| .ret (.copy (loc "b")) []
  let no : S := .ret (int 1 32 false) []
  let yes : S := .ret (int 42 32 false) []
  let body := let_ "x" .bool (call "isWord" [u32] []) <|
    let_ "y" .bool (call "isWord" [.int 32 true false] []) <|
    .case (.copy (loc "x")) "hx" [("true", none,
      .case (.copy (loc "y")) "hy" [("true", none, no), ("false", none, yes)]), ("false", none, no)]
  { base with
    fns := base.fns ++ [("same", memSig .sameType), ("isWord", isWord),
                        ("main", { params := [], ret := .owned u32 })]
    bodies := base.bodies ++ [("isWord", test), ("main", body)] }

/-- A loan of two triples of units becomes six units and then three
pairs. Byte counts cannot distinguish the three slice lengths. -/
def groups (base : Program) : Program :=
  let triple : Ty := .array unit (.lit 3)
  let pair : Ty := .array unit (.lit 2)
  let grid : Ty := .array triple (.lit 2)
  let inside := apps (c "And.intro") [natLe (.nat 0) (.nat 2), natLe (.nat 2) (.nat 2),
    embed (numeralLe 0 2), embed (numeralLe 2 2)]
  let range : Place KTm KTy := .range (loc "xs") (ixc 0) (ixc 2) inside
  let main := let_ "u" unit (.tuple []) <|
    let_ "t" triple (.repeated (.copy (loc "u")) (.lit 3)) <|
    let_ "xs" grid (.repeated (.copy (loc "t")) (.lit 2)) <|
    .holdCall "a" { callee := .fn "join", types := [.slice triple, .slice unit] }
      [.mut range] [] [] [] <|
    .holdCall "b" { callee := .fn "cut", types := [.slice unit, .slice pair] }
      [.shr (loc "a")] [] [] [] <|
    let_ "n" usize (.len (loc "b")) <|
    .release "b" [] <|
    .release "a" [] <| .ret (.copy (loc "n")) []
  { base with
    fns := base.fns ++ [("join", memSig .coerceMut), ("cut", memSig .coerceRef),
                        ("main", { params := [], ret := .owned usize })]
    bodies := base.bodies ++ [("main", main)] }

def programs (base : Program) : List (String × Program) :=
  ("memory runs, zero-sized slice groups", groups base) ::
  ("memory runs, type keys distinguish signed words", sameTypes base) ::
  ("memory runs, addresses count bytes", addresses base) ::
  ("memory runs, array loan in a subrange", arrayLoans base) ::
  ("memory runs, nested views of a zero value", views base) ::
  ("memory runs, transmute through a float", bits base) ::
  ("memory runs, field offset at two layouts", offsets base) ::
  cases.map fun (name, E, R, body) => (s!"memory runs, {name}", program base E R body)

end Proverb.CoreSpec.Kernel.MemRunLitmus
