import Proverb.CoreSpec.MemBlockLitmus

/-!
# The content of a cell (`cell.primitive`)

```
struct Content<T: ?Discard>;               // a cell's content: the bytes of a `T`, and no field
struct Held<k: Nat> {}                     // linear, no run-time part
```

What a type's fields decide, such as whether a value may be dropped, the
hidden `T` decides here. What needs a field is refused.
-/
namespace Proverb.CoreSpec.Kernel.CellLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (unit let_)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int T)
open Proverb.CoreSpec.Kernel.ConstParamLitmus (held)

def content (t : Ty) : Ty := .named "Content" [t] [] []
def contentDecl : StructDecl :=
  { name := "Content", typeParams := [{ name := "T", maybeLinear := true }], fields := [], plain := true, sealed := some "cell", cell := some T }

/-- `fn main(c: mode Content<t>) -> r { body }`, in the module of `Content`. -/
def case_ (name : String) (t : Ty) (r : Ty) (body : S) (expect : String := "ok") (mode : Mode := .val)
    (decl := contentDecl) (more : List StructDecl := []) : TraitCase :=
  { name, body, expect, structs := [decl, ConstParamLitmus.heldDecl] ++ more
    sig := { params := [("c", mode, content t)], ret := .owned r } }

def ret : S := .ret (int 0 8 false) []

def cases : List TraitCase := [
  case_ "a content that may be dropped is dropped" u8 u8 ret,
  case_ "a content is given back whole" (held (.nat 1)) (content (held (.nat 1))) (.ret (.move (loc "c")) []),
  case_ "a linear content is dropped" (held (.nat 1)) u8 ret "core.check.return",
  case_ "a content is copied" u8 (.tuple [content u8, content u8])
    (let_ "d" (content u8) (.use (.copy (loc "c"))) <|
      .ret (.move (loc "d")) []) "core.check.copy",
  case_ "a content is built" u8 (content u8) (let_ "d" (content u8) (.struct (content u8) [] []) <| .ret (.move (loc "d")) []) "core.syntax.statements",
  case_ "a content is taken apart" u8 u8 (.destruct (loc "c") ret) "core.check.destruct",
  case_ "a cell's content with a field" u8 u8 ret "cell.primitive"
    (decl := { contentDecl with fields := [("v", T)] }),
  case_ "a cell's content declared Copy" u8 u8 ret "cell.primitive" (decl := { contentDecl with copy := true }),
  case_ "a cell's content that is another type" u8 u8 ret "cell.primitive" (decl := { contentDecl with cell := some u8 }),
  case_ "a cell's content that is not sealed" u8 u8 ret "cell.primitive" (decl := { contentDecl with sealed := none }),
  -- a type that holds itself has no size, also through a cell
  case_ "a struct inside its own cell" u8 u8 ret "types.decl.finite"
    (more := [{ name := "Loop", fields := [("c", content (.named "Loop" [] [] []))] }])]

/-! ## Runs

`fn cell_new<T>(v: T) -> Content<T>`, `fn cell_into<T>(c: Content<T>) -> T` and
`fn cell_at<T>(c: &Content<T>) -> Ptr<T>`, the operations on a content. As in
`MemRunLitmus`, the contracts belong to `foundation`. -/

section
open Proverb.CoreSpec.Kernel.MemRunLitmus (u64 usize p_ op pairU64 permission endPermission)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (gopt)

abbrev Sg := GenericRunLitmus.Sg

def call := GenericRunLitmus.call

def cellSig (op : MemOp) : Sg :=
  let one (m : Mode) (p r : Ty) : Sg :=
    { typeParams := [{ name := "T", maybeLinear := true }], params := [("c", m, p)], ret := .owned r, intrinsic := some (.mem op) }
  match op with
  | .cellNew => one .val T (content T)
  | .cellInto => one .val (content T) T
  | .cellGet | .cellGetMut =>
    let right : Mode := if op == .cellGet then .shr else .mut
    { one .shr (content T) T with
      params := [("c", .shr, content T), ("r", right, permission)], ret := .places [(op == .cellGetMut, T)] }
  | _ => one .shr (content T) (.ptr T)

def opFns : List (String × Sg) :=
  [("cell_new", cellSig .cellNew), ("cell_into", cellSig .cellInto), ("cell_at", cellSig .cellAt),
   ("get", cellSig .cellGet), ("get_mut", cellSig .cellGetMut)]

/-- `struct Held { tag: u32, c: Content<u32> }`: a cell beside a plain field. -/
def beside : Ty := .named "Beside" [] [] []
def besideDecl : StructDecl := { name := "Beside", fields := [("tag", u32), ("c", content u32)], plain := true }

/-- `fn put<T>(c: &Content<T>, v: T) { store(cell_at(c), v) }` -/
def putSig (t : Ty) (ps : List (CoreSpec.TyParam KTm KTy) := []) : Sg :=
  { typeParams := ps, params := [("c", .shr, content t), ("v", .val, t)], ret := .owned unit }
def putBody (t : Ty) (v : Operand KTm KTy) : S :=
  let_ "p" (.ptr t) (call "cell_at" [t] [.shr (loc "c")]) <|
  op "s" "store" t [p_ "p", .val v] <| .ret (.const .unit) []

/-- `fn put_in(b: &Beside, v: u32) { store(cell_at(&b.c), v) }` -/
def putInSig : Sg := { params := [("b", .shr, beside), ("v", .val, u32)], ret := .owned unit }
def putInBody : S :=
  let_ "p" (.ptr u32) (call "cell_at" [u32] [.shr (.field (loc "b") "c")]) <|
  op "s" "store" u32 [p_ "p", p_ "v"] <| .ret (.const .unit) []

/-- `fn optional<T>() -> usize { size_of::<GOpt<Content<T>>>() }` -/
def optionalSig : Sg := { typeParams := [{ name := "T" }], params := [], ret := .owned usize }
def optionalBody : S :=
  let_ "n" usize (call "size_of" [gopt (content T)] []) <| .ret (.copy (loc "n")) []

/-- `fn rewrap<T>(c: Content<T>) -> Content<T> { cell_new(cell_into(c)) }` -/
def rewrapSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("c", .val, content T)], ret := .owned (content T) }
def rewrapBody : S :=
  let_ "v" T (call "cell_into" [T] [.val (.move (loc "c"))]) <|
  let_ "d" (content T) (call "cell_new" [T] [.val (.move (loc "v"))]) <| .ret (.move (loc "d")) []

/-- `fn exchange<T>(c: &Content<T>, r: &mut Permission, v: T) -> T { replace(get_mut(c, r), v) }` -/
def exchangeSig (t : Ty) (ps : List (CoreSpec.TyParam KTm KTy) := []) : Sg :=
  { typeParams := ps, params := [("c", .shr, content t), ("r", .mut, permission), ("v", .val, t)], ret := .owned t }
def exchangeBody (t : Ty) (v : Operand KTm KTy) : S :=
  .holdCall "h" { callee := .fn "get_mut", types := [t] } [.shr (loc "c"), .mut (loc "r")] [] [] [] <|
  let_ "old" t (.use (match v with | .copy _ => .copy (loc "h") | _ => .move (loc "h"))) <|
  (match v with | .copy _ => fun s => .clear (loc "h") s | _ => id : S → S) <| .assign (loc "h") (.use v) <| .release "h" [] <| .ret (match v with | .copy _ => .copy (loc "old") | _ => .move (loc "old")) []

/-- `trait Put { fn put_both(t: &Self); }`, implemented for a tuple of two
cells, whose first gets 9, and `trait Visit { fn go<U: Put>(t: &U); }`,
implemented for `u8` by `fn visit<U: Put>(t: &U) { U::put_both(t) }`. -/
def both : Ty := .tuple [content u32, content u32]
def putTrait : TraitDecl :=
  { name := "Put", interface := .lam (.sort 1) boolTy
    members := [("put_both", { params := [("t", .shr, .param "Self")], ret := .owned unit })] }
def putImpl : Impl :=
  { name := "put_two", ty := both, trait := "Put", witness := star, members := [("put_both", "put_first")] }
def putFirstBody : S :=
  let_ "s" unit (call "put_u32" [] [.shr (.field (loc "t") "0"), .val (GenericRunLitmus.int 9 32 false)]) <|
  .ret (.const .unit) []
def visitSig : Sg :=
  { typeParams := [{ name := "U", bounds := ["Put"] }], params := [("t", .shr, .param "U")], ret := .owned unit }
def visitBody : S :=
  let_ "s" unit (.call { callee := .member "Put" [.param "U"] "put_both", evidence := [.bound (.param "U") 0 []] }
    [.shr (loc "t")] [] [] []) <|
  .ret (.const .unit) []
def visitTrait : TraitDecl :=
  { name := "Visit", interface := .lam (.sort 1) boolTy, members := [("go", visitSig)] }
def visitImpl : Impl :=
  { name := "visit_u8", ty := u8, trait := "Visit", witness := star, members := [("go", "visit")] }
/-- `fn through<X: Visit>(a: &Content<u32>, b: &Content<u32>) { X::go((a, b)) }`:
the member takes the address of one tuple, and the two cells are at two
places, so the call isn't made through the table. -/
def throughSig : Sg :=
  { typeParams := [{ name := "X", bounds := ["Visit"] }]
    params := [("a", .shr, content u32), ("b", .shr, content u32)], ret := .owned unit }
def throughBody : S :=
  let_ "s" unit (.call { callee := .member "Visit" [.param "X"] "go", types := [both]
                         evidence := [.bound (.param "X") 0 [], .impl "put_two" [] [] []] }
    [.shrs [loc "a", loc "b"]] [] [] []) <|
  .ret (.const .unit) []

def helpers : List (String × Sg × S) :=
  [("put_first", { params := [("t", .shr, both)], ret := .owned unit }, putFirstBody),
   ("visit", visitSig, visitBody), ("through", throughSig, throughBody),
   ("put", putSig T [{ name := "T" }], putBody T (.move (loc "v"))), ("put_u32", putSig u32, putBody u32 (.copy (loc "v"))),
   ("put_in", putInSig, putInBody), ("rewrap", rewrapSig, rewrapBody), ("optional", optionalSig, optionalBody),
   ("exchange", exchangeSig T [{ name := "T" }], exchangeBody T (.move (loc "v"))),
   ("exchange_u32", exchangeSig u32, exchangeBody u32 (.copy (loc "v")))]

def newU32 (c : String) (n : Int) (rest : S) : S :=
  let_ c (content u32) (call "cell_new" [u32] [.val (GenericRunLitmus.int n 32 false)]) rest

def u32c (n : Int) : Arg KTm KTy := .val (GenericRunLitmus.int n 32 false)

/-- What is in the cell `c`, taken out. -/
def takeOut (t : Ty) (rest : S) : S := let_ "x" t (call "cell_into" [t] [.val (.move (loc "c"))]) rest

/-- 7 goes out and 9 goes in, and the sum of both is read. -/
def lent (f : String) (ts : List Ty) : S :=
  newU32 "c" 7 <|
  let_ "r" permission (.struct permission [] []) <|
  let_ "old" u32 (call f ts [.shr (loc "c"), .mut (loc "r"), u32c 9]) <|
  .holdCall "h" { callee := .fn "get", types := [u32] } [.shr (loc "c"), .shr (loc "r")] [] [] [] <|
  let_ "now" u32 (.use (.copy (loc "h"))) <| .release "h" [] <|
  let_ "d" unit (call "drop" [permission] [.val (.move (loc "r"))]) <|
  let_ "sum" u32 (call "add32" [] [p_ "old", p_ "now"]) <|
  .ret (.copy (loc "sum")) []

/-- Name, result type, body, and the number it gives. -/
def runs : List (String × Ty × S × Int) := [
  ("a value put in and taken out", u32,
    newU32 "c" 7 <| takeOut u32 <| .ret (.copy (loc "x")) [], 7),
  ("a cell written behind a shared borrow", u32,
    newU32 "c" 7 <| let_ "u" unit (call "put_u32" [] [.shr (loc "c"), u32c 9]) <|
    takeOut u32 <| .ret (.copy (loc "x")) [], 9),
  ("a cell written behind a shared borrow by generic code", u32,
    newU32 "c" 7 <| let_ "u" unit (call "put" [u32] [.shr (loc "c"), u32c 9]) <|
    takeOut u32 <| .ret (.copy (loc "x")) [], 9),
  ("two cells lent in a tuple to a member called through a bound", u32,
    newU32 "c" 7 <| newU32 "d" 8 <|
    let_ "u" unit (.call { callee := .fn "through", types := [u8], evidence := [.impl "visit_u8" [] [] []] }
      [.shr (loc "c"), .shr (loc "d")] [] [] []) <|
    takeOut u32 <| .ret (.copy (loc "x")) [], 9),
  ("a cell in a struct written behind a shared borrow", u32,
    newU32 "c" 7 <|
    let_ "b" beside (.struct beside [("tag", GenericRunLitmus.int 1 32 false), ("c", .move (loc "c"))] []) <|
    let_ "u" unit (call "put_in" [] [.shr (loc "b"), u32c 9]) <|
    .destruct (loc "b") <|
    let_ "x" u32 (call "cell_into" [u32] [.val (.move (.field (loc "b") "c"))]) <|
    .ret (.copy (loc "x")) [], 9),
  ("a struct in a cell taken out by generic code", u64,
    let_ "v" pairU64 (call "mk" [u64] [.val (GenericRunLitmus.int 3 64 false), .val (GenericRunLitmus.int 4 64 false)]) <|
    let_ "d" (content pairU64) (call "cell_new" [pairU64] [.val (.move (loc "v"))]) <|
    let_ "c" (content pairU64) (call "rewrap" [pairU64] [.val (.move (loc "d"))]) <|
    takeOut pairU64 <| .ret (.copy (.field (loc "x") "b")) [], 4),
  ("a cell without bytes", u32,
    let_ "c" (content unit) (call "cell_new" [unit] [.val (.const .unit)]) <|
    takeOut unit <| .ret (GenericRunLitmus.int 5 32 false) [], 5),
  ("a cell's content lent and changed", u32, lent "exchange_u32" [], 16),
  ("a cell's content lent and changed by generic code", u32, lent "exchange" [u32], 16),
  -- a pointer in a cell gives no spare value: the tag has a word of its own
  ("the size of an optional cell with a pointer", usize,
    let_ "n" usize (call "size_of" [gopt (content (.ptr u32))] []) <| .ret (.copy (loc "n")) [], 16),
  ("the size of an optional cell with a pointer in generic code", usize,
    let_ "n" usize (call "layout" [gopt (content (.ptr u32))] []) <| .ret (.copy (loc "n")) [], 816),
  ("the size of an optional cell of a type parameter", usize,
    let_ "n" usize (call "optional" [.ptr u32] []) <| .ret (.copy (loc "n")) [], 16)]

def runProgram (base : Program) (R : Ty) (body : S) : Program :=
  let P := MemRunLitmus.program base u32 R body
  { P with
    structs := P.structs ++ [contentDecl, besideDecl]
    traits := P.traits ++ [putTrait, visitTrait]
    impls := P.impls ++ [putImpl, visitImpl]
    fns := ("add32", { params := [("a", .val, u32), ("b", .val, u32)], ret := .owned u32, intrinsic := some (.arith .add .wrapping) }) :: opFns ++ helpers.map (fun (n, g, _) => (n, g)) ++ P.fns
    bodies := helpers.map (fun (n, _, b) => (n, b)) ++ P.bodies }

/-! ## Shared statics (`static.shared`)

```
static LOG: Logged = (1, 7);               // struct Logged { tag: u32, c: Content<u32> }
fn log(r: &Permission) -> &Logged          // the place, and what it needs
```
-/

def loggedDatum (n : Int) : Datum := .fields [.const (.int 1 32 false false), .within "cell" (.fields [.const (.int n 32 false false)])]
def logStatic : StaticDecl := { name := "LOG", ty := beside, init := loggedDatum 7, shared := true }
def logSig : Sg := { params := [("r", .shr, permission)], ret := .places [(false, beside)], intrinsic := some (.mem (.sharedStatic "LOG")) }

/-- `struct LocalCell { c: Content<u32>, only: OneThread }`, which has no `Send`. -/
def localTy : Ty := .named "LocalCell" [] [] []
def localDecls : List StructDecl := [
  { name := "OneThread", fields := [], plain := true, copy := true },
  { name := "LocalCell", fields := [("c", content u32), ("only", .named "OneThread" [] [] [])], plain := true }]
def localDatum : Datum := .fields [.within "cell" (.fields [.const (.int 7 32 false false)]), .fields []]

def withRight (s : S) : S := let_ "r" permission (.struct permission [] []) s
def endRight (s : S) : S := let_ "d" unit (call "drop" [permission] [.val (.move (loc "r"))]) s
def atLog (s : S) : S := .holdCall "l" { callee := .fn "log" } [.shr (loc "r")] [] [] [] s

/-- `{ let p = log(&r); put_in(&p, 9) }`, then the cell read through a second call. -/
def sharedRun : S :=
  withRight <| atLog <| let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| .release "l" [] <|
  atLog <| .holdCall "h" { callee := .fn "get", types := [u32] } [.shr (.field (loc "l") "c"), .shr (loc "r")] [] [] [] <|
  let_ "x" u32 (.use (.copy (loc "h"))) <| let_ "t" u32 (.use (.copy (.field (loc "l") "tag"))) <|
  .release "h" [] <| .release "l" [] <| endRight <|
  let_ "sum" u32 (call "add32" [] [p_ "x", p_ "t"]) <| .ret (.copy (loc "sum")) []

/-- The value of a shared static moved out of its place. -/
def sharedMoved : S :=
  withRight <| atLog <| let_ "x" beside (.use (.move (loc "l"))) <| .release "l" [] <| endRight <| .ret (GenericRunLitmus.int 0 32 false) []

/-- `trait Where { fn at(r: &Permission) -> &Logged }`, whose member for `u32`
is `log`, and a function that asks any `X: Where` for the place. -/
def whereTrait : TraitDecl :=
  { name := "Where", interface := .lam (.sort 1) boolTy, members := [("at", { logSig with intrinsic := none })] }
def whereImpl : Impl :=
  { name := "where_u32", ty := u32, trait := "Where", witness := star, members := [("at", "log")] }
def tagOf (t : Ty) (e : Ev) : S :=
  .holdCall "l" { callee := .member "Where" [t] "at", evidence := [e] } [.shr (loc "r")] [] [] [] <|
  let_ "t" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| .ret (.copy (loc "t")) []
def tagSig : Sg :=
  { typeParams := [{ name := "X", bounds := ["Where"] }], params := [("r", .shr, permission)], ret := .owned u32 }
def sharedByMember : S :=
  withRight <| .holdCall "l" { callee := .member "Where" [u32] "at", evidence := [.impl "where_u32" [] [] []] } [.shr (loc "r")] [] [] [] <|
  let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| .release "l" [] <|
  let_ "t" u32 (.call { callee := .fn "tag_of", types := [u32], evidence := [.impl "where_u32" [] [] []] } [.shr (loc "r")] [] [] []) <|
  endRight <| let_ "sum" u32 (call "add32" [] [p_ "t", u32c 9]) <| .ret (.copy (loc "sum")) []

def zero32 : S := .ret (GenericRunLitmus.int 0 32 false) []

/-- Name, the static, what gives its place, a body, and what the check says. -/
def sharedCases : List (String × List StaticDecl × Sg × S × String) := [
  ("a shared static written behind its borrow", [logStatic], logSig, sharedRun, "ok"),
  ("a shared static whose place a trait's member gives", [logStatic], logSig, sharedByMember, "ok"),
  ("a shared static moved out", [logStatic], logSig, sharedMoved, "core.check.hold"),
  ("a shared static read by its name", [logStatic], logSig,
    let_ "x" u32 (.use (.copy (.field (.stat "LOG") "tag"))) <| .ret (.copy (loc "x")) [], "core.check.static"),
  ("the address of a shared static", [logStatic], logSig,
    let_ "x" (.static beside) (.use (.staticAddr (.stat "LOG"))) zero32, "core.check.static"),
  ("a cell in a static that is not shared", [{ logStatic with shared := false }], { logSig with intrinsic := none }, zero32, "core.check.static"),
  ("a shared static that is mutable too", [{ logStatic with mutable := true }], logSig, zero32, "core.check.static-mut"),
  ("a cell filled outside its module",
    [{ logStatic with init := .fields [.const (.int 1 32 false false), .fields [.const (.int 7 32 false false)]] }], logSig, zero32, "core.check.static"),
  ("a cell filled with two values",
    [{ logStatic with init := .fields [.const (.int 1 32 false false), .within "cell" (.fields [.const (.int 7 32 false false), .const (.int 7 32 false false)])] }],
    logSig, zero32, "core.check.static"),
  ("the place of a static that is not shared", [{ logStatic with ty := u32, init := .const (.int 7 32 false false), shared := false }],
    { logSig with ret := .places [(false, u32)] }, zero32, "core.check.prim"),
  ("the place of a shared static at another type", [logStatic], { logSig with ret := .places [(false, u32)] }, zero32, "core.check.prim"),
  ("the place of a shared static to write", [logStatic], { logSig with ret := .places [(true, beside)] }, zero32, "core.check.prim"),
  ("the place of a shared static with a promise", [logStatic], { logSig with gives := [("h", .ty (c "True"))] }, zero32, "core.check.prim"),
  ("the place of a shared static for a value", [logStatic], { logSig with params := [("n", .val, u32)] }, zero32, "core.check.prim"),
  ("a shared static without a cell", [{ logStatic with ty := u32, init := .const (.int 7 32 false false) }],
    { logSig with ret := .places [(false, u32)] }, zero32, "core.check.static"),
  ("a shared static that must stay on one thread", [{ logStatic with ty := localTy, init := localDatum }], { logSig with ret := .places [(false, localTy)] }, zero32, "core.check.static"),
  ("a shared and a plain static of one name", [logStatic, { name := "LOG", ty := u32, init := .const (.int 7 32 false false) }], logSig, zero32, "core.syntax.decls"),
  ("a plain and a shared static of one name", [{ name := "LOG", ty := u32, init := .const (.int 7 32 false false) }, logStatic], logSig, zero32, "core.syntax.decls")]

def sharedProgram (base : Program) (ds : List StaticDecl) (sig : Sg) (body : S) : Program :=
  let P := runProgram base u32 body
  { P with
    fns := ("log", sig) :: ("tag_of", tagSig) :: P.fns, bodies := ("tag_of", tagOf (.param "X") (.bound (.param "X") 0 [])) :: P.bodies
    traits := P.traits ++ [whereTrait], impls := P.impls ++ [whereImpl]
    structs := P.structs ++ localDecls, oneThread := some "OneThread", statics := ds ++ P.statics }

/-- A signature that is not the operation's. -/
def shapes : List (String × Sg) := [
  ("a cell's address from a cell given by value", { cellSig .cellAt with params := [("c", .val, content T)] }),
  ("a cell's address from a type that is no cell", { cellSig .cellAt with params := [("c", .shr, T)] }),
  ("a value taken out at another type", { cellSig .cellInto with ret := .owned u32 }),
  ("a content lent mutably by a shared right", { cellSig .cellGetMut with params := (cellSig .cellGet).params }),
  ("a value put in that is no cell afterwards", { cellSig .cellNew with ret := .owned T })]

/-! ## A shared static initialized by a closed function -/

def makeLog : S :=
  newU32 "c" 7 <|
  let_ "b" beside (.struct beside [("tag", int 1 32 false), ("c", .move (loc "c"))] []) <|
  .ret (.move (loc "b")) []

def logData : Datum := .fields [.const (.int 1 32 false false), .fields [.const (.int 7 32 false false)]]

def madePrograms (base : Program) : List (String × Program) :=
  let make : Sg := { ret := .owned beside }
  let plain := runProgram base u32 zero32
  let P := { plain with fns := ("log", logSig) :: plain.fns,
                        structs := plain.structs ++ localDecls, oneThread := some "OneThread" }
  let test := fun (n : String) (sg : Sg) (body : S) (data : Datum) =>
    ("made statics, " ++ n, { P with
      statics := [{ logStatic with init := .run "make" data }]
      fns := ("make", sg) :: P.fns, bodies := ("make", body) :: P.bodies })
  let extra := fun (p : String × Program) (sig : Sg) (body : Option S) =>
    (p.1, { p.2 with fns := ("probe", sig) :: p.2.fns,
                      bodies := (body.toList.map fun b => ("probe", b)) ++ p.2.bodies })
  let via := let_ "out" u32 (call "probe" [] []) makeLog
  let probe : Sg := { ret := .owned u32 }
  let ptr : Ty := .fnPtr [] [] u32
  let address : Operand KTm KTy := .fnAddr "probe" [] [] []
  let load := withRight <| atLog <| .release "l" [] <| endRight <| zero32
  let forbidden := test "shared access through a helper" make via logData
  let typed := fun (n : String) (t : Ty) (v : Operand KTm KTy) (x : Datum) =>
    let u := t
    let t := content u
    let body := let_ "c" t (call "cell_new" [u] [.val v]) <|
      .ret (.move (loc "c")) []
    ("made statics, " ++ n, { P with
      statics := [{ logStatic with ty := t, init := .run "make" (.fields [x]) }]
      fns := ("make", { ret := .owned t }) :: P.fns.filter (·.1 != "log")
      bodies := ("make", body) :: P.bodies })
  let callback := typed "callback reading its own static" ptr address (.pointer address)
  let callback := (callback.1, { callback.2 with
    fns := ("log", { logSig with ret := .places [(false, content ptr)] }) :: callback.2.fns })
  let right := fun (n lang : String) =>
    let ty : Ty := .named "Right" [] [] []
    let q := test n { make with params := [("r", .shr, ty)] } makeLog logData
    (q.1, { q.2 with structs := { name := "Right", fields := [], phantom := true,
                                  sealed := some "authority", root := some lang } :: q.2.structs })
  let one := test "a non Send value" { ret := .owned localTy } makeLog localDatum
  let holder : Ty := .named "RunProofHolder" [] [] []
  let impossible := c "False"
  let holderDecl : StructDecl := {
    name := "RunProofHolder", plain := true, proofs := ["h"]
    fields := [("c", content u32), ("h", .logical (.ty impossible) .plain)] }
  let holderData : Datum := .fields [.fields [.const (.int 7 32 false false)], .absent]
  let build := fun (h : KTm) => newU32 "c" 7 <|
    let_ "b" holder (.struct holder [("c", .move (loc "c"))] [("h", h)]) <| .ret (.move (loc "b")) []
  let proofCase := fun (n : String) (sg : Sg) (body : S) =>
    ("made statics, " ++ n, { plain with
       structs := holderDecl :: plain.structs
       statics := [{ logStatic with ty := holder, init := .run "make" holderData }]
       fns := ("make", { sg with ret := .owned holder }) ::
              ("log", { logSig with ret := .places [(false, holder)] }) :: plain.fns
       bodies := ("make", body) :: plain.bodies })
  let readProof := withRight <| atLog <| .letE "h" (.ty impossible) (.field (.var "l") "h") <|
    .release "l" [] <| endRight <| build (.var "h")
  let erased := proofCase "an erased helper reads the proof" make
    (let_ "out" unit (.call { callee := .fn "probe" } [] [] ["h"] []) (build (.var "h")))
  let erasedSig : Sg := { erased := true, gives := [("p", .ty impossible)] }
  let erasedBody := withRight <| atLog <| .ret (.const .unit) [.term (.field (.var "l") "h")]
  let through := sharedProgram base [{ logStatic with init := .run "make" logData }] logSig zero32
  let atBound := withRight <| let_ "tag" u32 (.call { callee := .fn "tag_of", types := [u32], evidence := [.impl "where_u32" [] [] []] } [.shr (loc "r")] [] [] []) <| endRight <| makeLog
  let thread := { plain with
    statics := [{ name := "LOCAL", ty := u32, thread := true, init := .run "start" (.const (.int 0 32 false false)) }],
    fns := ("start", probe) :: plain.fns, bodies := ("start", zero32) :: plain.bodies }
  let readLocal := let_ "h" (.static u32) (.use (.staticAddr (.stat "LOCAL"))) zero32
  let missing := test "a missing initializer" make makeLog logData
  let bounded : Sg := { typeParams := [{ name := "T", bounds := ["Where"] }], erased := true }
  let byBound := let_ "out" unit (.call { callee := .fn "probe", types := [u32], evidence := [.impl "where_u32" [] [] []] } [] [] [] []) makeLog
  let reads : TraitDecl := { name := "Reads", interface := .lam (.sort 1) boolTy, members := [("read", erasedSig)] }
  let readsImpl : Impl := { name := "reads_u32", ty := u32, trait := "Reads", witness := star, members := [("read", "probe")] }
  let throughErased := proofCase "an erased member reads the proof" make
    (let_ "out" unit (.call { callee := .fn "run_via_erased", types := [u32], evidence := [.impl "reads_u32" [] [] []] }
      [] [] ["h"] []) (build (.var "h")))
  let viaSig : Sg := { erasedSig with typeParams := [{ name := "T", bounds := ["Reads"] }] }
  let viaBody := let_ "out" unit (.call { callee := .member "Reads" [T] "read", evidence := [.bound T 0 []] }
      [] [] ["h"] []) (.ret (.const .unit) [.term (.var "h")])
  let viaProgram := (extra throughErased erasedSig (some erasedBody)).2
  let callbackType : Ty := .any [([("Invoke", [], [])], false)] [] u32
  let invoke : TraitDecl := { name := "Invoke", interface := .lam (.sort 1) boolTy, members := [("apply", probe)] }
  let impl : Impl := { name := "invoke_u32", ty := u32, trait := "Invoke", witness := star, members := [("apply", "probe")] }
  let dynBody := let_ "obj" callbackType (.anyMk callbackType [u32] [] [.impl "invoke_u32" [] [] []] (int 0 32 false)) <|
    .openAny (loc "obj") callbackType ["X"] [] <|
    let_ "out" u32 (.call { callee := .member "Invoke" [.param "X"] "apply", evidence := [.bound (.param "X") 0 []] }
        [] [] [] []) makeLog
  let dynCall := extra (test "a trait value call" make dynBody logData) probe (some zero32)
  [test "cell with checked contents" make makeLog logData,
   test "data that omits a cell" make makeLog .absent,
   test "data that omits a number" make makeLog (.fields [.absent, .fields [.const (.int 7 32 false false)]]),
   test "forged nested run" make makeLog (.fields [.run "make" .absent, .fields [.const (.int 7 32 false false)]]),
   test "unwritten number" make makeLog (.fields [.unwritten, .fields [.const (.int 7 32 false false)]]),
   test "out of range content" make makeLog (.fields [.const (.int 1 32 false false), .fields [.const (.int (-1) 32 false false)]]),
   test "a different result type" probe zero32 logData,
   right "the abort loan" "root.abort",
   right "a globals loan" "root.globals",
   extra (test "safe helper" make via logData) probe (some zero32),
   test "a parameter" { make with params := [("a", .val, u32)] } makeLog logData,
   proofCase "a false entry" { make with needs := [⟨"h", .ty impossible⟩] } (build (.var "h")),
   proofCase "reads its own proof" make readProof,
   extra erased erasedSig (some erasedBody),
   (throughErased.1, { viaProgram with
       traits := viaProgram.traits ++ [reads], impls := viaProgram.impls ++ [readsImpl]
       fns := ("run_via_erased", viaSig) :: viaProgram.fns, bodies := ("run_via_erased", viaBody) :: viaProgram.bodies }),
   (dynCall.1, { dynCall.2 with traits := dynCall.2.traits ++ [invoke], impls := dynCall.2.impls ++ [impl] }),
   ("made statics, shared access through a parameter bound", { through with
       fns := ("make", make) :: through.fns, bodies := ("make", atBound) :: through.bodies }),
   ("made statics, bodyless bound names shared access", { through with
       fns := ("make", make) :: ("probe", bounded) :: through.fns,
       bodies := ("make", byBound) :: through.bodies }),
   (missing.1, { missing.2 with bodies := P.bodies }),
   ("made statics, thread local number", thread),
   ("made statics, handle into a thread local", { thread with
      bodies := ("reader", readLocal) :: thread.bodies, fns := ("reader", probe) :: thread.fns }),
   test "an open type" { make with typeParams := [{name := "T"}] } makeLog logData,
   test "an open type marked Closed" { make with typeParams := [{name := "T"}], closed := ["T"] } makeLog logData,
   test "shared access" make (withRight <| atLog <| .release "l" [] <| endRight <| makeLog) logData,
   extra forbidden probe (some load),
   extra (test "a machine query" make via logData) probe none,
   extra (test "a C call" make via logData) { probe with cAbi := true } none,
   extra (test "a function pointer call" make (let_ "out" u32 (.callPtr address []) makeLog) logData) probe (some zero32),
   extra callback probe (some load),
   ("made statics, cell without bytes", { plain with
       statics := [{ logStatic with ty := content unit, init := .run "make" .absent }]
       fns := ("make", { ret := .owned (content unit) }) :: plain.fns
       bodies := ("make", let_ "c" (content unit) (call "cell_new" [unit] [.val (.const .unit)]) <|
         .ret (.move (loc "c")) []) :: plain.bodies }),
   extra (typed "callback with no body" ptr address (.pointer address)) probe none,
   extra (typed "callback of another type" ptr address (.pointer (.fnAddr "make" [] [] []))) probe (some zero32),
   (one.1, { one.2 with
       statics := [{ logStatic with ty := localTy, init := .run "make" localDatum }],
       fns := one.2.fns.filter (·.1 != "log") })]

/-- Array blocks are checked even for zero elements. A made element
does not provide a proof of its value, unlike the model of a constant. -/
def arrayPrograms (P : Program) : List (String × Program) :=
  let number : Sg := { ret := .owned u32 }
  let value := intConst 0 32 false
  let h := refl (intTy 32 false) value
  let constant : S := .ret (int 0 32 false) [.term h]
  let data : Datum := .const (.int 0 32 false false)
  let run := fun (f : String) (n : Len) (x : Datum) => let_ "a" (.array u32 n) (.arrayMade { callee := .fn f } x n)
  let block := fun (f : String) => run f (.lit 3) data zero32
  let constBlock := fun (m : KTm) =>
    withArray 3 (.arrayConst { callee := .fn "make" } m (.lit 3)) (readAt 2 h)
  let testIn := fun (P : Program) (name : String) (body : S) (sig : Sg) (maker : S) (useSig : Sg) =>
    ("made arrays, " ++ name, { P with
      fns := ("build", useSig) :: ("make", sig) :: P.fns
      bodies := ("build", body) :: ("make", maker) :: P.bodies })
  let test := testIn P
  let simple := fun name body => test name body number zero32 number
  let via := fun (name : String) (helper : S) =>
    let (n, p) := test name (block "make") number
      (let_ "r" u32 (call "helper" [] []) (.ret (.copy (loc "r")) [])) number
    (n, { p with fns := ("helper", number) :: p.fns, bodies := ("helper", helper) :: p.bodies })
  let generic : Sg := { number with typeParams := [{ name := "T" }] }
  let empty := run "make" (.lit 0) data zero32
  let atType := fun (t : Ty) => let_ "a" (.array u32 (.lit 0))
    (.arrayMade { callee := .fn "make", types := [t] } data (.lit 0)) zero32
  let indexed : Sg := { number with generic := [("i", .ty (c "Nat"))] }
  let atIndex := fun (i : KTm) => let_ "a" (.array u32 (.lit 0))
    (.arrayMade { callee := .fn "make", indices := [i] } data (.lit 0)) zero32
  let literalAt := fun (m : KTm) => withArray 0
    (.arrayConst { callee := .fn "make", indices := [.var "i"] } m (.lit 0)) zero32
  let getter : Sg := { u32Main 0 with generic := indexed.generic }
  let erased : Sg := { erased := true }
  let dead := let_ "a" (.array (.tuple []) (.lit 1)) (.arrayMade { callee := .fn "make" } .absent (.lit 1)) (.ret (.const .unit) [])
  let holder : Ty := .named "ProofFromArray" [] [] []
  let holderDecl : StructDecl := {
    name := "ProofFromArray", plain := true, copy := true, proofs := ["h"]
    fields := [("n", u32), ("h", .logical (.ty (c "False")) .plain)] }
  let ownProof := let_ "a" (.array holder (.lit 3))
    (.arrayMade { callee := .fn "build" } (.fields [data, .absent]) (.lit 3))
    (.ret (.copy (.elem (loc "a") (ixc 0) (embed (numeralLe 1 3)))) [])
  let typed := fun (name : String) (mark : Bool) =>
    let decl : StructDecl := { name := "Entry", plain := true, literal := mark, fields := [("x", u32)] }
    let t : Ty := .named "Entry" [] [] []
    let Q := { P with structs := decl :: P.structs }.withSnapshots
    let m := (logic Q).struct t [("x", value)]
    let E := image Q t
    let sig : Sg := { ret := .owned t, gives := [("same", .ty (eq E (v "result") m))] }
    let maker := let_ "e" t (.struct t [("x", int 0 32 false)] [])
      (.ret (.move (loc "e")) [.term (refl E m)])
    let body := let_ "a" (.array t (.param "N"))
      (.arrayConst { callee := .fn "make" } m (.param "N")) zero32
    let pair := test name body sig maker { number with typeParams := ConstParamLitmus.onN }
    (pair.1, { pair.2 with structs := Q.structs })
  let execute := fun (name : String) (init : RVal KTm KTy) (sig : Sg) (maker : S) =>
    ("array execution, " ++ name, { P with
      fns := ("main", number) :: ("make", sig) :: P.fns
      bodies := ("main", withArray 3 init (.ret (.copy (.elem (loc "a") (ixc 2) (embed (numeralLe 3 3)))) [])) :: ("make", maker) :: P.bodies })
  let x := intConst 42 32 false
  [execute "run" (.arrayMade { callee := .fn "make" } (.const (.int 42 32 false false)) (.lit 3))
     number (.ret (int 42 32 false) []),
   execute "literal" (.arrayConst { callee := .fn "make" } x (.lit 3))
     (u32Main 42) (.ret (int 42 32 false) [.term (refl (intTy 32 false) x)]),
   simple "three numbers" (block "make"),
   simple "zero elements" empty,
   test "variable count" (run "make" (.param "N") data zero32) number zero32
     { number with typeParams := ConstParamLitmus.onN },
   testIn (runProgram P u32 zero32) "noncopy cells" (let_ "a" (.array beside (.lit 4)) (.arrayMade { callee := .fn "make" } logData (.lit 4)) zero32)
     { ret := .owned beside } makeLog number,
   typed "noncopy literal" true,
   typed "missing literal" false,
   test "known element" (constBlock value) (u32Main 0) constant (u32Main 0),
   test "generic literal" (literalAt value) getter constant indexed,
   test "false model at zero" (literalAt (intConst 1 32 false)) getter constant indexed,
   test "false model" (constBlock (intConst 1 32 false)) (u32Main 0) constant (u32Main 0),
   test "no model" (constBlock value) number zero32 (u32Main 0),
   test "data proves nothing" (run "make" (.lit 3) data (readAt 2 h)) number zero32 (u32Main 0),
   simple "bad data at zero" (run "make" (.lit 0) .absent zero32),
   simple "unknown maker" (block "missing"),
   ("made arrays, a proof from its own result", { P with
      structs := holderDecl :: P.structs, fns := ("build", { ret := .owned holder }) :: P.fns,
      bodies := ("build", ownProof) :: P.bodies }),
   simple "direct cycle" (block "build"),
   test "two blocks form a cycle" (block "make") number (block "build") number,
   via "through a helper" zero32,
   via "through a second block" (block "leaf") |>.map id (fun p =>
     { p with fns := ("leaf", number) :: p.fns, bodies := ("leaf", zero32) :: p.bodies }),
   via "helper calls the enclosing function" (let_ "r" u32 (call "build" [] []) zero32),
   test "concrete type" (atType u32) generic zero32 number,
   test "open parameter" (atType T) generic zero32 generic,
   test "closed parameter" (atType T) generic zero32 { generic with closed := ["T"] },
   test "hidden parameter" (atType (.ptr T)) generic zero32 generic,
   test "variable length in argument" (atType (.array u32 (.param "N"))) generic zero32
     { number with typeParams := ConstParamLitmus.onN },
   test "concrete logical argument" (atIndex (.nat 1)) indexed zero32 number,
   test "open logical argument" (atIndex (.var "i")) indexed zero32 indexed,
   test "erased body" dead {} (.ret (.const .unit) []) erased,
   test "run in a constant" (constBlock value) (u32Main 0)
     (run "build" (.lit 3) data constant) (u32Main 0)]

/-- A seeded mix of plain calls and array blocks. Plant a back edge
at the last helper. Even a zero-length block must break the cycle. -/
def arrayGraph (base : Program) (seed : Nat) (cycle : Bool) : Program := Id.run do
  let mut p := base
  let mut x := seed
  let count := 2 + seed % 13
  for i in [:count] do
    x := (x * 1664525 + 1013904223) % 2^32
    let g := s!"node{i}"
    let next := s!"node{(i + 1) % count}"
    let n := Len.lit (x % 5)
    let body := if i + 1 == count && !cycle then zero32
      else if i == 0 || x % 3 == 0 then
        let_ "a" (.array u32 n) (.arrayMade { callee := .fn next } (.const (.int 0 32 false false)) n) zero32
      else let_ "r" u32 (call next [] []) zero32
    p := { p with fns := (g, { ret := .owned u32 }) :: p.fns, bodies := (g, body) :: p.bodies }
  return p

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map (fun t => (s!"cells, {t.name}", traitProgram P t))
    ++ runs.map (fun (n, R, body, _) => (s!"cells, {n}", runProgram base R body))
    ++ sharedCases.map (fun (n, d, sig, body, _) => (s!"shared statics, {n}", sharedProgram base d sig body))
    ++ shapes.map (fun (n, sig) =>
      let P := runProgram base u32 (.ret (GenericRunLitmus.int 0 32 false) [])
      (s!"cells, {n}", { P with fns := ("odd", sig) :: P.fns }))

end

end Proverb.CoreSpec.Kernel.CellLitmus
