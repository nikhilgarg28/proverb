import Proverb.CoreSpec.StaticMutLitmus

/-!
# Handles to statics (`types.static`)

`static T` is the address of a value that is in the compiled program.

```
fn get<T>(h: static T) -> &T
```
-/
namespace Proverb.CoreSpec.Kernel.StaticLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (u64 unit memSig let_ op p_)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int T)
open Proverb.CoreSpec.Kernel.StaticMutLitmus (nat limits limitsDecl byte tenToTwenty shared_ static_ knownSig give known
  ret staticMut)

def text (s : String) : Datum := .const (.str s)

/-- `struct Named { name: static str, limits: static Limits }` -/
def namedTy : Ty := .named "Named" [] [] []
def namedDecl : StructDecl :=
  { name := "Named", fields := [("name", .static .str), ("limits", .static limits)], copy := true, plain := true }

/-- `struct Points { at: static u8, n: u8 }`, whose model holds the models of
the byte it leads to and of `n`. -/
def points : Ty := .named "Points" [] [] []
def pointsDecl : StructDecl :=
  { name := "Points", fields := [("at", .static u8), ("n", u8)], copy := true, plain := true, model := some "PointsM" }
def pointsModel (at_ n : Nat) : KTm := apps (c "PointsM.mk") [.nat at_, .nat n]

/-- `struct With<T> { first: u8, at: static T, last: u8 }` -/
def with_ (t : Ty) : Ty := .named "With" [t] [] []
def withDecl : StructDecl :=
  { name := "With", typeParams := [{ name := "T" }], fields := [("first", u8), ("at", .static T), ("last", u8)]
    copy := true, plain := true }

/-- The value that the handle `h` leads to, in a proposition. -/
def leads : KTm := .field (v "h") "value"

/-- `fn get<T>(h: static T) -> (r: &T) gives(@(r === value(h)))` -/
def getSig : KernelLitmus.Sig :=
  { memSig .staticGet with gives := [("same", .ty (eq (v "T") (v "result") leads))] }

/-- `using h.get() as p { rest }` -/
def using_ (h : Operand KTm KTy) (t : Ty) (rest : S) : S :=
  .holdCall "p" { callee := .fn "get", types := [t] } [.val h] [] ["same"] [] rest

/-- `using h.get() as p { r = copy <p's part>; } rest` -/
def read (r : String) (rt : Ty) (h : Operand KTm KTy) (t : Ty) (part : Place KTm KTy → Place KTm KTy) (rest : S) : S :=
  .var r rt <| using_ h t <| .assign (loc r) (.use (.copy (part (loc "p")))) <| .release "p" [] rest

/-- The snapshot of the place `p`: each function here makes no other fresh
name before it. -/
def pK : KTm := v "%0"

/-- `P` of the place `p`, whose snapshot type is `A`, from `w : P value(h)`
and `same : p === value(h)`. -/
def through (A : KTm) (P : KTm → KTm) (w : KTm) : KTm :=
  apps (c "Eq.rec" [0, 1]) [A, pK, .lam A (.lam (eq A pK (.bound 0)) (.pi (P (.bound 1)) (P pK))),
    .lam (P pK) (.bound 0), leads, v "same", w]

def u8K : KTm := intTy 8 false
def byteK (n : Nat) : KTm := intConst n 8 false

/-- `fn name(h: static t, is: P value(h)) -> u8` -/
def readSig (t : Ty) (P : KTm → KTm) : KernelLitmus.Sig :=
  { params := [("h", .val, .static t)], needs := [{ name := "is", ty := .ty (P leads) }], ret := .owned u8 }

/-- `fn model_is<T: Copy>(k: Nat, x: T, is: T::model_of(x) === k)`, at the model
type `Nat` of `T`. -/
def modelIsSig : KernelLitmus.Sig :=
  let M := KTm.var (modelName "T")
  { typeParams := [{ name := "T", copy := true }], generic := [("k", .ty M)], params := [("x", .val, T)]
    needs := [{ name := "is", ty := .ty (eq M (.app (.var (modelFnName "T")) (v "x")) (v "k")) }]
    ret := .owned u8 }

def is20 (x : KTm) : KTm := eq u8K x (byteK 20)
def high20 (x : KTm) : KTm := is20 (.field x "high")
def twoOf (s : KTm) : KTm := natLe (.nat 2) (listLen u8K (seqList u8K (sliceRange 64 u8K) s))

/-- `{ using h.get() as p { let x = <p's part>; r = known(x) } r }` -/
def knownBody (t : Ty) (A : KTm) (part : Place KTm KTy → Place KTm KTy) (P : KTm → KTm) : S :=
  .var "r" u8 <| using_ (.copy (loc "h")) t <| let_ "x" u8 (.use (.copy (part (loc "p")))) <|
  .assign (loc "r") (.call { callee := .fn "known" } [.val (.copy (loc "x"))] [.term (through A P (v "is"))] [] []) <|
  .release "p" [] <| give "r"

/-- `fn byte_at(h: static u8, is: value(h) === 20) -> u8`,
`fn high_at(h: static Limits, is: value(h).high === 20) -> u8` and
`fn second_of(h: static [u8], is: 2 <= value(h).len()) -> u8 { h.get()[1] }` -/
def readers : List (String × KernelLitmus.Sig × Option S) := [
  ("byte_at", readSig u8 is20, some (knownBody u8 u8K id is20)),
  ("high_at", readSig limits high20, some (knownBody limits (.shapeTy (.named "Limits" .nil)) (.field · "high") high20)),
  ("second_of", readSig (.slice u8) twoOf, some <|
    read "x" u8 (.copy (loc "h")) (.slice u8)
      (.elem · (ixc 1) (through (sliceTy 64 u8K) twoOf (v "is"))) <| give "x")]

/-- `return f(h)`, with the proof `is` of what `f` needs. -/
def ask (f : String) (h : Operand KTm KTy) (is : KTm) : S :=
  let_ "r" u8 (.call { callee := .fn f } [.val h] [.term is] [] []) <| give "r"
def byteAt (h : Operand KTm KTy) : S := ask "byte_at" h (refl u8K (byteK 20))
def highAt (h : Operand KTm KTy) : S := ask "high_at" h (refl u8K (byteK 20))
def secondOf (h : Operand KTm KTy) : S := ask "second_of" h (embed (numeralLe 2 3))

/-- `fn read_at<T: Copy>(h: static T) -> T { *h.get() }` -/
def readAtSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T", copy := true }], params := [("h", .val, .static T)], ret := .owned T }
def readAtBody : S := read "r" T (.copy (loc "h")) T id <| .ret (.copy (loc "r")) []

/-- `fn read_in<T: Copy>(w: With<T>) -> T { read_at(w.at) }` -/
def readInSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T", copy := true }], params := [("w", .val, with_ T)], ret := .owned T }
def readInBody : S :=
  let_ "r" T (.call { callee := .fn "read_at", types := [T] } [.val (.copy (.field (loc "w") "at"))] [] [] []) <|
  .ret (.copy (loc "r")) []

/-- `fn count<T>(h: static [T]) -> usize { h.get().len() }` -/
def countSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T" }], params := [("h", .val, .static (.slice T))], ret := .owned MemRunLitmus.usize }
def countBody : S :=
  .var "r" MemRunLitmus.usize <| using_ (.copy (loc "h")) (.slice T) <| .assign (loc "r") (.len (loc "p")) <|
  .release "p" [] <| .ret (.copy (loc "r")) []

/-- `fn low() -> static u8 { &static LIMITS.low }` -/
def lowSig : KernelLitmus.Sig := { params := [], ret := .owned (.static u8) }
def modelIs (t : Ty) (k : KTm) (x : Operand KTm KTy) (M : KTm := c "Nat") : S :=
  let_ "r" u8 (.call { callee := .fn "model_is", types := [t], indices := [k] } [.val x]
    [.term (refl M k)] [] []) <| give "r"

/-- `fn as_byte(h: static u8, is: h === n) -> u8`, `n` of the type given: a
proposition only where that is the type of a handle. -/
def asByteSig (A : KTm) (n : KTm) : KernelLitmus.Sig :=
  { params := [("h", .val, .static u8)], needs := [{ name := "is", ty := .ty (eq A (v "h") n) }], ret := .owned u8 }
/-- The snapshot type of a `static u8`, and a value of it. -/
def handleShape : Shape := .named staticSnap (.ofList [u8K])
def handleK (n : Nat) : KTm := .record handleShape (.ofList [byteK n])

def lowBody : S := .ret (.staticAddr (.field (.stat "LIMITS") "low")) []

def table : StaticDecl := shared_ "TABLE" (.array u8 (.lit 3)) (.array [byte 10, byte 20, byte 30])
def limitsStatic : StaticDecl := shared_ "LIMITS" limits tenToTwenty
def byteStatic : StaticDecl := shared_ "BYTE" u8 (byte 20)
def north : StaticDecl := shared_ "%north" .str (text "north")

/-- `TABLE[..n]` -/
def upTo (n : Nat) : Place KTm KTy :=
  .range (.stat "TABLE") (ixc 0) (ixc n)
    (apps (c "And.intro") [natLe (.nat 0) (.nat n), natLe (.nat n) (.nat 3), embed (numeralLe 0 n), embed (numeralLe n 3)])
def whole : Place KTm KTy := upTo 3
def first : Place KTm KTy := upTo 1

/-- `x[n]`, where `x` has three elements. -/
def at_ (n : Nat) (x : Place KTm KTy) : Place KTm KTy := .elem x (ixc n) (embed (numeralLe (n + 1) 3))

def handle (x : Place KTm KTy) (rest : S) (t : Ty := u8) : S := let_ "h" (.static t) (.use (.staticAddr x)) rest
def h : Operand KTm KTy := .copy (loc "h")

def case_ (name : String) (body : S) (expect : String := "ok") (retTy : Ty := u8) (known : Nat := 20)
    (statics : List StaticDecl := []) (get := getSig)
    (more : List (String × KernelLitmus.Sig × Option S) := []) : TraitCase :=
  let fns : List (String × KernelLitmus.Sig × Option S) :=
    [("read_at", readAtSig, some readAtBody), ("read_in", readInSig, some readInBody), ("count", countSig, some countBody),
     ("low", lowSig, some lowBody), ("model_is", modelIsSig, some (ret 20)), ("known", knownSig known, some (give "x"))] ++ readers ++ more
  { name, structs := [StaticMutLitmus.staticMutDecl, limitsDecl, namedDecl, withDecl, pointsDecl]
    inductives := [modelInductive "PointsM" [.constant "Nat" [], .constant "Nat" []]], enums := [slotDecl true]
    statics := [byteStatic, table, limitsStatic, north] ++ statics
    body, expect, sig := { params := [], ret := .owned retTy }
    bodies := ("pair_get", pairGetBody) :: fns.filterMap fun (f, _, b) => (f, ·) <$> b
    fns := [("pair_get", pairGetSig), ("get", get)] ++ fns.map fun (f, s, _) => (f, s) }

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "a handle leads to the static" (handle (.stat "BYTE") <| read "x" u8 h u8 id <| give "x"), some 20),
  (case_ "a handle's value is the static's" (handle (.stat "BYTE") <| byteAt h), some 20),
  (case_ "a handle's value is not another value" (handle (.stat "OTHER") <| byteAt h) "core.check.call"
    (statics := [shared_ "OTHER" u8 (byte 9)]), none),
  (case_ "a handle to a field" (handle (.field (.stat "LIMITS") "high") <| byteAt h), some 20),
  (case_ "a handle to an element" (handle (at_ 1 (.stat "TABLE")) <| byteAt h), some 20),
  (case_ "a field through a handle to a struct" (handle (.stat "LIMITS") (t := limits) <| highAt h), some 20),
  (case_ "an element through a handle to an array"
    (handle (.stat "TABLE") (t := .array u8 (.lit 3)) <| read "x" u8 h (.array u8 (.lit 3)) (at_ 1) <| give "x"), some 20),
  (case_ "an element through a handle to a slice" (handle whole (t := .slice u8) <| secondOf h), some 20),
  (case_ "an element through a handle to a slice too short" (handle first (t := .slice u8) <| secondOf h)
    "core.check.call", none),
  (case_ "the length of a slice through a handle" (retTy := MemRunLitmus.usize)
    (handle whole (t := .slice u8) <|
      let_ "n" MemRunLitmus.usize (.call { callee := .fn "count", types := [u8] } [.val h] [] [] []) <| give "n"), some 3),
  (case_ "a handle to text" (handle (.stat "%north") (t := .str) <| using_ h .str <| .release "p" [] <| ret 20), some 20),
  (case_ "a handle at a type parameter"
    (handle (.stat "LIMITS") (t := limits) <|
      let_ "x" limits (.call { callee := .fn "read_at", types := [limits] } [.val h] [] [] []) <|
      .ret (.copy (.field (loc "x") "high")) []), some 20),
  (case_ "a handle in a struct at a type parameter"
    (handle (.stat "LIMITS") (t := limits) <|
      let_ "w" (with_ limits) (.struct (with_ limits) [("first", int 1 8 false), ("at", h), ("last", int 2 8 false)] []) <|
      let_ "x" limits (.call { callee := .fn "read_in", types := [limits] } [.val (.copy (loc "w"))] [] [] []) <|
      .ret (.copy (.field (loc "x") "high")) []), some 20),
  (case_ "a handle a function returns"
    (let_ "h" (.static u8) (.call { callee := .fn "low" } [] [] [] []) <| read "x" u8 h u8 id <| give "x"), some 10),
  -- a handle in a static (`const.expr`)
  (case_ "a static that is a handle" (byteAt (.copy (.stat "AT")))
    (statics := [shared_ "AT" (.static u8) (.address "BYTE")]), some 20),
  (case_ "a static that is a handle to another value" (byteAt (.copy (.stat "AT"))) "core.check.call"
    (statics := [shared_ "OTHER" u8 (byte 9), shared_ "AT" (.static u8) (.address "OTHER")]), none),
  (case_ "a static that is a handle to a slice" (secondOf (.copy (.stat "AT")))
    (statics := [shared_ "AT" (.static (.slice u8)) (.address "TABLE")]), some 20),
  (case_ "a struct in a static that holds handles" (highAt (.copy (.field (.stat "BOTH") "limits")))
    (statics := [shared_ "BOTH" namedTy (.fields [.address "%north", .address "LIMITS"])]), some 20),
  (case_ "an array of handles in a static" (byteAt (.copy (.elem (.stat "ALL") (ixc 1) (embed (numeralLe 2 2)))))
    (statics := [shared_ "OTHER" u8 (byte 9), shared_ "ALL" (.array (.static u8) (.lit 2)) (.array [.address "OTHER", .address "BYTE"])]),
    some 20),
  -- the snapshot of a handle has a type of its own, and its model is the
  -- model of the value it leads to
  (case_ "a handle's snapshot holds the value"
    (more := [("as_byte", asByteSig (.shapeTy handleShape) (handleK 20), some (ret 20))])
    (handle (.stat "BYTE") <| ask "as_byte" h (refl (.shapeTy handleShape) (handleK 20))), some 20),
  (case_ "a handle's snapshot is not the value"
    (more := [("as_byte", asByteSig u8K (byteK 20), some (ret 20))])
    (handle (.stat "BYTE") <| ask "as_byte" h (refl u8K (byteK 20))) "core.check.call", none),
  (case_ "a handle's model is the value's" (handle (.stat "BYTE") <| modelIs (.static u8) (.nat 20) h), some 20),
  (case_ "a handle's model is not another value's" (handle (.stat "BYTE") <| modelIs (.static u8) (.nat 9) h) "core.check.call", none),
  (case_ "the model of a handle to a handle" (statics := [shared_ "AT" (.static u8) (.address "BYTE")])
    (handle (.stat "AT") (t := .static u8) <| modelIs (.static (.static u8)) (.nat 20) h), some 20),
  (case_ "the model of a struct that holds a handle"
    (handle (.stat "BYTE") <| let_ "s" points (.struct points [("at", h), ("n", int 5 8 false)] []) <|
      modelIs points (pointsModel 20 5) (.copy (loc "s")) (c "PointsM")), some 20),
  (case_ "the model of a struct that holds a handle to another value" (statics := [shared_ "OTHER" u8 (byte 9)])
    (handle (.stat "OTHER") <| let_ "s" points (.struct points [("at", h), ("n", int 5 8 false)] []) <|
      modelIs points (pointsModel 20 5) (.copy (loc "s")) (c "PointsM")) "core.check.call", none),
  -- what is refused
  (case_ "the address of a local" (let_ "b" u8 (.use (int 20 8 false)) <| handle (loc "b") <| ret 0)
    "core.check.static-addr", none),
  (case_ "the address of a static mut" (handle (.stat "COUNT") (t := staticMut u8) <| ret 0)
    "core.check.static-addr" (statics := [static_ "COUNT"]), none),
  (case_ "a handle at another type" (handle (.stat "BYTE") (t := .bool) <| ret 0) "core.check.assign", none),
  (case_ "a slice's place read from a handle to an array"
    (handle (.stat "TABLE") (t := .array u8 (.lit 3)) <| read "x" u8 h (.slice u8) (at_ 1) <| give "x")
    "core.check.call", none),
  (case_ "a static written through its handle"
    (handle (.stat "BYTE") <| using_ h u8 <| .assign (loc "p") (.use (int 1 8 false)) <| .release "p" [] <| ret 0) "core.check.assign", none),
  (case_ "a handle in a static to one declared later" (ret 0) "core.check.static"
    (statics := [shared_ "AT" (.static u8) (.address "LATER"), shared_ "LATER" u8 (byte 1)]), none),
  (case_ "a handle in a static to itself" (ret 0) "core.check.static"
    (statics := [shared_ "AT" (.static u8) (.address "AT")]), none),
  (case_ "a handle in a static to a static mut" (ret 0) "core.check.static"
    (statics := [static_ "COUNT", shared_ "AT" (.static (staticMut u8)) (.address "COUNT")]), none),
  (case_ "a handle in a static at another type" (ret 0) "core.check.static"
    (statics := [shared_ "AT" (.static .bool) (.address "BYTE")]), none),
  (case_ "a handle in a static to an array as a slice of another type" (ret 0) "core.check.static"
    (statics := [shared_ "AT" (.static (.slice .bool)) (.address "TABLE")]), none),
  (case_ "an address where a pointer is wanted" (ret 0) "core.check.static"
    (statics := [shared_ "AT" (.ptr u8) (.address "BYTE")]), none),
  (case_ "get gives a place to write" (ret 0) "core.check.prim"
    (get := { getSig with ret := .places [(true, T)] }), none),
  (case_ "get gives another type" (ret 0) "core.check.prim"
    (get := { getSig with ret := .places [(false, u8)] }), none),
  (case_ "get takes a pointer" (ret 0) "core.check.prim"
    (get := { getSig with params := [("h", .val, .ptr T)] }), none)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"statics, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.StaticLitmus
