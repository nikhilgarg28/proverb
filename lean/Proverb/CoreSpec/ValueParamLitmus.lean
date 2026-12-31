import Proverb.CoreSpec.StaticLitmus
import Proverb.CoreSpec.ConstParamLitmus

/-!
# Const parameters of other types than `usize` (`core.syntax.const.arg`)

```
struct Flag<const ON: bool> { n: u8 }
struct Tag<const K: Kind> {}
enum Kind { Leaf, Pair(u8, u8) }
struct Point { x: u8, y: u8 }

fn is_on<const ON: bool>(f: &Flag<ON>) -> (r: bool) gives(@(r === ON)) { ON }
fn x_of<const P: Point>() -> u8 { P.x }
fn name<const NAME: static str>() -> static str { NAME }

trait Sized { fn size(self: &Self) -> u8; }
impl<const ON: bool> Sized for Flag<ON> { size_flag }
```

In proofs a parameter is one value of its type, about which nothing else is
known.
-/
namespace Proverb.CoreSpec.Kernel.ValueParamLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (unit memSig let_ op p_)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call T)
open Proverb.CoreSpec.Kernel.ConstParamLitmus (sizedTrait ret loc_ add nat)
open Proverb.CoreSpec.Kernel.StaticLitmus (text)

def param (n : String) (t : Ty) : TyParam := { name := n, const := true, type := some t }
def value (t : Ty) (d : Datum) : Ty := .value t (.data d)
def var (t : Ty) (n : String) : Ty := .value t (.param n)
def byte (n : Int) : Datum := .const (.int n 8 false false)
def bool (b : Bool) : Ty := value .bool (.const (.bool b))
def ON : Ty := var .bool "ON"
def onFlag : List TyParam := [param "ON" .bool]

def flag (a : Ty) : Ty := .named "Flag" [a] [] []
def flagDecl : StructDecl := { name := "Flag", typeParams := onFlag, fields := [("n", u8)], plain := true }

def kind : Ty := .named "Kind" [] [] []
def kindDecl : EnumDecl :=
  { name := "Kind", variants := [("Leaf", []), ("Pair", [u8, u8])], copy := true, plain := true }
def tag (a : Ty) : Ty := .named "Tag" [a] [] []
def tagDecl : StructDecl :=
  { name := "Tag", typeParams := [param "K" kind], fields := [], plain := true, phantom := true }

def point : Ty := .named "Point" [] [] []
def pointDecl : StructDecl :=
  { name := "Point", fields := [("x", u8), ("y", u8)], copy := true, plain := true }
def at_ (x y : Int) : Ty := value point (.fields [byte x, byte y])

def str : Ty := .static .str
def named (s : String) : Ty := value str (.handle (text s))
def bytes3 : Ty := .array u8 (.lit 3)

/-- The functions a case can call. -/
def fns : List (String × KernelLitmus.Sig × Option S) := [
  ("is_on", { typeParams := onFlag, params := [("f", .shr, flag ON)], ret := .owned .bool
              gives := [("same", .ty (eq boolTy (v "result") (v "ON")))] },
    some <| .ret (.value .bool (.param "ON")) [.term (refl boolTy (v "ON"))]),
  ("pass_on", { typeParams := [param "B" .bool], params := [("f", .shr, flag (var .bool "B"))], ret := .owned .bool },
    some <| let_ "r" .bool (.call { callee := .fn "is_on", types := [var .bool "B"] } [loc_ "f"] [] ["same"] []) <|
      .ret (.copy (loc "r")) []),
  ("x_of", { typeParams := [param "P" point], params := [], ret := .owned u8 },
    some <| let_ "p" point (.use (.value point (.param "P"))) <| .ret (.copy (.field (loc "p") "x")) []),
  ("name", { typeParams := [param "NAME" str], params := [], ret := .owned str },
    some <| .ret (.value str (.param "NAME")) []),
  ("third", { typeParams := [param "A" bytes3], params := [], ret := .owned u8 },
    some <| let_ "a" bytes3 (.use (.value bytes3 (.param "A"))) <|
      .ret (.copy (.elem (loc "a") (ixc 2) (embed (numeralLe 3 3)))) []),
  ("size_flag", { typeParams := onFlag, params := [("f", .shr, flag ON)], ret := .owned u8 },
    some <| let_ "on" .bool (.use (.value .bool (.param "ON"))) <| .case (.copy (loc "on")) "was" [("true", some [], ret 1), ("false", some [], ret 2)]),
  ("size_of_any", { typeParams := [{ name := "T", bounds := ["Sized"] }], params := [("x", .shr, T)], ret := .owned u8 },
    some <| let_ "r" u8 (.call { callee := .member "Sized" [T] "size", evidence := [.bound T 0 []] } [loc_ "x"] [] [] []) <|
      .ret (.copy (loc "r")) []),
  ("must", { generic := [("x", .ty boolTy), ("y", .ty boolTy)]
             needs := [{ name := "same", ty := .ty (eq boolTy (v "x") (v "y")) }], params := [], ret := .owned unit }, none),
  ("take_leaf", { params := [("t", .val, tag (value kind (.variant "Leaf" [])))], ret := .owned unit },
    some <| .ret (.const .unit) []),
  ("add", { params := [("a0", .val, u8), ("a1", .val, u8)], ret := .owned u8, intrinsic := some (.arith .add .wrapping) }, none)]

def sizedFlag : Impl :=
  { name := "sized_flag", typeParams := onFlag, ty := flag ON, trait := "Sized", witness := star
    members := [("size", "size_flag")] }

def case_ (name : String) (body : S) (expect : String := "ok") (structs : List StructDecl := [])
    (impls : List Impl := []) (more : List (String × KernelLitmus.Sig × Option S) := [])
    (enums : List EnumDecl := []) (typeParams : List TyParam := []) : TraitCase :=
  let fns := fns ++ more
  { name, body, expect, traits := [sizedTrait]
    structs := [flagDecl, tagDecl, pointDecl].filter (fun d => !structs.any (·.name == d.name)) ++ structs
    enums := [kindDecl].filter (fun d => !enums.any (·.name == d.name)) ++ enums
    impls := [flagImpl, sizedFlag] ++ impls
    sig := { typeParams, params := [], ret := .owned u8 }
    fns := ("pair_get", pairGetSig) :: fns.map fun f => (f.1, f.2.1)
    bodies := ("pair_get", pairGetBody) :: fns.filterMap fun f => f.2.2.map (f.1, ·) }

/-- `let f = Flag::<a> { n: 3 }; rest` -/
def made (f : String) (a : Ty) (rest : S) : S := let_ f (flag a) (.struct (flag a) [("n", int 3 8 false)] []) rest

/-- `if b { 1 } else { 2 }` -/
def oneOrTwo (b : String) : S := .case (.copy (loc b)) "was" [("true", some [], ret 1), ("false", some [], ret 2)]

/-- `must(x, y) # proof; rest` -/
def must (x y proof : KTm) (rest : S) : S :=
  let_ "agreed" unit (.call { callee := .fn "must", indices := [x, y] } [] [.term proof] [] []) rest

def isOn (a : Ty) : RVal KTm KTy := .call { callee := .fn "is_on", types := [a] } [loc_ "f"] [] ["same"] []
def size (a : Ty) (x : String) : RVal KTm KTy :=
  .call { callee := .fn "size_of_any", types := [flag a], evidence := [.impl "sized_flag" [a] [] []] } [loc_ x] [] [] []

/-- A struct with a const parameter of the type `t`, which is refused. -/
def badType (name : String) (t : Ty) (structs : List StructDecl := []) (enums : List EnumDecl := []) :
    TraitCase × Option Int :=
  (case_ name (ret 0) "core.syntax.const.arg" (enums := enums)
    (structs := { name := "Bad", typeParams := [param "X" t], fields := [] } :: structs), none)

/-- `struct Bad { x: <t> }`, which is refused by `rule`. -/
def badArg (name rule : String) (t : Ty) : TraitCase × Option Int :=
  (case_ name (ret 0) rule (structs := [{ name := "Bad", fields := [("x", t)] }]), none)

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "a bool at a call" (made "f" (bool true) <| let_ "b" .bool (isOn (bool true)) <| oneOrTwo "b"), some 1),
  (case_ "a parameter passed on"
    (made "f" (bool false) <| let_ "b" .bool (call "pass_on" [bool false] [loc_ "f"]) <| oneOrTwo "b"), some 2),
  (case_ "an implementation for every value, in a shared body"
    (made "f" (bool true) <| made "g" (bool false) <| let_ "a" u8 (size (bool true) "f") <|
      let_ "b" u8 (size (bool false) "g") <| add "r" "a" "b" <| .ret (.copy (loc "r")) []), some 3),
  (case_ "a struct's value" (let_ "r" u8 (call "x_of" [at_ 7 9] []) <| .ret (.copy (loc "r")) []), some 7),
  (case_ "an array's value"
    (let_ "r" u8 (call "third" [value bytes3 (.array [byte 4, byte 5, byte 6])] []) <| .ret (.copy (loc "r")) []), some 6),
  (case_ "a repeated value"
    (let_ "r" u8 (call "third" [value bytes3 (.repeated (byte 8))] []) <| .ret (.copy (loc "r")) []), some 8),
  (case_ "a text's handle" (let_ "s" str (call "name" [named "north"] []) <| ret 5), some 5),
  (case_ "an enum's value" (let_ "t" (tag (value kind (.variant "Leaf" []))) (.struct (tag (value kind (.variant "Leaf" []))) [] []) <|
    let_ "u" unit (call "take_leaf" [] [.val (.move (loc "t"))]) <| ret 4), some 4),
  -- In proofs a parameter is its argument's value.
  (case_ "a value is known in a proof"
    (made "f" (bool true) <| let_ "b" .bool (isOn (bool true)) <|
      must (v "%0") (c "Bool.true") (v "same") <| ret 0), none),
  (case_ "a value is not another in a proof"
    (made "f" (bool true) <| let_ "b" .bool (isOn (bool true)) <|
      must (v "%0") (c "Bool.false") (v "same") <| ret 0) "core.check.call", none),
  (case_ "nothing is known of a parameter" (typeParams := onFlag)
    (must (v "ON") (c "Bool.true") (refl boolTy (c "Bool.true")) <| ret 0) "core.check.call", none),
  -- Two arguments are the same where they are one value.
  (case_ "a flag of another value"
    (made "f" (bool true) <| let_ "b" .bool (isOn (bool false)) <| ret 0) "core.check.call", none),
  (case_ "a tag of another variant"
    (let pair := tag (value kind (.variant "Pair" [byte 1, byte 2]))
     let_ "t" pair (.struct pair [] []) <|
      let_ "u" unit (call "take_leaf" [] [.val (.move (loc "t"))]) <| ret 0) "core.check.call", none),
  badArg "equal elements that are written out" "core.check.const.arg"
    (.named "Of3" [value bytes3 (.array [byte 1, byte 1, byte 1])] [] []) |> fun (t, r) =>
      ({ t with structs := { name := "Of3", typeParams := [param "A" bytes3], fields := [] } :: t.structs }, r),
  -- What stands for what.
  badArg "a value of another type" "core.check.const" (flag (value u8 (byte 1))),
  badArg "a value that is not of the type it names" "core.syntax.const.arg" (flag (value .bool (byte 1))),
  badArg "a number for a bool" "core.check.const" (flag (.const (.lit 1))),
  badArg "a type for a bool" "core.check.const" (flag u8),
  badArg "a parameter that is not in scope" "core.syntax.const.arg" (flag (var .bool "NONE")),
  badArg "a value where a type stands" "core.check.const" (bool true),
  badArg "a byte that does not fit" "core.syntax.const.arg"
    (.named "Of" [value u8 (byte 300)] [] []) |> fun (t, r) =>
      ({ t with structs := { name := "Of", typeParams := [param "A" u8], fields := [] } :: t.structs }, r),
  (case_ "a call with a value of another type"
    (let_ "r" u8 (call "x_of" [bool true] []) <| ret 0) "core.level.check", none),
  -- Which types a const parameter may have.
  badType "a pointer" (.ptr u8),
  badType "a text without a handle" .str,
  badType "a function pointer" (.fnPtr [] [] u8),
  badType "a proof" (.logical (.ty (c "True")) .plain),
  badType "a type parameter" T,
  badType "a struct with a pointer behind a handle" (.static (.named "Holds" [] [] []))
    (structs := [{ name := "Holds", fields := [("p", .ptr u8)], copy := true, plain := true }]),
  badType "a linear struct" (.named "Once" [] [] [])
    (structs := [{ name := "Once", fields := [("n", u8)], linear := true }]),
  -- `enum Kind { Leaf, Node(static Tag<Leaf>) }`, `struct Tag<const K: Kind>`
  (case_ "a type that leads back to its declaration" (ret 0) "core.syntax.const.arg"
    (enums := [{ kindDecl with variants := [("Leaf", []), ("Node", [.static (tag (value kind (.variant "Leaf" [])))])] }]), none)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"const values, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.ValueParamLitmus
