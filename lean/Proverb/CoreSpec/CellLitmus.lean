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

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun t => (s!"cells, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.CellLitmus
