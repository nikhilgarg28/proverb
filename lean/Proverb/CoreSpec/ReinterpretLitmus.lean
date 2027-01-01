import Proverb.CoreSpec.StaticMutLitmus
import Proverb.CoreSpec.PartsContract
import Proverb.CoreSpec.CellLitmus

/-!
# A value read as another type (`reprchange.image`, `reprchange.parts`)

```
fn change<A, B>(x: A, y: Snap<B>) -> B needs(@(reinterprets<A, B>(snap!(x), y)));

fn main(x: Local, y: Snap<Wire>) -> Wire
    needs(k: @(snap!(x).k === y.k), a: @(snap!(x).a === y.a))
{
    change(x, y) # (image_intro(k, a))
}
```

The compiler offers `#image.intro`, which turns proofs about the fields into
the relation. Each program gives it proofs of the caller. A program is
refused where the two types have no common image, or where a proof is about
other values.
-/
namespace Proverb.CoreSpec.Kernel.ReinterpretLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

def u8 : Ty := .int 8 false false
def u32 : Ty := .int 32 false false
def named (n : String) : Ty := .named n [] [] []

def rel : String := "foundation::mem::reinterprets"

/-- The relation of the library, with nothing known about it. -/
def relation (P : Program) : List ProofKernel.Definition :=
  (PartsContract.signature (if P.maxSize < 2 ^ 32 then 32 else 64)).filterMap fun (name, t, _) =>
    if name != rel then none else
      let rec always : ProofKernel.Term → ProofKernel.Term
        | .pi d r => .lam d (always r)
        | _ => .constant "True" []
      some { name, type := t, value := always t, opaqueBody := true }

/-- `#[repr(C)] struct name { fields }`. -/
def record (name : String) (fields : List (String × Ty)) (home : Option String := none) : StructDecl :=
  { name, fixedLayout := true, plain := true, fields, «sealed» := home }

/-- A field of this type has to be released once. -/
def ticket : StructDecl := { name := "Ticket", fields := [("id", u32)], linear := true, phantom := false }
/-- A duty without bytes. -/
def duty : StructDecl := { name := "Duty", fields := [], linear := true, phantom := true }

/-- A cell's content whose layout is known to all, as with `#[repr(C)]`. -/
def cell : StructDecl := { CellLitmus.contentDecl with fixedLayout := true }
def content : Ty → Ty := CellLitmus.content

/-- The relation at the type parameters, each exact type as the variable
that a call replaces. -/
def parameters (P : Program) : KTm :=
  let short : KTm → KTm
    | .lam _ (.app (.var x) (.bound 0)) => .var x
    | t => t
  match MatchParts.call (MatchParts.relation P rel (.param "A") (.param "B") [v "x", v "y"]) [] with
  | some (_, args) => apps (c rel) (args.map short)
  | none => c "False"

def changeSig (P : Program) (mode : Mode) (ret : Ty) : KernelLitmus.Sig :=
  { typeParams := [{ name := "A", maybeLinear := true }, { name := "B", maybeLinear := true }]
    generic := [("y", .ty (image P (.param "B")))]
    params := [("x", mode, .param "A")], ret := .owned ret
    needs := [{ name := "h", ty := .ty (parameters P) }] }

/-- What the caller knows: a type, and the two sides that are equal. -/
abbrev Known := List (String × Ty × KTm × KTm)

def both (P : Program) : Known → KTm × KTm
  | [] => (c "True", c "True.intro")
  | [(n, t, a, b)] => (eq (image P t) a b, v n)
  | (n, t, a, b) :: rest =>
    let (q, h) := both P rest
    let p := eq (image P t) a b
    (apps (c "And") [p, q], apps (c "And.intro") [p, q, v n, h])

def at_ (x f : String) : KTm := .field (v x) f
def same (n : String) (t : Ty) (f : String := n) (g : String := f) : String × Ty × KTm × KTm :=
  (n, t, at_ "x" f, at_ "y" g)

/-- `main` changes `x: A` to `y: Snap<B>` with the known equations in order. -/
def case_ (base : Program) (name : String) (structs : List StructDecl) (A B : Ty) (known : Known)
    (expect : String) (lent : Bool := false) : TraitCase :=
  let structs := [ticket, duty] ++ structs
  let P := { base with structs := base.structs ++ structs }.withSnapshots
  let proof := apps (v "#image.intro") [(both P known).2]
  let call (f : String) (arg : Arg KTm KTy) : RVal KTm KTy :=
    .call { callee := .fn f, types := [A, B], indices := [v "y"] } [arg] [.term proof] [] []
  { name, expect, structs
    definitions := relation P
    fns := [("pair_get", pairGetSig), ("change", changeSig P .val (.param "B")),
      ("seen", changeSig P .shr .bool)]
    sig := { generic := [("y", .ty (image P B))]
             params := [("x", if lent then .shr else .val, A)]
             needs := known.map fun (n, t, a, b) => { name := n, ty := .ty (eq (image P t) a b) }
             ret := .owned (if lent then .bool else B) }
    body := if lent then .var "r" .bool (.assign (loc "r") (call "seen" (.shr (loc "x")))
        (.ret (.copy (loc "r")) []))
      else .var "r" B (.assign (loc "r") (call "change" (.val (.move (loc "x"))))
        (.ret (.move (loc "r")) [])) }

def cases (P : Program) : List TraitCase :=
  let fields := [("k", u8), ("a", u32)]
  let two := [record "Local" fields, record "Wire" fields]
  let (l, w) := (named "Local", named "Wire")
  let known := [same "k" u8, same "a" u32]
  let refused := "core.check.call"
  let T := named "Ticket"
  let D := named "Duty"
  let tickets (n : Nat) := (List.range n).map fun i => (s!"t{i}", T)
  [ case_ P "a record as another with the same fields" two l w known "ok",
    case_ P "a borrowed record as another with the same fields" two l w known "ok" (lent := true),
    case_ P "a record of another module" [record "Local" fields, record "Wire" fields (some "std")] l w known refused,
    case_ P "a proof about another field" [record "Local" [("a", u32), ("b", u32)], record "Wire" [("a", u32), ("b", u32)]]
      l w [same "a" u32, same "b" u32 "a" "b"] refused,
    case_ P "fields in another order" [record "Local" fields, record "Wire" fields.reverse] l w known refused,
    case_ P "data that ends in a gap" [record "Local" [("k", u8), ("g", u8), ("a", u32)], record "Wire" fields]
      l w known "ok",
    case_ P "data read from a gap" [record "Local" fields, record "Wire" [("k", u8), ("g", u8), ("a", u32)]]
      l w known refused,
    case_ P "a duty that stays" [record "Local" [("t", T), ("a", u32)], record "Wire" [("t", T), ("a", u32)]]
      l w [same "t" T, same "a" u32] "ok",
    case_ P "a duty that is dropped" [record "Local" [("a", u32), ("t", T)], record "Wire" [("a", u32), ("b", u32)]]
      l w [same "a" u32] refused,
    case_ P "a duty that is made up" [record "Local" [("a", u32), ("b", u32)], record "Wire" [("a", u32), ("t", T)]]
      l w [same "a" u32] refused,
    case_ P "two duties that change places" [record "Local" (tickets 2), record "Wire" (tickets 2)]
      l w [same "t0" T "t0" "t1", same "t1" T "t1" "t0"] refused,
    case_ P "a duty without bytes that is dropped" [record "Local" [("a", u32), ("d", D)], record "Wire" [("a", u32)]]
      l w [same "a" u32] refused,
    case_ P "a duty without bytes that is doubled"
      [record "Local" [("a", u32), ("d", D)], record "Wire" [("a", u32), ("d", D), ("e", D)]]
      l w [same "a" u32, same "d" D] refused,
    case_ P "a cell that stays behind a shared borrow"
      [cell, record "Local" [("c", content u32), ("a", u32)], record "Wire" [("c", content u32), ("a", u32)]]
      l w [same "c" (content u32), same "a" u32] "ok" (lent := true),
    case_ P "a cell read as data"
      [cell, record "Local" [("c", content u32), ("a", u32)], record "Wire" [("c", u32), ("a", u32)]]
      l w [same "a" u32] refused (lent := true),
    -- `main` may open both, and neither has a field that could differ
    case_ P "a cell read as a cell of another type" [cell] (content u32) (content (.int 32 true false)) [] refused,
    case_ P "a cell read as a cell of another type behind a shared borrow" [cell]
      (content u32) (content (.int 32 true false)) [] refused (lent := true) ]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  (cases P).map fun t => (s!"reinterpretation, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.ReinterpretLitmus
