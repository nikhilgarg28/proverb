/-
Core programs for trait values (RFC 0012, chapter 23): the existential type
`exist`, its introduction `existIntro` and its by-value elimination
`existOpen`. Each rejected program names the part of the message its rule
gives, so a rejection for another reason does not pass.

Layout (`gen.any.layout`), `Prebuilt` witnesses (`gen.any.prebuilt`) and keys
(`gen.any.keys`) are source rules checked by elaboration; the core does not
see them. Shared and exclusive destructures are not in this slice.
-/
import Proverb.Litmus

namespace Proverb.TraitValueLitmus
open Litmus

def showTrait : TraitDecl := {
  name := "Show"
  members := [{definition := {
    name := "show",params := [{name := "self",mode := .shr,ty := .param "Self"}],ret := u32}}] }

def showU32 : ImplDecl := {
  name := "show-u32",application := {name := "Show",receiver := u32}
  members := [{definition := {
    name := "show",params := [{name := "value",mode := .shr,ty := u32}],ret := u32
    body := some (.ret (cp "value") [])}}] }

def point : StructDecl := {name := "Point",fields := [("x",u32)],plain := true}
/-- declared `!Discard` -/
def ticket : StructDecl := {name := "Ticket",fields := [("x",u32)],linear := true}

def showField (impl : String) (ty : String) : ImplDecl := {
  name := impl,application := {name := "Show",receiver := .named ty}
  members := [{definition := {
    name := "show",params := [{name := "value",mode := .shr,ty := .named ty}],ret := u32
    body := some (.seq (letv "x" u32 (.use (.copy (.field "value" "x")))) (.ret (mv "x") []))}}] }

/-- `Any<|S: Show| S>` -/
def anyShow : Ty := .exist [{name := "S"}] [("Show",.param "S",[])] (.param "S")
/-- `Any<|S: Show + ?Discard| S>` -/
def anyShowLinear : Ty := .exist [{name := "S",discard := false}] [("Show",.param "S",[])] (.param "S")

def showOf (t : Ty) (x : String) (into : String) : Stmt :=
  letv into u32 (.instance (.member {name := "Show",receiver := t} "show" [] []) [.shr (.loc x)] [] [])

def base (fns : List FnDecl) (extra : List GenericFnDecl := []) : Program := {
  traits := [showTrait],impls := [showU32,showField "show-point" "Point",showField "show-ticket" "Ticket"]
  structs := [point,ticket],genericFns := extra,fns }

def mainU32 (body : Stmt) : FnDecl := {name := "main",ret := u32,body := some body}

/-- Build, take apart, call the bound's method on the hidden type. -/
def openAndShow : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 42)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    showOf (.param "T") "x" "r",
    .drop (.loc "x"), .end_ "x",
    .ret (mv "r") []])])]

/-- One type, two hidden types, one function that does not know which. -/
def heterogeneous : Program := base [
  {name := "show_any",params := [{name := "d",mode := .val,ty := anyShow}],ret := u32
   body := some (.existOpen anyShow ["T"] "x" (mv "d") (blk [
     showOf (.param "T") "x" "r",
     .drop (.loc "x"), .end_ "x",
     .ret (mv "r") []]))},
  mainU32 (blk [
    letv "a" anyShow (.existIntro anyShow [u32] (.nat 42)),
    letv "p" (.named "Point") (.struct "Point" [("x",.nat 7)]),
    letv "b" anyShow (.existIntro anyShow [.named "Point"] (mv "p")),
    letv "first" u32 (.call "show_any" [.val (mv "a")] [] []),
    letv "second" u32 (.call "show_any" [.val (mv "b")] [] []),
    .ret (mv "second") []])]

def showGeneric : GenericFnDecl := {
  parameters := [{name := "U"}]
  bounds := [{name := "Show",receiver := .param "U"}]
  definition := {
    name := "show_generic",params := [{name := "v",mode := .shr,ty := .param "U"}],ret := u32
    body := some (.seq (showOf (.param "U") "v" "r") (.ret (mv "r") []))} }

/-- A generic function called with the hidden type (gen.any.compile). -/
def genericUnderOpen : Program := base (extra := [showGeneric]) [mainU32 (blk [
  letv "p" (.named "Point") (.struct "Point" [("x",.nat 9)]),
  letv "d" anyShow (.existIntro anyShow [.named "Point"] (mv "p")),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    letv "r" u32 (.instance (.function "show_generic" [.param "T"] []) [.shr (.loc "x")] [] []),
    .drop (.loc "x"), .end_ "x",
    .ret (mv "r") []])])]

/-- Hiding a destructured type again gives a value of the outer type, which
may leave the block (gen.any.construct with an exact destructured witness). -/
def rehide : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 42)),
  .var "again" anyShow,
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    .assign (.loc "again") (.existIntro anyShow [.param "T"] (mv "x")),
    .end_ "x"]),
  .existOpen anyShow ["V"] "y" (mv "again") (blk [
    showOf (.param "V") "y" "r",
    .drop (.loc "y"), .end_ "y",
    .ret (mv "r") []])])]

/-- A trait value whose bound is `Discard` may be dropped (gen.any.class). -/
def discardDropped : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .drop (.loc "d"), .end_ "d",
  .ret (.nat 3) []])]

def missingImpl : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [.bool] (.bool true)),
  .ret (.nat 0) []])]

def wrongContent : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.bool true)),
  .ret (.nat 0) []])]

def wrongWitnessCount : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32,u32] (.nat 1)),
  .ret (.nat 0) []])]

def linearIntoDiscard : Program := base [mainU32 (blk [
  letv "t" (.named "Ticket") (.struct "Ticket" [("x",.nat 5)]),
  letv "d" anyShow (.existIntro anyShow [.named "Ticket"] (mv "t")),
  .ret (.nat 0) []])]

/-- The content outlives the block. -/
def contentEscapes : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 42)),
  .existOpen anyShow ["T"] "x" (mv "d") .skip,
  .ret (.nat 0) []])]

/-- A local of the hidden type declared in the block outlives it. -/
def localEscapes : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 42)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    .var "copy" (.param "T"),
    .drop (.loc "x"), .end_ "x"]),
  .ret (.nat 0) []])]

/-- The hidden value leaves the block through a `break`. -/
def escapesThroughBreak : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 42)),
  .loop "l" (.existOpen anyShow ["T"] "x" (mv "d") (.brk "l")),
  .ret (.nat 0) []])]

def sameGeneric : GenericFnDecl := {
  parameters := [{name := "U"}]
  definition := {
    name := "same",params := [{name := "a",mode := .shr,ty := .param "U"},{name := "b",mode := .shr,ty := .param "U"}]
    body := some retU} }

/-- Two destructures introduce two types, even of equal witnesses. -/
def twoDestructuresDiffer : Program := base (extra := [sameGeneric]) [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  letv "e" anyShow (.existIntro anyShow [u32] (.nat 2)),
  .existOpen anyShow ["A"] "a" (mv "d") (.existOpen anyShow ["B"] "b" (mv "e") (blk [
    letv "u" .unit (.instance (.function "same" [.param "A"] []) [.shr (.loc "a"),.shr (.loc "b")] [] []),
    .drop (.loc "a"), .end_ "a",.drop (.loc "b"), .end_ "b",
    .ret (.nat 0) []]))])]

/-- A name already in scope as a type is not reused. -/
def nameInScope : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  letv "e" anyShow (.existIntro anyShow [u32] (.nat 2)),
  .existOpen anyShow ["T"] "a" (mv "d") (.existOpen anyShow ["T"] "b" (mv "e") (blk [
    .drop (.loc "a"), .end_ "a",.drop (.loc "b"), .end_ "b",
    .ret (.nat 0) []]))])]

def binderCount : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpen anyShow ["T","U"] "a" (mv "d") (blk [.drop (.loc "a"), .end_ "a",.ret (.nat 0) []])])]

/-- The hidden type has only what its bound gives. -/
def notTheWitness : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    letv "n" u32 (.use (mv "x")),
    .ret (mv "n") []])])]

/-- The declared type of a destructure is the value's type. -/
def declaredMismatch : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpen anyShowLinear ["T"] "x" (mv "d") (blk [.drop (.loc "x"), .end_ "x",.ret (.nat 0) []])])]

/-- A hidden type that may be linear cannot be dropped. -/
def linearEnded : Program := base [mainU32 (blk [
  letv "d" anyShowLinear (.existIntro anyShowLinear [u32] (.nat 1)),
  .existOpen anyShowLinear ["T"] "x" (mv "d") (blk [.drop (.loc "x"), .end_ "x",.ret (.nat 0) []])])]

/-- A trait value whose bound may be linear is itself linear (gen.any.class). -/
def linearValueDropped : Program := base [mainU32 (blk [
  letv "d" anyShowLinear (.existIntro anyShowLinear [u32] (.nat 1)),
  .drop (.loc "d"), .end_ "d",
  .ret (.nat 0) []])]

/-- A bound that does not hold on a type given by a destructure. -/
def unboundTrait : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    .var "e" (.exist [{name := "S"}] [("Missing",.param "S",[])] (.param "S")),
    .drop (.loc "x"), .end_ "x",
    .ret (.nat 0) []])])]

def pick : GenericFnDecl := {
  parameters := [{name := "U"}]
  definition := {
    name := "pick",params := [{name := "v",mode := .val,ty := u32}],ret := u32
    body := some (.ret (mv "v") [])} }

def pickPtr : Ty := .fnPtr [(.val, u32)] u32

/-- The address of a generic function at a closed type, taken inside a
destructure. -/
def addressClosed : Program := base (extra := [pick]) [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 5)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    letv "f" pickPtr (.use (.fnInstance (.function "pick" [u32] []))),
    .end_ "f",
    .drop (.loc "x"), .end_ "x",
    .ret (.nat 5) []])])]

/-- The address of a generic function at a destructured type
(gen.any.fn-address). -/
def addressHidden : Program := base (extra := [pick]) [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 5)),
  .existOpen anyShow ["T"] "x" (mv "d") (blk [
    letv "f" pickPtr (.use (.fnInstance (.function "pick" [.param "T"] []))),
    .end_ "f",
    .drop (.loc "x"), .end_ "x",
    .ret (.nat 5) []])])]

/-- Take a trait value apart by `&`, call the bound's method, and use the
trait value again afterwards. -/
def sharedOpen : Program := base [mainU32 (blk [
  letv "p" (.named "Point") (.struct "Point" [("x",.nat 11)]),
  letv "d" anyShow (.existIntro anyShow [.named "Point"] (mv "p")),
  .var "r" u32,
  .existOpenAt anyShow ["T"] "x" .shr (.loc "d") (blk [
    .assign (.loc "r") (.instance (.member {name := "Show",receiver := .param "T"} "show" [] [])
      [.shr (.loc "x")] [] []),
    .release "x"]),
  .existOpen anyShow ["V"] "y" (mv "d") (blk [
    showOf (.param "V") "y" "s",
    .drop (.loc "y"), .end_ "y",
    letv "t" u32 (.prim "add" (mv "r") (mv "s")),
    .ret (mv "t") []])])]

/-- Take a trait value apart by `&mut`; it is whole again after the release. -/
def exclusiveOpen : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 20)),
  .var "r" u32,
  .existOpenAt anyShow ["T"] "x" .mut (.loc "d") (blk [
    .assign (.loc "r") (.instance (.member {name := "Show",receiver := .param "T"} "show" [] [])
      [.shr (.loc "x")] [] []),
    .release "x"]),
  .existOpen anyShow ["V"] "y" (mv "d") (blk [
    showOf (.param "V") "y" "s",
    .drop (.loc "y"), .end_ "y",
    letv "t" u32 (.prim "add" (mv "r") (mv "s")),
    .ret (mv "t") []])])]

/-- The hold outlives its destructure. -/
def holdEscapes : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpenAt anyShow ["T"] "x" .shr (.loc "d") .skip,
  .ret (.nat 0) []])]

/-- A shared destructure does not give a place to write. -/
def writeThroughShared : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpenAt anyShow ["T"] "x" .shr (.loc "d") (blk [
    .drop (.loc "x"),
    .release "x"]),
  .ret (.nat 0) []])]

/-- An exclusive destructure of a place already held by `&`. -/
def exclusiveWhileShared : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .hold "h" .shr (.loc "d"),
  .existOpenAt anyShow ["T"] "x" .mut (.loc "d") (blk [.release "x"]),
  .release "h",
  .ret (.nat 0) []])]

/-- A destructure of a place by value is written `existOpen`. -/
def placeByValue : Program := base [mainU32 (blk [
  letv "d" anyShow (.existIntro anyShow [u32] (.nat 1)),
  .existOpenAt anyShow ["T"] "x" .val (.loc "d") (blk [.release "x"]),
  .ret (.nat 0) []])]

/-- (name, rule, program, expected result or the part of the rejection) -/
def cases : List (String × String × Program × Bool × String) := [
  ("a trait value is built, taken apart, and its bound's method called", "gen.any.destructure", openAndShow, true, "42"),
  ("two hidden types share one trait value type", "gen.any.type", heterogeneous, true, "7"),
  ("generic code is called with a destructured type", "gen.any.compile", genericUnderOpen, true, "9"),
  ("a destructured type is hidden again and leaves the block", "gen.any.construct", rehide, true, "42"),
  ("a trait value with a Discard bound is dropped", "gen.any.class", discardDropped, true, "3"),
  ("a witness without an implementation of the bound", "gen.any.construct", missingImpl, false, "Show"),
  ("content of the wrong type", "gen.any.construct", wrongContent, false, "body's type"),
  ("one witness too many", "gen.any.construct", wrongWitnessCount, false, "one witness for each binder"),
  ("a linear witness for a Discard binder", "gen.any.construct", linearIntoDiscard, false, "Discard is required"),
  ("the content outlives the destructure", "gen.any.scope", contentEscapes, false, "gen.any.scope"),
  ("a local of the hidden type outlives the destructure", "gen.any.scope", localEscapes, false, "gen.any.scope"),
  ("the content leaves through a break", "gen.any.scope", escapesThroughBreak, false, "gen.any.scope"),
  ("two destructures introduce different types", "gen.any.destructure.fresh", twoDestructuresDiffer, false, "wrong type"),
  ("a destructure reuses a type name in scope", "gen.any.destructure.fresh", nameInScope, false, "already a type in scope"),
  ("a destructure names the wrong number of types", "gen.any.destructure", binderCount, false, "one type for each binder"),
  ("a destructure declares another trait value type", "gen.any.destructure", declaredMismatch, false, "declared trait value type"),
  ("a destructured type is not its witness", "gen.any.destructure", notTheWitness, false, "wrong type"),
  ("a hidden type that may be linear is not dropped", "gen.any.class", linearEnded, false, "Discard evidence"),
  ("a trait value with a possibly linear hidden type is not dropped", "gen.any.class", linearValueDropped, false, "Discard evidence"),
  ("a trait value type whose bound is not a trait", "gen.any.type", unboundTrait, false, "Missing"),
  ("a function address at a closed type inside a destructure", "gen.any.fn-address", addressClosed, true, "5"),
  ("a function address at a destructured type", "gen.any.fn-address", addressHidden, false, "gen.any.fn-address"),
  ("a trait value is taken apart by & and used again", "gen.any.destructure", sharedOpen, true, "22"),
  ("a trait value is taken apart by &mut and used again", "gen.any.destructure", exclusiveOpen, true, "40"),
  ("a hold of the content outlives its destructure", "gen.any.scope", holdEscapes, false, "gen.any.scope"),
  ("the content held by & is dropped", "gen.any.destructure", writeThroughShared, false, "through a shared borrow"),
  ("a destructure by &mut of a place held by &", "gen.any.destructure", exclusiveWhileShared, false, "held"),
  ("a destructure of a place by value", "gen.any.destructure", placeByValue, false, "by & or &mut")]

def tests : List Test := cases.map fun (name, rule, prog, accept, detail) =>
  {name, rule, accept, prog, run := if accept then some (.returned detail) else none}

/-- Each rejection gives the reason its rule names. -/
def reasonsAgree : List String :=
  cases.filterMap fun (name, _, prog, accept, detail) =>
    if accept then none else
    match checkProgram prog with
    | .ok _ => some s!"{name}: accepted"
    | .error e => if (e.splitOn detail).length > 1 then none else some s!"{name}: {e}"

end Proverb.TraitValueLitmus
