import Proverb.CoreSpec.KernelLitmus

/-!
# Letting a borrowing value go (trial 0.2 for RFC 0227)

Does a value whose `drop` reads what it borrowed need a change in the core?
These cases use only what the core has. A borrow's lifetime is a logical
parameter `k`, and `Alive<k>` is a permission that exists until the borrow ends.

```
struct Alive<k: Nat> { id: u8 }                  // stands for `Alive<'k>`
struct Guard<k: Nat> { id: u8 }                  // borrows for `'k`, and its drop reads it
impl<k: Nat> Drop for Guard<k> { type Needs = Alive<k>; type NeedsMut = (); type Gives = (); .. }
struct View<k: Nat> { id: u8 }                   // borrows for `'k`, and has no drop
struct Shelf<k: Nat> { id: u8 }                  // borrows for `'k`; its drop doesn't read it, as with `OnlyDrops`
impl<k: Nat> Drop for Shelf<k> { type Needs = (); type NeedsMut = (); type Gives = (); .. }
fn hold<T: ?Discard + Drop<Gives = ()>>(x: T, n: &T::Needs, m: &mut T::NeedsMut)   // lets `x` go
fn stop<k: Nat>(a: Alive<k>)                     // the borrow ends
```
-/
namespace Proverb.CoreSpec.Kernel.DropLifetimeLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

def nat : KTy := .ty (c "Nat")
def unitT : Ty := .tuple []
def at_ (n : String) (k : KTm) : Ty := .named n [] [k] []
def out (N : String) (U : Ty) : Ty := .assoc "Drop" N [U] [] []
def dropSig (ps : List TyParam) (g : List (String × KTy)) (self r w : Ty) : KernelLitmus.Sig :=
  { typeParams := ps, generic := g, params := [("self", .mut, self), ("r", .shr, r), ("w", .mut, w)]
    ret := .owned unitT, dropDef := true }
def dropTrait : TraitDecl :=
  let self : Ty := .param "Self"
  { name := "Drop", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)))
    assocs := ["Needs", "NeedsMut", "Gives"]
    members := [("drop", { dropSig [] [] self (out "Needs" self) (out "NeedsMut" self) with
      ret := .owned (out "Gives" self) })] }
def guardImpl : Impl :=
  { name := "drop_guard", indices := [("k", nat)], ty := at_ "Guard" (v "k"), trait := "Drop", witness := star
    assocTys := [("Needs", at_ "Alive" (v "k")), ("NeedsMut", unitT), ("Gives", unitT)]
    members := [("drop", "guard_drop")] }
def shelfImpl : Impl :=
  { name := "drop_shelf", indices := [("k", nat)], ty := at_ "Shelf" (v "k"), trait := "Drop", witness := star
    assocTys := [("Needs", unitT), ("NeedsMut", unitT), ("Gives", unitT)], members := [("drop", "shelf_drop")] }
def T : Ty := .param "T"
def bound : TyParam := { name := "T", maybeLinear := true, bounds := [{ trait := "Drop", bindings := [("Gives", unitT)] }] }

/-- `let g: () = f<ts; ks>(as); s` -/
def let_ (g f : String) (ts : List Ty) (es : List Ev) (ks : List KTm) (as : List (Arg KTm KTy)) (s : S) : S :=
  .var g unitT (.assign (loc g) (.call { callee := .fn f, types := ts, evidence := es, indices := ks } as [] [] []) s)

/-- `fn main<k: Nat, j: Nat>(x: X, a: Alive<k>, b: Alive<j>, m: &mut ())` -/
def main (X : Ty) (ps : List TyParam := []) : KernelLitmus.Sig :=
  { typeParams := ps, generic := [("k", nat), ("j", nat)]
    params := [("x", .val, X), ("a", .val, at_ "Alive" (v "k")), ("b", .val, at_ "Alive" (v "j")), ("m", .mut, unitT)]
    ret := .owned unitT }

def case_ (name : String) (sig : KernelLitmus.Sig) (body : S) (expect : String) : TraitCase :=
  let st (n : String) (plain := true) (drop : Option String := none) : StructDecl :=
    { name := n, indices := [("k", nat)], fields := [("id", u8)], plain, drop }
  let k : List (String × KTy) := [("k", nat)]
  { name, sig, body, expect, traits := [dropTrait]
    structs := [st "Alive", st "View", st "Guard" false (some "guard_drop"), st "Shelf" false (some "shelf_drop")]
    impls := [flagImpl, guardImpl, shelfImpl]
    fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)
      , ("guard_drop", dropSig [] k (at_ "Guard" (v "k")) (at_ "Alive" (v "k")) unitT)
      , ("shelf_drop", dropSig [] k (at_ "Shelf" (v "k")) unitT unitT)
      , ("stop", { generic := k, params := [("a", .val, at_ "Alive" (v "k"))], ret := .owned unitT })
      , ("hold", { typeParams := [bound], params := [("x", .val, T), ("n", .shr, out "Needs" T), ("m", .mut, out "NeedsMut" T)]
                   ret := .owned unitT })]
    bodies := [("pair_get", pairGetBody), ("guard_drop", retUnit []), ("shelf_drop", retUnit []), ("stop", retUnit [])
      , ("hold", .var "g" unitT (.assign (loc "g")
          (.call { callee := .member "Drop" [T] "drop", evidence := [.bound T 0 []] }
            [.val (.move (loc "x")), .shr (loc "n"), .mut (loc "m")] [] [] []) (retUnit [])))] }

def cases : List TraitCase :=
  let k := v "k"
  let j := v "j"
  let guard := at_ "Guard" k
  let view := at_ "View" k
  let shelf := at_ "Shelf" k
  let x : Arg KTm KTy := .val (.move (loc "x"))
  let m : Arg KTm KTy := .mut (loc "m")
  let stop (r : KTm) (a : String) (s : S) : S := let_ ("s" ++ a) "stop" [] [] [r] [.val (.move (loc a))] s
  let hold (a : String) (s : S) : S := let_ "h" "hold" [guard] [.impl "drop_guard" [] [k] []] [] [x, .shr (loc a), m] s
  let done := retUnit []
  [ case_ "a borrowing value goes while its borrow lasts" (main guard)
      (let_ "g" "guard_drop" [] [] [k] [x, .shr (loc "a"), m] done) "ok",
    case_ "and the borrow ends after it" (main guard)
      (let_ "g" "guard_drop" [] [] [k] [x, .shr (loc "a"), m] (stop k "a" done)) "ok",
    case_ "it goes with the permission of another borrow" (main guard)
      (let_ "g" "guard_drop" [] [] [k] [x, .shr (loc "b"), m] done) "core.check.call",
    case_ "it goes after its borrow has ended" (main guard)
      (stop k "a" (let_ "g" "guard_drop" [] [] [k] [x, .shr (loc "a"), m] done)) "core.check.call",
    case_ "it goes after another borrow has ended" (main guard)
      (stop j "b" (let_ "g" "guard_drop" [] [] [k] [x, .shr (loc "a"), m] done)) "ok",
    case_ "it goes as a value with nothing to do" (main guard) (ignoreBody guard) "core.ctx.drop",
    case_ "it is left at the return" (main guard) done "core.check.return",
    case_ "generic code lets it go" (main guard) (hold "a" done) "ok",
    case_ "generic code lets it go with the permission of another borrow" (main guard) (hold "b" done) "core.check.call",
    case_ "generic code lets it go after its borrow has ended" (main guard) (stop k "a" (hold "a" done)) "core.check.call",
    case_ "a value that borrows and has no drop is left after its borrow has ended" (main view)
      (stop k "a" done) "ok",
    case_ "a value whose drop does not read what it borrowed goes after the borrow has ended" (main shelf)
      (stop k "a" (ignoreBody shelf)) "ok" ]

def report (P : Program) : List String := cases.map fun t =>
  let (got, rule) := match (traitProgram P t).check with
    | .ok _ => ("ok", "ok")
    | .error e => (toString e, e.rule)
  s!"{if rule == t.expect then "as expected" else "NOT AS EXPECTED"}: {t.name}: {got}"

end Proverb.CoreSpec.Kernel.DropLifetimeLitmus
