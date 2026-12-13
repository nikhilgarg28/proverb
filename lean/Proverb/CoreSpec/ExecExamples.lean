import Proverb.CoreSpec.Examples
import Proverb.CoreSpec.Exec

/-!
# The executable checker on the proved examples

`CoreSpec.Exec` run on the programs of `CoreSpec.Examples`. Each verdict
here has a proof there: a derivation for an accepted program, a proof that
none exists for a rejected one. A rejected program must also be rejected by
the rule the planted mistake breaks.
-/
namespace Proverb.CoreSpec.Examples
open Proverb.CoreSpec

/-- The toy logic and declarations, decided. -/
def oracle : Oracle String LTy where
  hasType L t A := L.lookup t == some A || A == .prop "true"
  conv _ _ A B := A == B
  convTy _ _ T U := T == U
  implements _ _ := false
  copy
    | .bool | .int _ _ _ => true
    | _ => false
  plain
    | .bool | .int _ _ _ => true
    | _ => false
  droppable _ := false
  dependedOn _ _ := false
  destructible _ := true
  complete _ := true
  erasable _ := false
  root _ := false

/-- The rule that rejects, or `"ok"`. -/
def verdict (sig : FnSig String LTy) (body : Stmt String LTy) : String :=
  match checkFn toy decls oracle sig body with
  | .ok _ => "ok"
  | .error e => e.rule

/-! Seen to fail: with the linear-permission check at `return` removed from
`Exec`, the `leak` guard fails; with the missing-proof case of `apartFrom`
accepted, the `callBoth []` guard fails. -/

#guard verdict mainSig useOnce == "ok"
#guard verdict mainSig useTwice == "core.check.call"
#guard verdict mainSig leak == "core.check.return"
#guard verdict cellSig roundTrip == "ok"
#guard verdict cellSig packWithoutPut == "core.check.pack"
#guard verdict pairSig takeApart == "ok"
#guard verdict pairSig moveField == "core.check.move"
#guard verdict pickSig (callBoth ["pn"]) == "ok"
#guard verdict pickSig (callBoth []) == "core.check.apart"

/-! RFC 0075. Decomposition consumes a whole owned fixed array. The
fields are distinct even though their element types are identical. -/
private def cells (n : Nat) : FnSig String LTy :=
  { params := [("p", .val, .array cell (.lit n))], ret := .owned cell }

private def consumeCells (i j : Nat) : Stmt String LTy :=
  .destruct (.loc "p") (.var "t" .bool (.assign (.loc "t")
    (.call { callee := .fn "sink" } [.val (.move (.field (.loc "p") (toString i)))] [] [] [])
    (.endE "t" (.ret (.move (.field (.loc "p") (toString j))) []))))

#guard verdict (cells 2) (consumeCells 1 0) == "ok"
#guard verdict (cells 2) (consumeCells 0 1) == "ok"
#guard verdict (cells 2) (consumeCells 1 1) != "ok"
#guard verdict (cells 2) (consumeCells 0 2) != "ok"
#guard verdict (cells 3) (consumeCells 0 1) == "core.check.return"
#guard verdict { (cells 2) with params := [("p", .mut, .array cell (.lit 2))] }
  (consumeCells 0 1) == "core.check.destruct"

end Proverb.CoreSpec.Examples
