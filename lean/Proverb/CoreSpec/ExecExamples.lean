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
    | .bool | .int _ _ => true
    | _ => false
  plain
    | .bool | .int _ _ => true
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
  | .error e => (e.splitOn ":").head!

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

end Proverb.CoreSpec.Examples
