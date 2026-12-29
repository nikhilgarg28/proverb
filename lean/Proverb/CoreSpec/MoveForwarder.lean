import Proverb.CoreSpec.Run

/-! A post-check optimization for calls into an immutable library.
Only the complete runtime body determines whether erasure can use the
same lowering as the inner move. No declaration name is distinguished.
Standalone Core erasure has no prebuilt prefix and keeps every call. -/
namespace Proverb.CoreSpec.Erase.MoveForwarder
open Proverb.CoreSpec.Kernel

/-- Binding a checked snapshot or a local proof does not consume,
borrow or create a runtime operand. Other statements stay visible. -/
def strip : Stmt KTm KTy → Stmt KTm KTy
  | .letE _ _ _ rest => strip rest
  | s => s

/-- A forwarding body has exactly one runtime operand, one direct call
and one returned temporary. Logical arguments have already checked.
The type parameters must occur in the original order. -/
def inner (s : FnSig KTm KTy) (body : Stmt KTm KTy) : Option String := do
  guard (!s.cAbi && !s.dropDef && !s.erased && s.intrinsic.isNone)
  let [a,b] := s.typeParams | none
  let [(param,.val,.param src)] := s.params | none
  let .owned (.param dst) := s.ret | none
  guard (a.name == src && b.name == dst)
  let .var tmp (.param t) rest := strip body | none
  let .assign (.loc lhs) (.call f [.val (.move (.loc x))] _ _ []) ret := strip rest | none
  let .ret (.move (.loc rhs)) _ := strip ret | none
  guard (tmp == lhs && tmp == rhs && tmp != param && x == param && t == dst)
  let .fn g := f.callee | none
  let [.param u,.param v] := f.types | none
  -- move_image has one logical selector. The original entry has none.
  -- Neither contributes a runtime operand or changes the two types.
  guard (u == src && v == dst && f.evidence.isEmpty && f.indices.length ≤ 1)
  return g

def folds (library : String → Option Intrinsic) (s : FnSig KTm KTy) (b : Stmt KTm KTy) : Bool :=
  (inner s b).any fun g => library g == some (.mem .coerce)

theorem called_move (library : String → Option Intrinsic) (s : FnSig KTm KTy)
    (body : Stmt KTm KTy) (ok : folds library s body = true) :
    ∃ g, inner s body = some g ∧ library g = some (.mem .coerce) := by
  unfold folds at ok
  cases h : inner s body with
  | none => simp [h] at ok
  | some g =>
    refine ⟨g, rfl, ?_⟩
    simp [h] at ok
    exact ok

private def testSig : FnSig KTm KTy :=
  { typeParams := [{name := "X"},{name := "Y"}], params := [("a", .val, .param "X")],
    ret := .owned (.param "Y") }
private def body (first result : String) (indices : List KTm := []) : Stmt KTm KTy :=
  .var "r" (.param "Y") (.assign (.loc "r")
    (.call {callee := .fn "g", types := [.param first,.param "Y"], indices}
      [.val (.move (.loc "a"))] [] [] [])
    (.ret (.move (.loc result)) []))
private def primitive : String → Option Intrinsic := fun _ => some (.mem .coerce)
#guard folds primitive testSig (body "X" "r")
#guard folds primitive testSig (body "X" "r" [.var "post"])
#guard !folds primitive testSig (body "X" "r" [.var "post",.var "extra"])
#guard folds primitive testSig (.letE "a0" (.ty (c "Nat")) (.nat 0) (body "X" "r"))
#guard !folds primitive testSig (.letE "a0" (.ty (c "Nat")) (.nat 0) (body "X" "a"))
#guard !folds primitive testSig (body "X" "a")
#guard !folds primitive testSig (body "Y" "r")
#guard !folds primitive testSig (.var "extra" .bool (body "X" "r"))
#guard !folds (fun _ => none) testSig (body "X" "r")
end Proverb.CoreSpec.Erase.MoveForwarder
