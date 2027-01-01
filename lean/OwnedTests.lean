import Reference.Owned
import Proverb.CoreSpec.Exact

open Reference Proverb.CoreSpec Proverb.CoreSpec.Kernel Reference.Owned

namespace OwnedTests

def guardTy : Ty := .named "Guard" [] [] []
def ticketTy : Ty := .named "Ticket" [] [] []
def unitTy : Ty := .tuple []
def done : Owned.Body := .ret (.const .unit) []

def dropAt (x : String) (k : Owned.Body) : Owned.Body :=
  .var "u" unitTy (.assign (.loc "u") (.call {callee := .fn "drop", types := [guardTy]}
    [.val (.move (.loc x))] [] [] []) (.endE "u" k))

def start (t : Ty) (k : Owned.Body) : Owned.Body :=
  .var "x" t (.assign (.loc "x") (.struct t [] []) k)

def transfer (k : Owned.Body) : Owned.Body :=
  .var "y" guardTy (.assign (.loc "y") (.use (.move (.loc "x"))) k)

def retCopy (x : String) : Owned.Body := .ret (.copy (.loc x)) []

def failures : List (Fault × Owned.Body) :=
  [(.readMoved, start guardTy (transfer (retCopy "x"))),
   (.readDropped, start guardTy (dropAt "x" (retCopy "x"))),
   (.dropMoved, start guardTy (transfer (dropAt "x" done))),
   (.doubleDrop, start guardTy (dropAt "x" (dropAt "x" done))),
   (.lostLinear ⟨0,.linear⟩, start ticketTy done),
   (.missingDrop ⟨0,.drop⟩, start guardTy done),
   (.duplicateOwner ⟨0,.drop⟩, start guardTy (retCopy "x")),
   (.emptyRead, .var "x" .bool (retCopy "x")),
   (.badProjection, start guardTy (.ret (.copy (.field (.loc "x") "absent")) [])),
   (.freedStorage, .var "x" .bool (.endE "x" (retCopy "x"))),
   (.badTag, .var "x" .bool (.assign (.loc "x") (.use (.const (.bool true)))
     (.casePlace false (.loc "x") "h" [("false",done)])))]

def base (env : Lean.Environment) : Program :=
  Exact.withExactTypes {
    env := env
    structs := [{name := "Guard",fields := [],drop := some "destroy"},
                {name := "Ticket",fields := [],linear := true}]
    fns := [("drop",{typeParams := [{name := "T"}],params := [("x",.val,.param "T")],
                     ret := .owned unitTy,intrinsic := some .drop}),
            ("destroy",{params := [("self",.mut,guardTy)],ret := .owned unitTy,dropDef := true})]
    bodies := [("destroy", done)]}

end OwnedTests

def main : IO Unit := do
  let p := OwnedTests.base (← Proverb.ProofKernel.initial)
  for (want,b) in OwnedTests.failures do
    match Owned.run p {pc := .exec b} 100 with
    | .ok (.stuck f) =>
      unless f.fault == want do throw (IO.userError s!"expected {repr want}, got {repr f}")
    | .error g => throw (IO.userError s!"gap at {repr want}: {g.form}")
    | _ => throw (IO.userError s!"missed {repr want}")
  IO.println s!"{OwnedTests.failures.length} distinct ownership faults detected"
