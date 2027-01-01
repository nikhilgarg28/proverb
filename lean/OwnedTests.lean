import Reference.Owned
import Proverb.CoreSpec.Shares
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
   (.absurdReached, .absurd (.var "impossible")),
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

def boxTy : Ty := .named "Box" [] [] []

def nested (p : Program) (cleanup : Owned.Body) : Program :=
  {p with
    structs := {name := "Box", fields := [("child",guardTy)], drop := some "outer"}::p.structs
    fns := ("outer",{params := [("self",.mut,boxTy)],ret := .owned unitTy,dropDef := true})::p.fns
    bodies := ("outer",cleanup)::p.bodies}

def dropBox : Owned.Body :=
  start guardTy (.var "b" boxTy (.assign (.loc "b")
    (.struct boxTy [("child",.move (.loc "x"))] [])
    (.var "u" unitTy (.assign (.loc "u") (.call {callee := .fn "drop", types := [boxTy]}
      [.val (.move (.loc "b"))] [] [] []) done))))

def cleanupChild : Owned.Body :=
  .unpack (.loc "self") (.var "u" unitTy (.assign (.loc "u")
    (.call {callee := .fn "drop", types := [guardTy]}
      [.val (.move (.field (.loc "self") "child"))] [] [] []) done))

def checkNested (p : Program) : IO Unit := do
  let initial : Machine := {pc := .exec dropBox}
  let .ok (.returned _ events) := Owned.run (nested p cleanupChild) initial 100
    | throw (IO.userError "nested drop failed")
  let drops := events.filterMap fun | .drop _ n _ => some n | _ => none
  unless drops == ["Box","Guard"] do throw (IO.userError "nested drop order")
  let .ok (.stuck ⟨_,.missingDrop _⟩) := Owned.run (nested p done) initial 100
    | throw (IO.userError "machine supplied the missing child cleanup")

def checkAbort (p : Program) : IO Unit := do
  let b : Owned.Body := .var "ab" Shares.abortTy (Shares.abortCall "ab")
  let q := {p with structs := Shares.abortDecl::p.structs
                   fns := [("abort",Shares.abortSig),
                     ("entry",{ret := .owned .never})] ++ p.fns
                   bodies := ("entry",b)::p.bodies}
  let .ok .aborted := Owned.run q {pc := .exec b} 100 | throw (IO.userError "expected abort")
  let .aborted := Run.run q "entry" | throw (IO.userError "Run did not abort")

def loanCases : List (Fault × List Mode × Owned.Body) :=
  [(.moveBorrowed,[.shr],.ret (.move (.loc "p")) []),
   (.dropBorrowed,[.shr],dropAt "p" done),
   (.returnOpen,[.mut],.ret (.move (.loc "p")) []),
   (.returnOpen,[.mut],dropAt "p" done),
   (.returnOpen,[.mut],.unpack (.loc "p") done),
   (.writeShared,[.shr],.clear (.loc "p") done),
   (.overlap,[.mut,.shr],done)]

def checkLoans (p : Program) : IO Unit := do
  for (want,modes,body) in loanCases do
    let params := (["p","q"].zip modes).map fun (x,m) => (x,m,guardTy)
    let args := modes.map fun m =>
      if m == .mut then Arg.mut (.loc "x") else Arg.shr (.loc "x")
    let q := {p with fns := ("use",{params,ret := .owned unitTy})::p.fns
                     bodies := ("use",body)::p.bodies}
    let caller := start guardTy (.var "r" unitTy (.assign (.loc "r")
      (.call {callee := .fn "use"} args [] [] []) (dropAt "x" done)))
    let .ok (.stuck f) := Owned.run q {pc := .exec caller} 100
      | throw (IO.userError s!"missed {repr want}")
    unless f.fault == want do throw (IO.userError s!"expected {repr want}, got {repr f}")

end OwnedTests

def main : IO Unit := do
  let p := OwnedTests.base (← Proverb.ProofKernel.initial)
  OwnedTests.checkNested p
  OwnedTests.checkAbort p
  OwnedTests.checkLoans p
  for (want,b) in OwnedTests.failures do
    match Owned.run p {pc := .exec b} 100 with
    | .ok (.stuck f) =>
      unless f.fault == want do throw (IO.userError s!"expected {repr want}, got {repr f}")
    | .error g => throw (IO.userError s!"gap at {repr want}: {g.form}")
    | _ => throw (IO.userError s!"missed {repr want}")
  IO.println s!"{OwnedTests.failures.length + OwnedTests.loanCases.length} ownership fault cases detected"
