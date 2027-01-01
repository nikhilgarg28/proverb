import Reference.StraightSafety

namespace Reference.Straight.Tests
open Proverb.CoreSpec Kernel Owned

def guardTy : Ty := .named "Guard" [] [] []
def boxTy : Ty := .named "Box" [] [] []
def done : Body := .ret (.const .unit) []

def start (k : Body) : Body :=
  .var "g" guardTy (.assign (.loc "g") (.struct guardTy [] []) k)

def consume (f : String) (p : Place KTm KTy) (k : Body) : Body :=
  .var "u" (.tuple []) (.assign (.loc "u")
    (.call {callee := .fn f} [.val (.move p)] [] [] []) (.endE "u" k))

def dropGuard := consume (Shared.glue "Guard") (.loc "g")
def twice := start (dropGuard (dropGuard done))

def child : Place KTm KTy := .field (.loc "b") "child"

def transfer (k : Body) : Body :=
  start (.var "b" boxTy (.assign (.loc "b")
    (.struct boxTy [("child",.move (.loc "g"))] [])
    (.unpack (.loc "b") (consume "take" child k))))

/-- The successful path and the bad read differ only after the callee
has dropped the transferred owner and returned to its caller. -/
def readAgain := transfer (.ret (.copy child) [])

def takeBody : Input.Src :=
  .var "u" (.tuple []) (.assign (.loc "u")
    (.call {callee := .fn (Shared.glue "Guard")} [.val (.move (.loc "g"))] [] [] [])
    (.endE "u" (.ret (.const .unit) [])))

-- A declared record alone does not bring a logical index into scope.
example : ¬ TypesInScope [("Tag",{fields := []})] []
    (.var "r" (.named "Tag" [] [.var "q"] []) (.ret (.const .unit) [])) := by
  simp [TypesInScope, ScopedType]

example : ¬ TypesInScope [] []
    (.letE "q" (.equal (.var "q") (.value .unit)) .opaque (.ret (.const .unit) [])) := by
  simp [TypesInScope, ScopedSort, ScopedTerm]

example : TypesInScope [] ["q"]
    (.letE "h" (.equal (.var "q") (.value .unit)) .opaque (.ret (.const .unit) [])) := by
  simp [TypesInScope, ScopedSort, ScopedTerm]

def program (env : Lean.Environment) : Program :=
  runtime env [("Box",{fields := [("child",.record "Guard")]}),
               ("Guard",{fields := [],drop := true})]
    [⟨"take",{params := [("g",.val,.record "Guard")]},takeBody,dropGuard done⟩]

/-- Carry the actual reachability witness while running the test. A
coverage gap or exhausted test budget cannot count as a stuck state. -/
def check (P : Program) (start : Machine) (want : Option Fault)
    (m : Machine) (path : Reaches P start m) : Nat → IO Unit
  | 0 => throw (IO.userError "test ran out of steps")
  | fuel+1 => do
    match h : (advance P).run m with
    | .ok (none,n) => check P start want n (.next path h) fuel
    | .ok (some v,last) =>
      have _ : Returns P m last v := h
      unless want.isNone && last.nextId == 1 && dropped last == [0] && v.ids.isEmpty do
        throw (IO.userError "unexpected return or wrong drop count")
    | .error (.fault f) =>
      have _ : Stuck P m f.fault := ⟨f.slot,h⟩
      unless want == some f.fault do throw (IO.userError s!"unexpected fault {repr f}")
    | _ => throw (IO.userError "unexpected abort or coverage gap")

def run (env : Lean.Environment) : IO Unit := do
  for (body,want) in [(twice,some Fault.doubleDrop), (readAgain,some .readMoved),
                      (transfer done,none)] do
    let m : Machine := {pc := .exec body}
    check (program env) m want m .here 60

run_cmd run (← Lean.getEnv)

end Reference.Straight.Tests
