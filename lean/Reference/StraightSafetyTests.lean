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

-- Only the body of an introduction sees its proof binder.
example : ScopedTerm [] [] (.intro true "h" (.numeral 0)
    (.contradiction (.clash (.guardFact (.var "h") (.var "h"))
      (.compared .lt (.var "h") (.var "h"))))) := by
  simp [ScopedTerm]

example : ¬ ScopedTerm [] [] (.intro false "h" (.var "h") (.var "h")) := by
  simp [ScopedTerm]

example : ¬ ScopedSort [] [] (.imp .falseProp (.neg (.lt (.numeral 0) (.var "free")))) := by
  simp [ScopedSort, ScopedTerm]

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
    (m : Machine) (path : Reaches P start m) (count : Nat) : Nat → IO Unit
  | 0 => throw (IO.userError "test ran out of steps")
  | fuel+1 => do
    match h : (advance P).run m with
    | .ok (none,n) => check P start want n (.next path h) count fuel
    | .ok (some v,last) =>
      have _ : Returns P m last v := h
      unless want.isNone && last.nextId == count && dropped last == (List.range count).reverse && v.ids.isEmpty do
        throw (IO.userError "unexpected return or wrong drop count")
    | .error (.fault f) =>
      have _ : Stuck P m f.fault := ⟨f.slot,h⟩
      unless want == some f.fault do throw (IO.userError s!"unexpected fault {repr f}")
    | _ => throw (IO.userError "unexpected abort or coverage gap")

def reconstruction (env : Lean.Environment) : IO Unit := do
  let p := program env
  let b : Place KTm KTy := .loc "b"
  let g : Place KTm KTy := .loc "g"
  let openBox := Stmt.var "b" boxTy (.unpack b done)
  let dropBox := consume (Shared.glue "Box") b
  let built := fun k => start (.var "b" boxTy (.assign b
    (.struct boxTy [("child",.move g)] []) k))
  let filled := Stmt.var "b" boxTy (.unpack b (.assign child (.struct guardTy [] [])
    (.pack b [] (dropBox done))))
  let newGuard := Stmt.var "g" guardTy (.unpack g (.pack g [] (dropGuard done)))
  -- A nonempty Drop record exercises construction outside the theorem's
  -- leaf-only slice. Its destructor reopens and repacks the receiver.
  let self : Place KTm KTy := .loc "self"
  let d := {p with
    structs := [{name := "Guard", fields := [("flag",.bool)], drop := some "$method.Guard"}]
    bodies := [("$method.Guard", .unpack self (.pack self [] done))]}
  let fillDrop := Stmt.var "g" guardTy (.unpack g
    (.assign (.field g "flag") (.use (.const (.bool true))) (.pack g [] (dropGuard done))))
  -- Move out of a case binder, then rebuild it at its declared payload type.
  let t : Ty := .named "Wrap" [] [] []
  let q := {p with enums := [{name := "Wrap",variants := [("Some",[guardTy])]}]}
  let again := dropGuard (.unpack g (.pack g [] (dropGuard done)))
  let payload := start (.var "w" t (.assign (.loc "w")
    (.variant t "Some" [.move g] []) (.endE "g"
      (.case (.move (.loc "w")) "h" [("Some",some ["g"],again)]))))
  for (P,body,count) in [(p,openBox,0),(p,built (dropBox (.unpack b done)),1),
      (p,built (.unpack g (dropBox done)),1),(p,filled,1),(p,newGuard,1),
      (d,fillDrop,1),(q,payload,2)] do
    let m : Machine := {pc := .exec body}
    check P m none m .here count 80

def run (env : Lean.Environment) : IO Unit := do
  for (body,want) in [(twice,some Fault.doubleDrop), (readAgain,some .readMoved),
                      (transfer done,none)] do
    let m : Machine := {pc := .exec body}
    check (program env) m want m .here 1 60

run_cmd reconstruction (← Lean.getEnv)
run_cmd run (← Lean.getEnv)

end Reference.Straight.Tests
