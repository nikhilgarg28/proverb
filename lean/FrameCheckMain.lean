import Lean.Data.Json
import Proverb.FiberFrame
open Lean Proverb.FiberFrame

/-! The Lean side of `cargo xtask diff-frames`: one function with a frame for
each line of input, and `true` or `false` for each, which says whether `check`
accepts it.

The compiler's functions have values of several bytes, and claims only where
a block starts. This file writes such a function in the instructions of
`Proverb/FiberFrame.lean` and fills in the claims between. A mistake here can
make the two checkers differ, but can't make `check` accept a bad frame. -/

/-- As `Step` in `compiler/crates/codegen/src/frame.rs`. -/
inductive Step where
  | compute (defs uses : List Reg)
  | load (defs : List Reg) (s : Slot) (i : Nat)
  | store (s : Slot) (i : Nat) (uses : List Reg)
  | scope (s : Slot)
  | lend (s : Slot)
  | unlend (s : Slot)
  | call (defs uses : List Reg) (waits : Bool)
  | jump (uses : List Reg) (targets : List Nat)
  | ret (uses : List Reg)

/-- A register that no value uses. It is never live where a step starts. -/
def spare : Reg := 0

/-- One of `targets`, chosen by the spare register. `start` turns the index of a
step into that of its first instruction, and `pc` is the index of the first
instruction written here. -/
def branch (start : Nat → Nat) (pc : Nat) : List Nat → List Instr
  | [] => [.jmp pc]
  | [l] => [.jmp (start l)]
  | l :: ls => .br spare (start l) (pc + 1) :: branch start (pc + 1) ls

/-- The instructions of a step whose first one has the index `pc`. -/
def Step.instrs (start : Nat → Nat) (pc : Nat) : Step → List Instr
  | .compute defs uses => use uses ++ define defs
  | .load defs s i => (defs.zip (List.range defs.length)).map fun (r, j) => .load r s (i + j)
  | .store s i uses => [.store s i uses]
  | .scope s => [.scope s]
  | .lend s => [.lend s]
  | .unlend s => [.unlend s]
  | .call defs uses true => .call spare 0 uses :: define defs
  | .call defs uses false => .plain spare 0 uses :: define defs
  | .jump uses targets =>
      use uses ++ (.const spare 0 :: branch start (pc + uses.length + 1) targets)
  | .ret uses => use uses ++ [.const spare 0, .ret spare]
where
  use (rs : List Reg) : List Instr := rs.map fun r => .add spare r r
  define (rs : List Reg) : List Instr := rs.map fun r => .const r 0

deriving instance Inhabited for Instr

/-- What is live or lent at one place. -/
structure Point where
  regs : List Reg := []
  slots : List Slot := []
  lent : List Slot := []
  deriving Inhabited

def without (l : List Nat) (x : Nat) : List Nat := l.filter (· ≠ x)
def with_ (l m : List Nat) : List Nat := (l ++ m).eraseDups

/-- The slots that may be lent after an instruction. -/
def lentAfter (lent : List Slot) : Instr → List Slot
  | .lend s => with_ lent [s]
  | .unlend s | .scope s => without lent s
  | _ => lent

/-- What is live before an instruction, from what is live after it. `at_` gives
the claim at a target, and `lent` is what may be lent here. -/
def liveBefore (fn : Fn) (at_ : Nat → Point) (lent : List Slot) (after : Point) :
    Instr → List Reg × List Slot
  | .const r _ => (without after.regs r, after.slots)
  | .add r a b => (with_ (without after.regs r) [a, b], after.slots)
  | .load r s _ => (without after.regs r, with_ after.slots [s])
  | .store s i as =>
      (with_ after.regs as,
       if i = 0 ∧ as.length = fn.size s then without after.slots s else after.slots)
  | .scope s => (after.regs, without after.slots s)
  | .lend _ | .unlend _ => (after.regs, after.slots)
  | .call r _ as | .plain r _ as =>
      (with_ (without after.regs r) as, with_ after.slots lent)
  | .jmp l => ((at_ l).regs, (at_ l).slots)
  | .br a l₁ l₂ =>
      (with_ [a] (with_ (at_ l₁).regs (at_ l₂).regs), with_ (at_ l₁).slots (at_ l₂).slots)
  | .ret a => ([a], [fn.link])

/-- The claims at every instruction, from those at the starts of blocks. -/
def fill (fn : Fn) (claims : List (Nat × Point)) : Array Point := Id.run do
  let code := fn.code.toArray
  let mut points : Array Point := Array.replicate (code.size + 1) {}
  let mut fixed : Array Bool := Array.replicate (code.size + 1) false
  for (pc, claim) in claims do
    points := points.set! pc claim
    fixed := fixed.set! pc true
  for pc in [0:code.size] do
    unless fixed[pc + 1]! do
      points := points.modify (pc + 1) fun p => { p with lent := lentAfter points[pc]!.lent code[pc]! }
  -- Between the starts of blocks, a jump goes forwards.
  for k in [0:code.size] do
    let pc := code.size - 1 - k
    unless fixed[pc]! do
      let now := points
      let (regs, slots) :=
        liveBefore fn (fun l => now[l]!) now[pc]!.lent now[pc + 1]! code[pc]!
      points := points.modify pc fun p => { p with regs, slots }
  return points

def accepts (json : Json) : Except String Bool := do
  let nats (j : Json) (key : String) : Except String (List Nat) :=
    j.getObjValAs? (List Nat) key
  let sizes := (← json.getObjValAs? (Array Nat) "values")
  -- The registers of each value, one for each byte.
  let first := sizes.foldl (fun (a : Array Nat) n => a.push (a.back! + n)) #[1]
  let regs (vs : List Nat) : List Reg :=
    vs.flatMap fun v => (List.range sizes[v]!).map (first[v]! + ·)
  let step (j : Json) : Except String Step := do
    let nat := j.getObjValAs? Nat
    let defs ← regs <$> nats j "def"
    let uses ← regs <$> nats j "uses"
    match ← j.getObjValAs? String "step" with
    | "compute" => return .compute defs uses
    | "load" => return .load defs (← nat "slot") (← nat "at")
    | "store" => return .store (← nat "slot") (← nat "at") uses
    | "begin" => return .scope (← nat "slot")
    | "lend" => return .lend (← nat "slot")
    | "unlend" => return .unlend (← nat "slot")
    | "call" => return .call defs uses (← j.getObjValAs? Bool "waits")
    | "jump" => return .jump uses (← nats j "targets")
    | "return" => return .ret uses
    | other => throw s!"no step {other}"
  let steps ← (← json.getObjValAs? (Array Json) "steps").mapM step
  let starts := steps.foldl
    (fun (a : Array Nat) s => a.push (a.back! + (s.instrs id 0).length)) #[0]
  let start (i : Nat) := starts[i]!
  let slots ← json.getObjValAs? (Array Nat) "slots"
  let fn : Fn := {
    code := (steps.toList.zip starts.toList).flatMap fun (s, pc) => s.instrs start pc
    size := fun s => slots[s]!
    link := ← json.getObjValAs? Nat "link"
    params := regs (← nats json "params") }
  let claims ← (← json.getObjValAs? (List Json) "claims").mapM fun c => do
    return (start (← c.getObjValAs? Nat "step"),
      { regs := regs (← nats c "values"), slots := ← nats c "slots",
        lent := ← nats c "lent" : Point })
  let points := fill fn claims
  let offsets ← json.getObjValAs? (Array Nat) "offsets"
  -- The extents belong to the waiting calls, in order.
  let calls := (List.range fn.code.length).filter fun pc =>
    fn.code[pc]? matches some (.call ..)
  let extents := calls.zip (← nats json "extents")
  let layout : Layout := {
    off := fun s => offsets[s]!
    extent := fun pc => (extents.lookup pc).getD 0 }
  let cert : Cert := {
    liveR := fun pc => points[pc]!.regs
    liveS := fun pc => points[pc]!.slots
    lent := fun pc => points[pc]!.lent }
  return check fn layout cert

def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= accepts with
    | .ok answer => output.putStrLn (toString answer)
    | .error e => IO.eprintln e; return 1
  output.flush
  return 0
