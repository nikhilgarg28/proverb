/-
The run-time semantics of chapter 13, section "Run-time semantics", as an
interpreter with a step budget.

The erased program is what runs (core.dyn.erasure): `step`, `take`, `put`,
`unpack` and `pack` do nothing, and permission arguments are ignored.

A local holds a structured value, not a block of flat cells. See LOG.md.
-/
import Proverb.Syntax

namespace Proverb

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | ptr (b : Nat)
  | struct (fs : List (String × Val))
  | enum (v : String) (ps : List Val)
  /-- a reference to a place of a frame -/
  | ref (frame : Nat) (x : String)
  /-- a cell that holds nothing -/
  | empty
  deriving Inhabited

partial def Val.show : Val → String
  | .int n => toString n
  | .bool b => toString b
  | .unit => "()"
  | .ptr b => s!"ptr#{b}"
  | .struct fs => "{" ++ ", ".intercalate (fs.map fun (f, v) => s!"{f}: {v.show}") ++ "}"
  | .enum v ps => v ++ "(" ++ ", ".intercalate (ps.map Val.show) ++ ")"
  | .ref f x => s!"&{x}@{f}"
  | .empty => "<empty>"

def Val.isEmpty : Val → Bool
  | .empty => true
  | _ => false

/-- A local owns its value, or is a parameter bound to a place of a caller
(core.dyn.steps, "A call"). -/
inductive Slot where
  | own (v : Val)
  | ref (frame : Nat) (p : Place)
  deriving Inhabited

abbrev Frame := List (String × Slot)

structure MState where
  stack : Array Frame := #[[]]
  /-- one cell per block; `none` is a freed block -/
  heap : Array (Option Val) := #[]
  deriving Inhabited

inductive Fail where
  | abort
  /-- undefined behaviour (core.dyn.stuck) -/
  | stuck (why : String)
  | fuel
  deriving Inhabited

inductive Sig where
  | next
  | ret (v : Val)
  | brk (l : String)
  | cont (l : String)
  deriving Inhabited

abbrev Run := Except Fail

def stuck {α : Type} (why : String) : Run α := .error (.stuck why)

def MState.cur (st : MState) : Nat := st.stack.size - 1

def MState.slot (st : MState) (fi : Nat) (x : String) : Run Slot :=
  match st.stack[fi]? with
  | none => stuck "no such frame"
  | some fr =>
      match fr.lookup x with
      | some s => pure s
      | none => stuck s!"use of {x}, which is not in scope"

def MState.setSlot (st : MState) (fi : Nat) (x : String) (s : Slot) : MState :=
  { st with stack := st.stack.modify fi fun fr =>
      fr.map fun (y, old) => if y == x then (y, s) else (y, old) }

/-- Follow parameter bindings to the frame and place that own the storage. -/
def resolve (st : MState) : Nat → Nat → Place → Run (Nat × Place)
  | 0, _, _ => stuck "reference chain too long"
  | n + 1, fi, p => do
      match ← st.slot fi p.root with
      | .own _ => pure (fi, p)
      | .ref fj q =>
          match p, q with
          | .loc _, _ => resolve st n fj q
          | .field _ f, .loc y => resolve st n fj (.field y f)
          | .field _ _, .field _ _ => stuck "a field of a field (outside this model)"

def readPlaceAt (st : MState) (frame : Nat) (p : Place) : Run Val := do
  let (fi, q) ← resolve st (st.stack.size + 1) frame p
  match ← st.slot fi q.root with
  | .ref _ _ => stuck "unresolved reference"
  | .own v =>
      let r ← match q with
        | .loc _ => pure v
        | .field _ f =>
            match v with
            | .struct fs => pure ((fs.lookup f).getD .empty)
            | .empty => pure .empty
            | _ => stuck "field of a value that is not a struct"
      if r.isEmpty then stuck s!"read of an empty cell at {repr p}" else pure r

def readPlace (st : MState) (p : Place) : Run Val := readPlaceAt st st.cur p

def writePlaceAt (st : MState) (frame : Nat) (p : Place) (v : Val) : Run MState := do
  let (fi, q) ← resolve st (st.stack.size + 1) frame p
  match ← st.slot fi q.root with
  | .ref _ _ => stuck "unresolved reference"
  | .own old =>
      match q with
      | .loc x => pure (st.setSlot fi x (.own v))
      | .field x f =>
          match old with
          | .struct fs =>
              let fs' := if (fs.lookup f).isSome
                then fs.map fun (g, w) => if g == f then (g, v) else (g, w)
                else fs ++ [(f, v)]
              pure (st.setSlot fi x (.own (.struct fs')))
          | .empty => pure (st.setSlot fi x (.own (.struct [(f, v)])))
          | _ => stuck "field of a value that is not a struct"

def writePlace (st : MState) (p : Place) (v : Val) : Run MState := writePlaceAt st st.cur p v

def evalOperand (st : MState) : Operand → Run Val
  | .copy p | .move p => readPlace st p
  | .nat n => pure (.int n)
  | .bool b => pure (.bool b)
  | .unit => pure .unit

def evalOperands (st : MState) : List Operand → Run (List Val)
  | [] => pure []
  | o :: os => do
      let v ← evalOperand st o
      let vs ← evalOperands st os
      pure (v :: vs)

/-- Checked arithmetic on 32-bit unsigned integers (core.check.prim). -/
def evalPrim (op : String) (a b : Val) : Run Val :=
  match op, a, b with
  | "add", .int x, .int y => if x + y < 4294967296 then pure (.int (x + y)) else .error .abort
  | "sub", .int x, .int y => if y ≤ x then pure (.int (x - y)) else .error .abort
  | "mul", .int x, .int y => if x * y < 4294967296 then pure (.int (x * y)) else .error .abort
  | "eq", .int x, .int y => pure (.bool (x == y))
  | "eq", .bool x, .bool y => pure (.bool (x == y))
  | "lt", .int x, .int y => pure (.bool (x < y))
  | "ne", .int x, .int y => pure (.bool (x != y))
  -- a proved operation: no check is emitted, so a zero divisor is undefined behaviour
  | "div", .int x, .int y => if y == 0 then stuck "division by zero" else pure (.int (x / y))
  | _, _, _ => stuck s!"primitive {op} applied to the wrong values"

/-- The trusted memory primitives, on one-cell blocks. -/
def callTrusted (f : String) (args : List Val) (st : MState) : Run (Val × MState) :=
  match f, args with
  | "alloc", [] => pure (.ptr st.heap.size, { st with heap := st.heap.push (some .empty) })
  | "init", [.ptr b, v] =>
      match st.heap[b]? with
      | some (some _) => pure (.unit, { st with heap := st.heap.set! b (some v) })
      | _ => stuck "write through a pointer to a freed block"
  | "read", [.ptr b] =>
      match st.heap[b]? with
      | some (some v) => if v.isEmpty then stuck "read of an empty heap cell" else pure (v, st)
      | _ => stuck "read through a pointer to a freed block"
  | "take", [.ptr b] =>
      match st.heap[b]? with
      | some (some v) =>
          if v.isEmpty then stuck "read of an empty heap cell"
          else pure (v, { st with heap := st.heap.set! b (some .empty) })
      | _ => stuck "read through a pointer to a freed block"
  | "free", [.ptr b] =>
      match st.heap[b]? with
      | some (some _) => pure (.unit, { st with heap := st.heap.set! b none })
      | _ => stuck "free of a block that is not live"
  | _, _ => pure (.unit, st)

def findArm : Arms → String → Option (List String × Stmt)
  | .nil, _ => none
  | .cons v binds s rest, w => if v == w then some (binds, s) else findArm rest w

def bindArgs (st : MState) : List Param → List Arg → Run (List (String × Slot))
  | [], [] => pure []
  | p :: ps, a :: as => do
      let slot ← match a with
        | .val o => do let v ← evalOperand st o; pure (Slot.own v)
        | .shr q | .mut q => do
            let (fi, r) ← resolve st (st.stack.size + 1) st.cur q
            pure (Slot.ref fi r)
      let rest ← bindArgs st ps as
      pure ((p.name, slot) :: rest)
  | _, _ => stuck "wrong number of arguments"

def argVals (st : MState) : List Arg → Run (List Val)
  | [] => pure []
  | .val o :: as => do
      let v ← evalOperand st o
      let vs ← argVals st as
      pure (v :: vs)
  | _ :: _ => stuck "a trusted primitive takes its arguments by value in this model"

mutual

def exec (prog : Program) : Nat → Stmt → MState → Run (Sig × MState)
  | 0, _, _ => .error .fuel
  | n + 1, s, st =>
    match s with
    | .skip | .step _ _ _ | .take _ _ | .put _ _ | .unpack _ | .pack _ | .prove _ | .unlend _ _ =>
        pure (.next, st)
    | .lend r x _ _ => do
        let (fi, q) ← resolve st (st.stack.size + 1) st.cur (.loc x)
        pure (.next, { st with stack := st.stack.modify st.cur fun fr => (r, Slot.own (.ref fi q.root)) :: fr })
    | .store r o _ => do
        let v ← evalOperand st o
        match ← readPlace st (.loc r) with
        | .ref fi x => do
            let st1 ← writePlaceAt st fi (.loc x) v
            pure (.next, st1)
        | _ => stuck "write through a value that is not a reference"
    | .assert o => do
        match ← evalOperand st o with
        | .bool true => pure (.next, st)
        | .bool false => .error .abort
        | _ => stuck "assert of a value that is not a bool"
    | .seq a b => do
        match ← exec prog n a st with
        | (.next, st1) => exec prog n b st1
        | r => pure r
    | .var x _ =>
        pure (.next, { st with stack := st.stack.modify st.cur fun fr => (x, Slot.own .empty) :: fr })
    | .assign p r => do
        let (v, st1) ← evalRV prog n r st
        let st2 ← writePlace st1 p v
        pure (.next, st2)
    | .ite o t e => do
        match ← evalOperand st o with
        | .bool true => exec prog n t st
        | .bool false => exec prog n e st
        | _ => stuck "branch on a value that is not a bool"
    | .caseE o arms => do
        match ← evalOperand st o with
        | .enum v ps =>
            match findArm arms v with
            | none => stuck s!"no arm for {v}"
            | some (binds, body) =>
                let slots := (binds.zip ps).map fun (x, pv) => (x, Slot.own pv)
                exec prog n body { st with stack := st.stack.modify st.cur fun fr => slots ++ fr }
        | _ => stuck "branch on a value that is not a tag"
    | .loop l body => do
        match ← exec prog n body st with
        | (.next, st1) => exec prog n (.loop l body) st1
        | (.cont l', st1) => if l' == l then exec prog n (.loop l body) st1 else pure (.cont l', st1)
        | (.brk l', st1) => if l' == l then pure (.next, st1) else pure (.brk l', st1)
        | r => pure r
    | .brk l => pure (.brk l, st)
    | .cont l => pure (.cont l, st)
    | .ret o _ => do let v ← evalOperand st o; pure (.ret v, st)
    | .abort => .error .abort
    | .end_ x =>
        match st.stack[st.cur]? with
        | some fr =>
            if (fr.lookup x).isNone then stuck s!"end of {x}, which is not in scope"
            else pure (.next, { st with stack := st.stack.modify st.cur fun fr => fr.filter (·.1 != x) })
        | none => stuck "no frame"

def evalRV (prog : Program) : Nat → RVal → MState → Run (Val × MState)
  | 0, _, _ => .error .fuel
  | n + 1, r, st =>
    match r with
    | .use o => do let v ← evalOperand st o; pure (v, st)
    | .prim op a b => do
        let x ← evalOperand st a
        let y ← evalOperand st b
        let v ← evalPrim op x y
        pure (v, st)
    | .struct _ fields => do
        let vs ← evalOperands st (fields.map (·.2))
        pure (.struct ((fields.map (·.1)).zip vs), st)
    | .enum _ v args => do
        let vs ← evalOperands st args
        pure (.enum v vs, st)
    | .deref r _ => do
        match ← readPlace st (.loc r) with
        | .ref fi x => do let v ← readPlaceAt st fi (.loc x); pure (v, st)
        | _ => stuck "read through a value that is not a reference"
    | .call f args _ _ =>
        match prog.fn? f with
        | none => stuck s!"call of unknown function {f}"
        | some d =>
            match d.body with
            | none => do
                let vs ← argVals st args
                callTrusted f vs st
            | some body => do
                let fr ← bindArgs st d.params args
                let st1 := { st with stack := st.stack.push fr }
                match ← exec prog n body st1 with
                | (.ret v, st2) => pure (v, { st2 with stack := st2.stack.pop })
                | _ => stuck s!"{f} ended without returning"

end

inductive Outcome where
  | returned (v : String)
  | aborted
  | stuck (why : String)
  | outOfFuel
  deriving Repr, BEq, Inhabited

def runMain (prog : Program) (fuel : Nat := 100000) : Outcome :=
  match prog.fn? "main" with
  | none => .stuck "no main"
  | some d =>
      match d.body with
      | none => .stuck "main has no body"
      | some body =>
          match exec prog fuel body {} with
          | .ok (.ret v, _) => .returned v.show
          | .ok _ => .stuck "main ended without returning"
          | .error .abort => .aborted
          | .error (.stuck why) => .stuck why
          | .error .fuel => .outOfFuel

end Proverb
