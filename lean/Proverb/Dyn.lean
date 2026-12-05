/-
The run-time semantics of chapter 13, section "Run-time semantics", as an
interpreter with a step budget.

The erased program is what runs (core.dyn.erasure): `step`, `take`, `put`,
`unpack`, `pack`, `let` and `release` do nothing, and permission arguments
are ignored.

A local holds a structured value, not a block of flat cells. See LOG.md.
-/
import Proverb.GenericCalls

namespace Proverb

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | ptr (b : Nat)
  | struct (fs : List (String × Val))
  | enum (v : String) (ps : List Val)
  | arr (vs : List Val)
  /-- the address of a function -/
  | fn (f : String)
  /-- An interpreter handle for a fixed generic entry, not a closure ABI. -/
  | instance (target : CallTarget)
  /-- the address of a place of a frame, or of a static (frame unused) -/
  | ref (frame : Nat) (p : Place)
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
  | .arr vs => "[" ++ ", ".intercalate (vs.map Val.show) ++ "]"
  | .fn f => s!"fn {f}"
  | .instance target => s!"fn {repr target}"
  | .ref f p => s!"&{p.root}@{f}"
  | .empty => "<empty>"

def Val.isEmpty : Val → Bool
  | .empty => true
  | _ => false

/-- A local owns its value, or is bound to a place of a caller or to a place
that a hold names (core.dyn.steps, "A call", "hold"). -/
inductive Slot where
  | own (v : Val)
  | ref (frame : Nat) (p : Place)
  deriving Inhabited

abbrev Frame := List (String × Slot)

structure MState where
  stack : Array Frame := #[[]]
  /-- one cell per block; `none` is a freed block -/
  heap : Array (Option Val) := #[]
  /-- the blocks of the statics (core.dyn.static) -/
  statics : List (String × Val) := []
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

def MState.bind (st : MState) (x : String) (s : Slot) : MState :=
  { st with stack := st.stack.modify st.cur fun fr => (x, s) :: fr }

def MState.unbind (st : MState) (x : String) : MState :=
  { st with stack := st.stack.modify st.cur fun fr =>
      match fr.findIdx? (·.1 == x) with
      | some i => fr.eraseIdx i
      | none => fr }

def isStaticPlace : Place → Bool
  | .stat _ | .elem (.stat _) _ | .range (.stat _) _ _ => true
  | _ => false

/-- The value of an index in frame `fi`. -/
def ixNat (st : MState) (fi : Nat) : Ix → Run Nat
  | .lit n => pure n
  | .loc y => do
      match ← st.slot fi y with
      | .own (.int n) => if n < 0 then stuck "a negative index" else pure n.toNat
      | _ => stuck s!"the index {y} is not an integer"

/-- Replace the indices of a place by their values in frame `fi`. -/
def fixPlace (st : MState) (fi : Nat) : Place → Run Place
  | .elem r i => do pure (.elem r (.lit (← ixNat st fi i)))
  | .range r lo hi => do pure (.range r (.lit (← ixNat st fi lo)) (.lit (← ixNat st fi hi)))
  | p => pure p

def litOf : Ix → Nat
  | .lit n => n
  | .loc _ => 0

/-- Follow bindings to the frame and place that own the storage. The indices
of `p` have their values already. A static resolves to itself. -/
def resolve (st : MState) : Nat → Nat → Place → Run (Nat × Place)
  | 0, _, _ => stuck "reference chain too long"
  | n + 1, fi, p => do
      if isStaticPlace p then return (fi, p)
      match ← st.slot fi p.root with
      | .own _ => pure (fi, p)
      | .ref fj q =>
          match p, q with
          | .loc _, _ => resolve st n fj q
          | .field _ f, .loc y => resolve st n fj (.field y f)
          | .elem _ i, .loc y => resolve st n fj (.elem (.loc y) i)
          | .elem _ i, .range r lo _ => resolve st n fj (.elem r (.lit (litOf lo + litOf i)))
          | .elem _ i, .stat x => pure (fj, .elem (.stat x) i)
          | .range _ lo hi, .loc y => resolve st n fj (.range (.loc y) lo hi)
          | .range _ lo hi, .range r l0 _ =>
              resolve st n fj (.range r (.lit (litOf l0 + litOf lo)) (.lit (litOf l0 + litOf hi)))
          | .range _ lo hi, .stat x => pure (fj, .range (.stat x) lo hi)
          | _, _ => stuck s!"a place of a place this model does not have: {repr p} of {repr q}"

/-- The whole value at the root of a resolved place. -/
def rootVal (st : MState) (fi : Nat) : Root → Run Val
  | .stat x =>
      match st.statics.lookup x with
      | some v => pure v
      | none => stuck s!"unknown static {x}"
  | .loc x => do
      match ← st.slot fi x with
      | .own v => pure v
      | .ref _ _ => stuck "unresolved reference"

def readResolved (st : MState) (fi : Nat) : Place → Run Val
  | .stat x => rootVal st fi (.stat x)
  | .loc x => rootVal st fi (.loc x)
  | .field x f => do
      match ← rootVal st fi (.loc x) with
      | .struct fs => pure ((fs.lookup f).getD .empty)
      | .empty => pure .empty
      | _ => stuck "field of a value that is not a struct"
  | .elem r i => do
      match ← rootVal st fi r with
      | .arr vs =>
          match vs[litOf i]? with
          | some v => pure v
          | none => stuck s!"an index outside the array: {litOf i} of {vs.length}"
      | _ => stuck "an element of a value that is not an array"
  | .range r lo hi => do
      match ← rootVal st fi r with
      | .arr vs =>
          if litOf lo ≤ litOf hi && litOf hi ≤ vs.length then pure (.arr ((vs.drop (litOf lo)).take (litOf hi - litOf lo)))
          else stuck "a range outside the array"
      | _ => stuck "a range of a value that is not an array"

def readPlaceAt (st : MState) (frame : Nat) (p : Place) : Run Val := do
  let p ← fixPlace st frame p
  let (fi, q) ← resolve st (st.stack.size + 1) frame p
  let r ← readResolved st fi q
  if r.isEmpty then stuck s!"read of an empty cell at {repr p}" else pure r

def readPlace (st : MState) (p : Place) : Run Val := readPlaceAt st st.cur p

def writePlaceAt (st : MState) (frame : Nat) (p : Place) (v : Val) : Run MState := do
  let p ← fixPlace st frame p
  let (fi, q) ← resolve st (st.stack.size + 1) frame p
  if isStaticPlace q then stuck "a write to a static" else
  if let .range _ _ _ := q then stuck "a write to a range as a whole" else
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
      | .elem (.loc x) i =>
          match old with
          | .arr vs =>
              if litOf i < vs.length then pure (st.setSlot fi x (.own (.arr (vs.set (litOf i) v))))
              else stuck s!"an index outside the array: {litOf i} of {vs.length}"
          | _ => stuck "an element of a value that is not an array"
      | _ => stuck "a write this model does not have"

def writePlace (st : MState) (p : Place) (v : Val) : Run MState := writePlaceAt st st.cur p v

/-- The length of an array or slice place. -/
def lenOfPlace (st : MState) (p : Place) : Run Nat := do
  let p ← fixPlace st st.cur p
  let (fi, q) ← resolve st (st.stack.size + 1) st.cur p
  match q with
  | .range _ lo hi => pure (litOf hi - litOf lo)
  | _ =>
      match ← readResolved st fi q with
      | .arr vs => pure vs.length
      | _ => stuck "the length of a value that is not an array"

def evalOperand (st : MState) : Operand → Run Val
  | .copy p | .move p => readPlace st p
  | .nat n => pure (.int n)
  | .integer _ _ n | .targetInteger _ _ n => pure (.int n)
  | .char n => pure (.int n)
  | .bool b => pure (.bool b)
  | .unit => pure .unit
  | .fnAddr f => pure (.fn f)
  | .fnInstance target => pure (.instance target)

def evalOperands (st : MState) : List Operand → Run (List Val)
  | [] => pure []
  | o :: os => do
      let v ← evalOperand st o
      let vs ← evalOperands st os
      pure (v :: vs)

/-- Checked arithmetic on 32-bit unsigned integers (core.check.prim). -/
def evalPrim (op : String) (a b : Val) : Run Val :=
  match integerOp op, a, b with
  | some (base, bits, signed), .int x, .int y =>
      match integerEval base bits signed x y with
      | none => stuck "invalid integer operands"
      | some z =>
          let low : Int := if signed then -(2 ^ (bits - 1)) else 0
          let high : Int := if signed then 2 ^ (bits - 1) else 2 ^ bits
          if base == "mod" && signed && x == low && y == -1 then stuck "signed remainder overflow"
          else if z < low || z >= high then .error .abort else pure (.int z)
  | _, _, _ => match op, a, b with
  | "add", .int x, .int y => if x + y < 4294967296 then pure (.int (x + y)) else .error .abort
  | "sub", .int x, .int y => if y ≤ x then pure (.int (x - y)) else .error .abort
  | "mul", .int x, .int y => if x * y < 4294967296 then pure (.int (x * y)) else .error .abort
  | "eq", .int x, .int y => pure (.bool (x == y))
  | "eq", .bool x, .bool y => pure (.bool (x == y))
  | "lt", .bool x, .bool y => pure (.bool (!x && y))
  | "ne", .bool x, .bool y => pure (.bool (x != y))
  | "lt", .int x, .int y => pure (.bool (x < y))
  | "ne", .int x, .int y => pure (.bool (x != y))
  -- a proved operation: no check is emitted, so a zero divisor is undefined behaviour
  | "div", .int x, .int y => if y == 0 then stuck "division by zero" else pure (.int (x / y))
  | "mod", .int x, .int y => if y == 0 then stuck "remainder by zero" else pure (.int (x % y))
  | "shl32", .int x, .int y =>
      if 0 ≤ y && y < 32 then pure (.int (Int.ofNat ((x.toNat <<< y.toNat) % 4294967296))) else stuck "shift count out of range"
  | "shr32", .int x, .int y =>
      if 0 ≤ y && y < 32 then pure (.int (Int.ofNat (x.toNat >>> y.toNat))) else stuck "shift count out of range"
  | "band", .int x, .int y => pure (.int (Int.ofNat (x.toNat &&& y.toNat)))
  | "bor", .int x, .int y => pure (.int (Int.ofNat (x.toNat ||| y.toNat)))
  | "bxor", .int x, .int y => pure (.int (Int.ofNat (x.toNat ^^^ y.toNat)))
  | "band", .bool x, .bool y => pure (.bool (x && y))
  | "bor", .bool x, .bool y => pure (.bool (x || y))
  | "bxor", .bool x, .bool y => pure (.bool (x != y))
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

/-- The place an argument passed by `&` or `&mut` refers to. -/
def argPlace (st : MState) (p : Place) : Run (Nat × Place) := do
  let p ← fixPlace st st.cur p
  resolve st (st.stack.size + 1) st.cur p

/-- The trusted accessors of the lifetime library, by name: `lend` yields
the place it is given; `deref` yields the place a reference holds. -/
def accessTrusted (f : String) (args : List Arg) (st : MState) : Run (Nat × Place) := do
  if f.startsWith "lend" then
    match args with
    | [.shr p] | [.mut p] => argPlace st p
    | _ => stuck s!"{f}: wrong arguments"
  else if f.startsWith "Ref.deref" || f.startsWith "RefMut.deref" then
    match args with
    | [.val o] =>
        match ← evalOperand st o with
        | .ref fi q => pure (fi, q)
        | _ => stuck "a read through a value that is not a reference"
    | _ => stuck s!"{f}: wrong arguments"
  else stuck s!"{f}: an accessor this model does not run"

/-- The trusted `enter` and `exit` of the lending scopes, by name: `enter`
gives a reference to the place it is called on. -/
def scopeTrusted (f : String) (args : List Arg) (st : MState) : Option (Run Val) :=
  if f.startsWith "Lending.enter" || f.startsWith "LendingMut.enter" then
    some (match args with
      | [.shr p] => do let (fi, q) ← argPlace st p; pure (.ref fi q)
      | _ => stuck s!"{f}: wrong arguments")
  else if f.startsWith "Lending.exit" || f.startsWith "LendingMut.exit" then some (pure .unit)
  else none

def callIntrinsic (binding : Intrinsic) (args : List Arg) (st : MState) : Run Val :=
  match binding, args with
  | .beginSharedLifetime, [.shr p] | .beginMutableLifetime, [.shr p] => do
    let (fi,q) ← argPlace st p
    pure (.ref fi q)
  | .endSharedLifetime, [.shr _] | .endMutableLifetime, [.shr _] => pure .unit
  | .borrowSharedRef, [.val o] | .freezeMutableRef, [.val o] => evalOperand st o
  | .borrowMutableRef, [.mut p] => readPlace st p
  | .readSharedRef, [.val o] => do
    let .ref fi p ← evalOperand st o | stuck "shared reference read has no reference"
    readPlaceAt st fi p
  | _, _ => stuck "wrong arguments for the runtime binding"

def findArm : Arms → String → Option (List String × Stmt)
  | .nil, _ => none
  | .cons v binds s rest, w => if v == w then some (binds, s) else findArm rest w

def bindArgs (st : MState) : List Param → List Arg → Run (List (String × Slot))
  | [], [] => pure []
  | p :: ps, a :: as => do
      let slot ← match a with
        | .val o => do let v ← evalOperand st o; pure (Slot.own v)
        | .shr q | .mut q => do
            let (fi, r) ← argPlace st q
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
    | .skip | .step _ _ _ | .take _ _ | .put _ _ | .unpack _ | .destruct _ | .pack _ | .let_ _ _ =>
        pure (.next, st)
    | .seq a b => do
        match ← exec prog n a st with
        | (.next, st1) => exec prog n b st1
        | r => pure r
    | .var x _ => pure (.next, st.bind x (.own .empty))
    | .assign p r => do
        let (v, st1) ← evalRV prog n r st
        let st2 ← writePlace st1 p v
        pure (.next, st2)
    | .caseE o arms => do
        match ← evalOperand st o with
        | .enum v ps =>
            match findArm arms v with
            | none => stuck s!"no arm for {v}"
            | some (binds, body) =>
                let slots := (binds.zip ps).map fun (x, pv) => (x, Slot.own pv)
                exec prog n body { st with stack := st.stack.modify st.cur fun fr => slots ++ fr }
        | .bool b =>
            match findArm arms (toString b) with
            | some ([], body) => exec prog n body st
            | _ => stuck s!"no arm for {b}"
        | _ => stuck "branch on a value that is not a tag"
    | .casePlace access p arms => do
        let .enum variant fields ← readPlace st p | stuck "place case on a non-enum"
        let some (names, body) := findArm arms variant | stuck s!"no arm for {variant}"
        if names.isEmpty then exec prog n body st else
          unless access == .moveBound && names.length == fields.length do stuck "invalid payload bindings for place case"
          let st ← writePlace st p .empty
          let slots := (names.zip fields).map fun (name, value) => (name, Slot.own value)
          exec prog n body {st with stack := st.stack.modify st.cur fun frame => slots ++ frame}
    | .loop l body => do
        match ← exec prog n body st with
        | (.next, st1) => exec prog n (.loop l body) st1
        | (.cont l', st1) => if l' == l then exec prog n (.loop l body) st1 else pure (.cont l', st1)
        | (.brk l', st1) => if l' == l then pure (.next, st1) else pure (.brk l', st1)
        | r => pure r
    | .brk l => pure (.brk l, st)
    | .cont l => pure (.cont l, st)
    | .ret o _ => do let v ← evalOperand st o; pure (.ret v, st)
    | .eliminateFalse => stuck "reached an elimination of False"
    | .abort => .error .abort
    | .end_ x =>
        match st.stack[st.cur]? with
        | some fr =>
            if (fr.lookup x).isNone then stuck s!"end of {x}, which is not in scope"
            else pure (.next, st.unbind x)
        | none => stuck "no frame"
    | .drop p => do
        let st ← writePlace st p .empty
        pure (.next,st)
    | .hold x _ p => do
        let (fi, q) ← argPlace st p
        pure (.next, st.bind x (.ref fi q))
    | .holdCall x f args _ _ => do
        match prog.fn? f with
        | some d =>
            if let some binding := d.intrinsic then do
              let .ref fi q ← callIntrinsic binding args st
                | stuck "accessor did not return a place"
              pure (.next, st.bind x (.ref fi q))
            else if d.body.isNone then do
              let (fi, q) ← accessTrusted f args st
              pure (.next, st.bind x (.ref fi q))
            else stuck s!"{f}: an accessor with a body is outside this model"
        | none => stuck s!"call of unknown function {f}"
    | .holdCallInstance x target args _ _ => do
        let (.ref fi q, st') ← callInstance prog n target args st
          | stuck "shared accessor did not return a place"
        pure (.next, st'.bind x (.ref fi q))
    | .release x => pure (.next, st.unbind x)
    | .enter v f x _ =>
        let args := [.shr (.loc x)]
        let binding := (prog.fn? f).bind (·.intrinsic)
        match (binding.map fun i => callIntrinsic i args st).orElse
            (fun _ => scopeTrusted f args st) with
        | some r => do let val ← r; pure (.next, st.bind v (.own val))
        | none => stuck s!"{f}: a scope this model does not run"
    | .enterInstance v enter _ x _ => do
        let (value, st') ← callInstance prog n enter [.shr (.loc x)] st
        pure (.next, st'.bind v (.own value))

def evalRV (prog : Program) : Nat → RVal → MState → Run (Val × MState)
  | 0, _, _ => .error .fuel
  | n + 1, r, st =>
    match r with
    | .use o => do let v ← evalOperand st o; pure (v, st)
    | .unary _ o => do let v ← evalOperand st o; pure (v, st)
    | .prim op a b => do
        let x ← evalOperand st a
        let y ← evalOperand st b
        let v ← evalPrim op x y
        pure (v, st)
    | .struct _ fields | .construct _ fields => do
        let vs ← evalOperands st (fields.map (·.2))
        pure (.struct ((fields.map (·.1)).zip vs), st)
    | .enum _ v args | .variant _ v args => do
        let vs ← evalOperands st args
        pure (.enum v vs, st)
    | .array os => do
        let vs ← evalOperands st os
        pure (.arr vs, st)
    | .emptyArray _ => pure (.arr [], st)
    | .arrayRepeat elem count => do
        let v ← evalOperand st elem
        pure (.arr (List.replicate count v), st)
    | .len p => do
        let k ← lenOfPlace st p
        pure (.int k, st)
    | .callPtr o args => do
        match ← evalOperand st o with
        | .fn f => callFn prog n f args st
        | .instance target => callInstance prog n target args st
        | _ => stuck "a call through a value that is not a function pointer"
    | .call f args _ _ => callFn prog n f args st
    | .instance target args _ _ => callInstance prog n target args st

def callInstance (prog : Program) : Nat → CallTarget → List Arg → MState → Run (Val × MState)
  | 0, _, _, _ => .error .fuel
  | n + 1, target, args, st => do
    let d ← match Generics.runtimeDefinition prog target with
      | .ok d => pure d
      | .error why => stuck why
    if let some binding := d.intrinsic then
      return (← callIntrinsic binding args st, st)
    let some body := d.body | stuck "a generic runtime entry has no body or validated intrinsic binding"
    let fr ← bindArgs st d.params args
    let st1 := {st with stack := st.stack.push fr}
    match ← exec prog n body st1 with
    | (.ret v,st2) => pure (v,{st2 with stack := st2.stack.pop})
    | _ => stuck s!"{d.name} ended without returning"

def callFn (prog : Program) : Nat → String → List Arg → MState → Run (Val × MState)
  | 0, _, _, _ => .error .fuel
  | n + 1, f, args, st =>
    match prog.fn? f with
    | none => stuck s!"call of unknown function {f}"
    | some d =>
        match d.body with
        | none =>
            match (d.intrinsic.map fun i => callIntrinsic i args st).orElse
                (fun _ => scopeTrusted f args st) with
            | some r => do let v ← r; pure (v, st)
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

/-- The value of a static's initializer: a literal, or an array literal of
literals. -/
def termVal : Term → Option Val
  | .nat n => some (.int n)
  | .bool b => some (.bool b)
  | .bytes text => some (.arr (text.toUTF8.data.toList.map fun b => .int b.toNat))
  | t => (Term.arrElems t).bind fun es =>
      let vs := es.filterMap fun e => match e with
        | .nat n => some (Val.int n)
        | .bool b => some (Val.bool b)
        | _ => none
      if vs.length == es.length then some (.arr vs) else none

def runMain (prog : Program) (fuel : Nat := 100000) : Outcome :=
  match prog.fn? "main" with
  | none => .stuck "no main"
  | some d =>
      if (d.typedPostcondition.bind (·.requirement)).isSome then .stuck "main has a logical requirement" else
      match d.body with
      | none => .stuck "main has no body"
      | some body =>
          let statics := prog.statics.filterMap fun s => (termVal s.init).map (s.name, ·)
          match exec prog fuel body { statics := statics } with
          | .ok (.ret v, _) => .returned v.show
          | .ok _ => .stuck "main ended without returning"
          | .error .abort => .aborted
          | .error (.stuck why) => .stuck why
          | .error .fuel => .outOfFuel

end Proverb
