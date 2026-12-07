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

/-- An interpreter address identifies its storage even after another
projection or a call. Indices and slice bounds are captured values. -/
inductive StorageAddress where
  | root (frame : Nat) (place : Root)
  | payload (parent : StorageAddress) (tag : String) (index : Nat)
  | mutablePayload (parent : StorageAddress) (tag : String) (index : Nat)
  | field (parent : StorageAddress) (name : String)
  | elem (parent : StorageAddress) (index : Nat)
  | range (parent : StorageAddress) (lo hi : Nat)
  /-- the content of the trait value at `parent`, held by `&` or `&mut` -/
  | content (parent : StorageAddress) (mutable : Bool)
  deriving Repr, DecidableEq, Inhabited

def StorageAddress.origin : StorageAddress → Nat × Root
  | .root fi r => (fi, r)
  | .field base _ | .elem base _ | .range base _ _ | .payload base _ _ | .mutablePayload base _ _
  | .content base _ => base.origin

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
  | ref (address : StorageAddress)
  /-- a cell that holds nothing -/
  | empty
  /-- A trait value: its content with the witness of each binder. The witness
  types stand for the dictionaries (gen.any.compile); the interpreter passes
  types, as it does for generic calls. -/
  | pack (witnesses : List Ty) (v : Val)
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
  | .ref addr => s!"&{addr.origin.2.name}@{addr.origin.1}"
  | .empty => "<empty>"
  | .pack _ v => "Any(" ++ v.show ++ ")"

def Val.isEmpty : Val → Bool
  | .empty => true
  | _ => false

/-- A local owns its value, or is bound to a place of a caller or to a place
that a hold names (core.dyn.steps, "A call", "hold"). -/
inductive Slot where
  | own (v : Val)
  | ref (address : StorageAddress)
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

/-- References store a resolved address. Following an argument in a callee
therefore preserves the caller's complete path and the indices at capture. -/
def rootAddress (st : MState) (fi : Nat) : Root → Run StorageAddress
  | .stat x => pure (.root fi (.stat x))
  | .loc x => do
    match ← st.slot fi x with
    | .own _ => pure (.root fi (.loc x))
    | .ref addr => pure addr

def Val.fieldValue (v : Val) (f : String) : Run Val :=
  match v with
  | .struct fs => pure ((fs.lookup f).getD .empty)
  | .empty => pure .empty
  | _ => stuck "field of a value that is not a struct"

def readAddress (st : MState) : StorageAddress → Run Val
  | .root _ (.stat x) =>
    match st.statics.lookup x with
    | some v => pure v
    | none => stuck s!"unknown static {x}"
  | .root fi (.loc x) => do
    let .own v ← st.slot fi x | stuck "unresolved reference"
    pure v
  | .payload parent tag i | .mutablePayload parent tag i => do
    let .enum active fields ← readAddress st parent | stuck "payload of a non-enum"
    unless active == tag do stuck "payload of an inactive variant"
    let some value := fields[i]? | stuck "payload field outside its variant"
    pure value
  | .field parent f => do (← readAddress st parent).fieldValue f
  | .content parent _ => do
    let .pack _ v ← readAddress st parent | stuck "the content of a value that is not a trait value"
    pure v
  | .elem parent i => do
    let .arr vs ← readAddress st parent | stuck "an element of a value that is not an array"
    let some v := vs[i]? | stuck s!"an index outside the array: {i} of {vs.length}"
    pure v
  | .range parent lo hi => do
    let .arr vs ← readAddress st parent | stuck "a range of a value that is not an array"
    if lo ≤ hi && hi ≤ vs.length then pure (.arr ((vs.drop lo).take (hi-lo)))
    else stuck "a range outside the array"

def readCell (st : MState) (addr : StorageAddress) : Run Val := do
  let v ← readAddress st addr
  if v.isEmpty then stuck s!"read of an empty cell at {repr addr}" else pure v

/-- Use the current parent on every write. Two disjoint bindings of one
variant can therefore be updated in either order without restoring an old sibling. -/
def MutablePayload.edit (tag : String) (index : Nat) (change : Val → Run Val) (parent : Val) : Run Val := do
  let .enum active fields := parent | stuck "payload of a non-enum"
  unless active == tag do stuck "payload of an inactive variant"
  let some old := fields[index]? | stuck "payload field outside its variant"
  return .enum active (fields.set index (← change old))

mutual
/-- Change just the addressed cell, rebuilding its enclosing structured values. -/
def modifyAddress (st : MState) : StorageAddress → (Val → Run Val) → Run MState
  | .root _ (.stat _), _ => stuck "a write to a static"
  | .root fi (.loc x), edit => do
    let .own old ← st.slot fi x | stuck "unresolved reference"
    pure (st.setSlot fi x (.own (← edit old)))
  | .mutablePayload parent tag i, edit => modifyAddress st parent (MutablePayload.edit tag i edit)
  | .payload .., _ => stuck "a write through a shared payload hold"
  | .content parent true, edit => modifyAddress st parent fun old => do
    let .pack ws v := old | stuck "the content of a value that is not a trait value"
    pure (.pack ws (← edit v))
  | .content _ false, _ => stuck "a write through a shared destructure"
  | .field parent f, edit => modifyAddress st parent fun old => do
    let v ← edit (← old.fieldValue f)
    match old with
    | .empty => pure (.struct [(f, v)])
    | .struct fs =>
      if (fs.lookup f).isSome then
        pure (.struct (fs.map fun (g,w) => if g == f then (g,v) else (g,w)))
      else pure (.struct (fs ++ [(f,v)]))
    | _ => stuck "field of a value that is not a struct"
  | .elem parent i, edit => modifyElement st parent i edit
  | .range .., _ => stuck "a write to a range as a whole"
termination_by address _ => (sizeOf address, 0)

/-- Keep slice ancestry on an address. Translate a slice-relative index
only when applying the write to the backing array. -/
private def modifyElement (st : MState) (parent : StorageAddress) (i : Nat)
    (edit : Val → Run Val) : Run MState := match parent with
  | .range base lo hi =>
    if i < hi - lo then modifyElement st base (lo + i) edit else stuck "an index outside the slice"
  | p => modifyAddress st p fun old => do
    let .arr vs := old | stuck "an element of a value that is not an array"
    let some current := vs[i]? | stuck s!"an index outside the array: {i} of {vs.length}"
    pure (.arr (vs.set i (← edit current)))
termination_by (sizeOf parent, 1)
end

def ixNat (st : MState) (fi : Nat) : Ix → Run Nat
  | .lit n => pure n
  | .loc y => do
    let .int n ← readCell st (← rootAddress st fi (.loc y)) | stuck s!"the index {y} is not an integer"
    if n < 0 then stuck "a negative index" else pure n.toNat

def addressOf (st : MState) (fi : Nat) : Place → Run StorageAddress
  | .loc x => rootAddress st fi (.loc x)
  | .stat x => rootAddress st fi (.stat x)
  | .field x f => do pure (.field (← rootAddress st fi (.loc x)) f)
  | .elem r idx => do
    let i ← ixNat st fi idx
    match ← rootAddress st fi r with
    | parent@(.range _ lo hi) =>
      if i < hi-lo then pure (.elem parent i) else stuck "an index outside the slice"
    | base => pure (.elem base i)
  | .range r low high => do
    let lo ← ixNat st fi low
    let hi ← ixNat st fi high
    match ← rootAddress st fi r with
    | parent@(.range _ start stop) =>
      if lo ≤ hi && hi ≤ stop-start then pure (.range parent lo hi)
      else stuck "a range outside the slice"
    | base =>
      let .arr vs ← readAddress st base | stuck "a range of a value that is not an array"
      if lo ≤ hi && hi ≤ vs.length then pure (.range base lo hi) else stuck "a range outside the array"

def readPlace (st : MState) (p : Place) : Run Val := do
  readCell st (← addressOf st st.cur p)

def writePlace (st : MState) (p : Place) (v : Val) : Run MState := do
  modifyAddress st (← addressOf st st.cur p) fun _ => pure v

def lenOfPlace (st : MState) (p : Place) : Run Nat := do
  match ← addressOf st st.cur p with
  | .range _ lo hi => pure (hi-lo)
  | addr =>
    let .arr vs ← readCell st addr | stuck "the length of a value that is not an array"
    pure vs.length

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
def argPlace (st : MState) (p : Place) : Run StorageAddress := addressOf st st.cur p

/-- The trusted accessors of the lifetime library, by name: `lend` yields
the place it is given; `deref` yields the place a reference holds. -/
def accessTrusted (f : String) (args : List Arg) (st : MState) : Run StorageAddress := do
  if f.startsWith "lend" then
    match args with
    | [.shr p] | [.mut p] => argPlace st p
    | _ => stuck s!"{f}: wrong arguments"
  else if f.startsWith "Ref.deref" || f.startsWith "RefMut.deref" then
    match args with
    | [.val o] =>
        match ← evalOperand st o with
        | .ref addr => pure addr
        | _ => stuck "a read through a value that is not a reference"
    | _ => stuck s!"{f}: wrong arguments"
  else stuck s!"{f}: an accessor this model does not run"

/-- The trusted `enter` and `exit` of the lending scopes, by name: `enter`
gives a reference to the place it is called on. -/
def scopeTrusted (f : String) (args : List Arg) (st : MState) : Option (Run Val) :=
  if f.startsWith "Lending.enter" || f.startsWith "LendingMut.enter" then
    some (match args with
      | [.shr p] => do pure (.ref (← argPlace st p))
      | _ => stuck s!"{f}: wrong arguments")
  else if f.startsWith "Lending.exit" || f.startsWith "LendingMut.exit" then some (pure .unit)
  else none

def callIntrinsic (binding : Intrinsic) (args : List Arg) (st : MState) : Run Val :=
  match binding, args with
  | .beginSharedLifetime, [.shr p] | .beginMutableLifetime, [.shr p] => do
    pure (.ref (← argPlace st p))
  | .endSharedLifetime, [.shr _] | .endMutableLifetime, [.shr _] => pure .unit
  | .borrowSharedRef, [.val o] | .freezeMutableRef, [.val o] => evalOperand st o
  | .borrowMutableRef, [.mut p] => readPlace st p
  | .readSharedRef, [.val o] => do
    let .ref addr ← evalOperand st o | stuck "shared reference read has no reference"
    readCell st addr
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
            pure (Slot.ref (← argPlace st q))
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
    | .existOpen _ names x src body => do
        let .pack ws v ← evalOperand st src | stuck "a destructure of a value that is not a trait value"
        unless ws.length == names.length do stuck "a destructure with the wrong number of names"
        exec prog n (Generics.substStmt (names.zip ws) [] body) (st.bind x (.own v))
    | .existOpenAt _ names x m p body => do
        let address ← argPlace st p
        let .pack ws _ ← readAddress st address | stuck "a destructure of a place that is not a trait value"
        unless ws.length == names.length do stuck "a destructure with the wrong number of names"
        exec prog n (Generics.substStmt (names.zip ws) [] body)
          (st.bind x (.ref (.content address (m == .mut))))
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
          unless names.length == fields.length do stuck "invalid payload bindings for place case"
          match access with
          | .borrow .mut =>
            let address ← argPlace st p
            let slots := names.zipIdx.map fun (name, i) => (name, Slot.ref (.mutablePayload address variant i))
            exec prog n body {st with stack := st.stack.modify st.cur fun frame => slots ++ frame}
          | .borrow _ => stuck "invalid payload bindings for place case"
          | .moveBound =>
            let st ← writePlace st p .empty
            let slots := (names.zip fields).map fun (name, value) => (name, Slot.own value)
            exec prog n body {st with stack := st.stack.modify st.cur fun frame => slots ++ frame}
          | .shareBound =>
            let address ← argPlace st p
            let slots := names.zipIdx.map fun (name, i) => (name, Slot.ref (.payload address variant i))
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
    | .returnPlace p _ => do pure (.ret (.ref (← argPlace st p)), st)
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
        let addr ← argPlace st p
        pure (.next, st.bind x (.ref addr))
    | .holdCall x f args _ _ => do
        match prog.fn? f with
        | some d =>
            if let some binding := d.intrinsic then do
              let .ref addr ← callIntrinsic binding args st
                | stuck "accessor did not return a place"
              pure (.next, st.bind x (.ref addr))
            else if d.body.isNone then do
              let addr ← accessTrusted f args st
              pure (.next, st.bind x (.ref addr))
            else do
              let (.ref addr, st') ← callFn prog n f args st
                | stuck "accessor did not return a place"
              pure (.next, st'.bind x (.ref addr))
        | none => stuck s!"call of unknown function {f}"
    | .holdCallInstance x target args _ _ => do
        let (.ref addr, st') ← callInstance prog n target args st
          | stuck "shared accessor did not return a place"
        pure (.next, st'.bind x (.ref addr))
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
    | .existIntro _ ws o => do let v ← evalOperand st o; pure (.pack ws v, st)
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
