import Proverb.CoreSpec.Run

/-! Total ownership steps for the monomorphic, owned fragment of Core.
Allocation numbers distinguish locals across calls. Paths distinguish
fields even when their physical representations both have size zero. -/
namespace Reference.Owned
open Proverb.CoreSpec

structure Slot where
  block : Nat
  path : List String := []
  deriving Repr, DecidableEq

inductive Kind where
  | linear | drop
  deriving Repr, DecidableEq

structure Identity where
  serial : Nat
  kind : Kind
  deriving Repr, DecidableEq

inductive Gone where
  | moved | dropped | destructured
  deriving Repr, DecidableEq

inductive Stored where
  | empty
  | gone (ids : List Identity) (how : Gone)
  /-- Only unpacking vacant storage starts construction. A live record,
  including a destructor receiver stripped of its debt, stays a node. -/
  | building (ty : Kernel.Ty) (parts : List (String × Stored))
  | scalar (c : Run.Cell)
  | node (name : String) (id : Option Identity) (tag : Option String)
      (parts : List (String × Stored))

inductive Event where
  | drop (id : Identity) (typeName : String) (value : Stored)
  | discharge (id : Identity)
  | exportValue (id : Identity)

inductive Fault where
  | moveBorrowed | dropBorrowed | returnOpen | writeShared | overlap
  | readMoved | readDropped | dropMoved | doubleDrop
  | lostLinear (id : Identity) | missingDrop (id : Identity) | duplicateOwner (id : Identity)
  | emptyRead | badProjection | freedStorage | badTag | absurdReached
  deriving Repr, DecidableEq

structure Failure where
  slot : Slot
  fault : Fault
  deriving Repr

/- Tombstones keep diagnostic history but contribute no owners. -/
mutual
  def Stored.ids : Stored → List Identity
    | .building _ fields => fieldIds fields
    | .node _ id _ fields => id.toList ++ fieldIds fields
    | _ => []
  def fieldIds : List (String × Stored) → List Identity
    | [] => []
    | (_,v)::vs => v.ids ++ fieldIds vs
end

def Stored.endAt (s : Slot) (v : Stored) : Except Failure Unit :=
  match v.ids with
  | [] => .ok ()
  | id::_ => .error ⟨s, if id.kind == .linear then .lostLinear id else .missingDrop id⟩

def Stored.available (s : Slot) (dropping : Bool) : Stored → Except Failure Unit
  | .empty => .error ⟨s,.emptyRead⟩
  | .gone _ .dropped => .error ⟨s, if dropping then .doubleDrop else .readDropped⟩
  | .gone .. => .error ⟨s, if dropping then .dropMoved else .readMoved⟩
  | _ => .ok ()

mutual
  def Stored.whole (s : Slot) (dropping : Bool) : Stored → Except Failure Unit
    | .building .. => .error ⟨s,.emptyRead⟩
    | .node _ _ _ fs => wholeFields s dropping fs
    | v => v.available s dropping
  def wholeFields (s : Slot) (dropping : Bool) : List (String × Stored) → Except Failure Unit
    | [] => .ok ()
    | (f,v)::vs => do
      v.whole {s with path := s.path ++ [f]} dropping
      wholeFields s dropping vs
end

/-- Access a projection without requiring its siblings to be live. -/
def alter (s : Slot) (dropping : Bool) (op : Stored → Except Failure (α × Stored)) :
    List String → Stored → Except Failure (α × Stored)
  | [], v => op v
  | f::fs, v => do
    v.available s dropping
    let (parts,rebuild) ← match v with
      | .node n id tag parts => pure (parts,Stored.node n id tag)
      | .building ty parts => pure (parts,Stored.building ty)
      | _ => throw ⟨s,.badProjection⟩
    let some child := parts.lookup f | throw ⟨s,.badProjection⟩
    let (result,next) ← alter s dropping op fs child
    return (result,rebuild (parts.map fun (k,x) => (k, if k == f then next else x)))

def readAt (s : Slot) (how : Option Gone) (root : Stored) : Except Failure (Stored × Stored) :=
  let dropping := how == some .dropped
  alter s dropping (fun v => do
    v.whole s dropping
    match how with
    | some reason => return (v,.gone v.ids reason)
    | none =>
      if let id::_ := v.ids then throw ⟨s,.duplicateOwner id⟩
      return (v,v)) s.path root

def writeAt (s : Slot) (value root : Stored) : Except Failure Stored := do
  let (_,next) ← alter s false (fun old => do
    old.endAt s
    return ((), value)) s.path root
  return next

abbrev Body := Stmt Kernel.KTm Kernel.KTy

inductive JumpKind where
  | join | loop
  deriving BEq

structure Destination where
  kind : JumpKind
  name : String
  target : Body
  afterLoop : Option Body := none

structure Frame where
  locals : List (String × Nat) := []
  targets : List Destination := []
  loans : List (String × Slot × Bool) := []
  opened : List Slot := []

inductive Control where
  | exec (body : Body)
  | deliver (result : Stored)
  | glue (pending : List Stored)

structure Resume where
  caller : Frame
  dest : Option Slot
  next : Control

structure Machine where
  heap : List (Nat × Stored) := []
  types : List (Nat × Kernel.Ty) := []
  nextBlock : Nat := 0
  nextId : Nat := 0
  frame : Frame := {}
  stack : List Resume := []
  pc : Control
  trace : List Event := []

inductive Step where
  | next (m : Machine)
  | returned (v : Stored) (trace : List Event)
  | aborted
  | stuck (failure : Failure)

structure CoverageGap where
  form : String
  deriving Repr

def Machine.alloc (m : Machine) (x : String) (ty : Kernel.Ty) (v : Stored) : Machine :=
  { m with nextBlock := m.nextBlock + 1
           types := (m.nextBlock,ty)::m.types
           heap := (m.nextBlock,v)::m.heap
           frame := {m.frame with locals := (x,m.nextBlock)::m.frame.locals} }

def Machine.change (m : Machine) (s : Slot) (op : Stored → Except Failure (α × Stored)) :
    Except Failure (α × Machine) := do
  let some root := m.heap.lookup s.block | throw ⟨s,.freedStorage⟩
  let (a,next) ← op root
  return (a,{m with heap := m.heap.map fun (b,v) => (b, if b == s.block then next else v)})

def Machine.free (m : Machine) (x : String) : Except Failure Machine := do
  let some b := m.frame.locals.lookup x | throw ⟨⟨m.nextBlock,[]⟩,.freedStorage⟩
  let some v := m.heap.lookup b | throw ⟨⟨b,[]⟩,.freedStorage⟩
  v.endAt ⟨b,[]⟩
  return {m with heap := m.heap.filter (·.1 != b)
                 types := m.types.filter (·.1 != b)
                 frame := {m.frame with locals := m.frame.locals.filter (·.2 != b)}}

open Kernel

inductive Stop where
  | gap (g : CoverageGap)
  | fault (f : Failure)
  | abort

abbrev Action := StateT Machine (Except Stop)

def gap (name : String) : Action α := throw (.gap ⟨name⟩)

def checked (x : Except Failure α) : Action α :=
  match x with
  | .ok a => pure a
  | .error f => throw (.fault f)

def change (s : Slot) (op : Stored → Except Failure (α × Stored)) : Action α := do
  let (v,m) ← checked ((← get).change s op)
  set m
  return v

def peek (s : Slot) : Action Stored :=
  change s (alter s false (fun v => do v.available s false; return (v,v)) s.path)

def covers (a b : Slot) : Bool := a.block == b.block && a.path.isPrefixOf b.path

def access (s : Slot) (taking : Option Fault := none) : Action Unit := do
  for (_,base,exclusive) in (← get).frame.loans do
    if covers base s then
      unless exclusive do throw (.fault ⟨s,taking.getD .writeShared⟩)

def write (s : Slot) (v : Stored) : Action Unit := do
  access s
  change s fun root => do return ((), ← writeAt s v root)

def localSlot (x : String) : Action Slot := do
  let m ← get
  if let some (s,_) := m.frame.loans.lookup x then return s
  let some b := m.frame.locals.lookup x | throw (.fault ⟨⟨m.nextBlock,[]⟩,.freedStorage⟩)
  return ⟨b,[]⟩

def constant (c : Const) : Action Stored :=
  match Run.constCells c with
  | [] => pure (.node "" none none [])
  | [v] => pure (.scalar v)
  | _ => gap "string"

mutual
  def slot : Place KTm KTy → Action Slot
    | .loc x => localSlot x
    | .field p f => do
      let s ← slot p
      return {s with path := s.path ++ [f]}
    | .payload p tag => do
      let s ← slot p
      let .node _ _ (some name) _ ← peek s | throw (.fault ⟨s,.badTag⟩)
      if tag != name then throw (.fault ⟨s,.badTag⟩)
      return s
    | .elem p i _ => do
      let s ← slot p
      let .scalar (.int n) ← operand i | throw (.fault ⟨s,.badProjection⟩)
      return {s with path := s.path ++ [toString n]}
    | .range .. => gap "range"
    | .fixed .. => gap "fixed-length view"
    | .elemAt .. => gap "element at an address"
    | .stat .. => gap "static"
    | .anyPayload .. => gap "anyPayload"

  def operand : Operand KTm KTy → Action Stored
    | .const c => constant c
    | .copy p => do
      let s ← slot p
      change s (readAt s none)
    | .move p => do
      let s ← slot p
      access s (some .moveBorrowed)
      change s (readAt s (some .moved))
    | .param .. => gap "const parameter"
    | .offsetOf .. => gap "field offset"
    | .fnAddr .. => gap "function address"
    | .staticAddr .. => gap "static address"
end

def numbered (vs : List Stored) := vs.zipIdx.map fun (v,i) => (toString i,v)

def anonymous (vs : List Stored) : Stored := .node "" none none (numbered vs)

def fresh (kind : Kind) : Action Identity := do
  let m ← get
  set {m with nextId := m.nextId + 1}
  return ⟨m.nextId,kind⟩

def construct (P : Program) (ty : Ty) (tag : Option String)
    (fields : List (String × Stored)) : Action Stored := do
  let .named name [] [] [] := ty | gap "non-monomorphic constructor"
  let decl ← match tag with
    | none => do
      let some d := P.structs.find? (·.name == name) | gap "missing record"
      let ordered ← d.fields.mapM fun (f,_) => do
        let some v := fields.lookup f | gap "missing field"
        return (f,v)
      pure (d.linear,d.drop,ordered)
    | some t => do
      let some d := P.enums.find? (·.name == name) | gap "missing enum"
      unless d.variants.any (·.1 == t) do
        throw (.fault ⟨⟨(← get).nextBlock,[]⟩,.badTag⟩)
      pure (d.linear,d.drop,fields)
  let id ← if decl.1 then some <$> fresh .linear
    else if decl.2.1.isSome then some <$> fresh .drop else pure none
  return .node name id tag decl.2.2

def value (P : Program) : RVal KTm KTy → Action Stored
  | .use o | .transport o .. => operand o
  | .struct ty fs [] => do construct P ty none (← fs.mapM fun (f,o) => do return (f, ← operand o))
  | .variant ty tag os [] => do construct P ty (some tag) (numbered (← os.mapM operand))
  | .tuple os _ [] | .array _ os => anonymous <$> os.mapM operand
  | .len p => do
    let s ← slot p
    let .node _ _ _ fields ← peek s | throw (.fault ⟨s,.badProjection⟩)
    return .scalar (.int fields.length)
  | .replace p o => do
    let s ← slot p
    let replacement ← operand o
    let old ← change s (readAt s (some .moved))
    write s replacement
    return old
  | .repeated o (.lit n) => do
    let v ← operand o
    if !v.ids.isEmpty then gap "repeat with obligation"
    return anonymous (List.replicate n v)
  | .callPtr .. => gap "indirect call"
  | .anyMk .. => gap "anyMk"
  | _ => gap "logical or generic value"

def emit (e : Event) : Action Unit := modify fun m => {m with trace := e::m.trace}

def swapU32 : Body :=
  let t : Ty := .int 32 false false
  .var "tmp" t
      (.assign (.loc "tmp") (.use (.copy (.loc "a")))
      (.assign (.loc "a") (.use (.copy (.loc "b")))
      (.assign (.loc "b") (.use (.copy (.loc "tmp"))) (.ret (.const .unit) []))))

def invoke (P : Program) (name : String) (args : List Stored) (dest : Option Slot)
    (next : Control) (loans : List (String × Slot × Bool) := []) : Action Control := do
  let some sig := P.fns.lookup name | gap ("signature " ++ name)
  let some body := P.bodies.lookup name | gap ("body " ++ name)
  let owned := sig.params.filter fun (x,_,_) => (loans.lookup x).isNone
  if args.length != owned.length then gap "call arity"
  let m ← get
  set {m with frame := {loans}, stack := ⟨m.frame,dest,next⟩::m.stack}
  for ((x,_,ty),v) in owned.zip args do modify (·.alloc x ty v)
  return .exec body

/-- Only an explicit Core drop starts glue. A user destructor receives
the value minus its own debt. Its emitted body owns all field cleanup. -/
def glueStep (P : Program) (v : Stored) (rest : List Stored) : Action Control := do
  let .node name id tag parts := v | return .glue rest
  match id with
  | none => return .glue (parts.map Prod.snd ++ rest)
  | some i =>
    if i.kind == .linear then
      throw (.fault ⟨⟨(← get).nextBlock,[]⟩,.lostLinear i⟩)
    let some (f,[],[]) := Run.dropFnOf P (.named name [] [] []) | gap "destructor"
    emit (.drop i name v)
    -- Compiler Core includes the two empty Needs and NeedsMut arguments.
    -- Supply unit only for that exact signature. Lean lowering omits both.
    let some sig := P.fns.lookup f | gap "destructor signature"
    let extra ← match sig.params with
      | [_] => pure []
      | [_,(_, .shr, .tuple [] []),(_, .mut, .tuple [] [])] => pure [anonymous [], anonymous []]
      | _ => gap "destructor context"
    invoke P f (.node name none tag parts :: extra) none (.glue rest)

def resultOf : Prim.Result → Action Stored
  | .int n => pure (.scalar (.int n))
  | .bool b => pure (.scalar (.bool b))
  | .abort => throw .abort
  | .undefined msg => gap msg

def primitive (i : Intrinsic) (ret : Ty) (args : List Stored) : Action Stored :=
  match i, ret, args with
  | .arith op mode, .int w signed _, [.scalar (.int a), .scalar (.int b)] =>
    resultOf (Prim.arith op (mode.mode false) w signed a b)
  | .cmp op, _, [.scalar (.int a), .scalar (.int b)] =>
    pure (.scalar (.bool (Prim.cmp op a b)))
  | .not, .bool, [.scalar (.bool b)] => pure (.scalar (.bool !b))
  | _, _, _ => gap "primitive"

def call (P : Program) (f : Target KTm KTy) (args : List (Arg KTm KTy))
    (dest : Slot) (next : Body) : Action Control := do
  let .fn name := f.callee | gap "indirect target"
  let some sig := P.fns.lookup name | gap ("signature " ++ name)
  if sig.intrinsic == some .abort then throw .abort
  if sig.intrinsic == some .drop then
    let [.val (.move p)] := args | gap "drop argument"
    let s ← slot p
    access s (some .dropBorrowed)
    let v ← change s (readAt s (some .dropped))
    let m ← get
    set {m with frame := {}, stack := ⟨m.frame,some dest,.exec next⟩::m.stack}
    return .glue [v]
  if sig.params.length != args.length then gap "call arity"
  let mut vs := []
  let mut loans : List (String × Slot × Bool) := []
  for ((x,mode,_),a) in sig.params.zip args do
    match mode,a with
    | .val,.val o => vs := (← operand o)::vs
    | .mut,.mut p | .shr,.shr p =>
      let s ← slot p
      let exclusive := mode == .mut
      if exclusive then access s
      for (_,other,mutualExclusion) in loans do
        if (exclusive || mutualExclusion) && (covers s other || covers other s) then
          throw (.fault ⟨s,.overlap⟩)
      loans := (x,s,exclusive)::loans
    | _,_ => gap "argument mode"
  for (_,s,_) in loans do checked ((← peek s).whole s false)
  vs := vs.reverse
  if let some i := sig.intrinsic then
    let .owned ret := sig.ret | gap "primitive result"
    write dest (← primitive i ret vs)
    return .exec next
  invoke P name vs (some dest) (.exec next) loans

def tagOf (s : Slot) : Stored → Action String
  | .node _ _ (some v) _ => pure v
  | .scalar (.bool b) => pure (toString b)
  | _ => throw (.fault ⟨s,.badTag⟩)

def consume (s : Slot) (id : Option Identity) : Action Unit := do
  if let some i := id then
    if i.kind == .drop then throw (.fault ⟨s,.missingDrop i⟩)
    emit (.discharge i)

def byValue (P : Program) (o : Operand KTm KTy) (arms : List (String × Option (List String) × Body)) :
    Action Control := do
  let (s,v) ← match o with
    | .copy p | .move p => do
      let s ← slot p
      pure (s, ← peek s)
    | _ => do pure (⟨(← get).nextBlock,[]⟩, ← operand o)
  let tag ← tagOf s v
  let some (binders,k) := arms.lookup tag | throw (.fault ⟨s,.badTag⟩)
  if let some xs := binders then
    let .node name id _ parts ← operand o | throw (.fault ⟨s,.badTag⟩)
    let some d := P.enums.find? (·.name == name) | gap "missing enum"
    let some ts := d.variants.lookup tag | gap "missing variant"
    if xs.length != parts.length || ts.length != xs.length then gap "variant arity"
    consume s id
    for ((x,ty),(_,field)) in (xs.zip ts).zip parts do modify (·.alloc x ty field)
  return .exec k

/-- Discard inner targets when jumping out of their scope. A continue
keeps its loop target. Only emitted end/drop statements release values. -/
def transfer (kind : JumpKind) (name : String) (repeatLoop := false) : Action Control := do
  let m ← get
  let targets := m.frame.targets.dropWhile fun t => t.kind != kind || t.name != name
  let dest::outer := targets | gap "missing control target"
  set {m with frame := {m.frame with targets := if repeatLoop then targets else outer}}
  return .exec (if repeatLoop then dest.target else dest.afterLoop.getD dest.target)

def layoutFields (P : Program) : Ty → Option (List (String × Ty))
  | .named n [] [] [] => (P.structs.find? (·.name == n)).map (·.fields)
  | .tuple ts [] => some (ts.zipIdx.map fun (t,i) => (toString i,t))
  | _ => none

def placeType (P : Program) (s : Slot) : Action Ty := do
  let some root := (← get).types.lookup s.block | gap "unknown block type"
  let mut t := root
  for field in s.path do
    let some next := (layoutFields P t).bind (·.lookup field) | gap "unknown field type"
    t := next
  return t

/-- Inspect the slot itself without reading its contents. The parent
path must still be accessible. -/
def unpackAt (P : Program) (s : Slot) : Action Unit := do
  match ← change s (alter s false (fun v => .ok (v,v)) s.path) with
  | .empty | .gone .. =>
    let t ← placeType P s
    let some fs := layoutFields P t | gap "unpack layout"
    write s (.building t (fs.map fun (f,_) => (f,.empty)))
  | _ => pure ()

/-- Building from scratch incurs the same obligation as a constructor.
Repacking a live node never creates or replaces its identity. -/
def packAt (P : Program) (s : Slot) : Action Unit := do
  match ← peek s with
  | .building t fields =>
    checked (wholeFields s false fields)
    let v ← match t with
      | .tuple .. => pure (Stored.node "" none none fields)
      | _ => construct P t none fields
    change s (alter s false (fun _ => .ok ((),v)) s.path)
  | v => checked (v.whole s false)

def exec (P : Program) : Body → Action Control
  | .var x ty k => do modify (·.alloc x ty .empty); return .exec k
  | .assign p (.call f args ..) k => do call P f args (← slot p) k
  | .assign p rhs k => do
    let s ← slot p
    write s (← value P rhs)
    return .exec k
  | .endE x k => do set (← checked ((← get).free x)); return .exec k
  | .clear p k => do write (← slot p) .empty; return .exec k
  | .destruct p k => do
    let s ← slot p
    access s (some .moveBorrowed)
    let .node name id tag parts ← peek s | throw (.fault ⟨s,.badProjection⟩)
    consume s id
    change s (alter s false (fun _ => .ok ((),.node name none tag parts)) s.path)
    return .exec k
  | .unpack p k => do
    let s ← slot p
    unpackAt P s
    if (← get).frame.loans.any (fun (_,base,_) => covers base s) then
      modify fun m => {m with frame := {m.frame with opened := s::m.frame.opened}}
    return .exec k
  | .pack p _ k => do
    let s ← slot p
    packAt P s
    modify fun m => {m with frame := {m.frame with opened := m.frame.opened.erase s}}
    return .exec k
  | .case o _ arms => byValue P o arms
  | .casePlace false p _ arms => do
    let s ← slot p
    let tag ← tagOf s (← peek s)
    let some k := arms.lookup tag | throw (.fault ⟨s,.badTag⟩)
    return .exec k
  | .join j _ _ body k => do
    let dest : Destination := {kind := .join, name := j, target := body}
    modify fun m => {m with frame := {m.frame with targets := dest::m.frame.targets}}
    return .exec k
  | .jump j _ => transfer .join j
  | .loop l _ _ _ _ _ body rest => do
    let dest : Destination := ⟨.loop,l,body,some rest⟩
    modify fun m => {m with frame := {m.frame with targets := dest::m.frame.targets}}
    return .exec body
  | .break l _ => transfer .loop l
  | .absurd _ => do throw (.fault ⟨⟨(← get).nextBlock,[]⟩,.absurdReached⟩)
  | .continue l _ => transfer .loop l true
  | .ret o _ => do return .deliver (← operand o)
  | .letE _ _ _ k | .bind _ _ k => pure (.exec k)
  | .hold .. | .holdCall .. | .release .. => gap "borrow"
  | _ => gap "unsupported statement"

def advance (P : Program) : Action (Option Stored) := do
  let pc ← match (← get).pc with
    | .exec body => exec P body
    | .glue (v::vs) => glueStep P v vs
    | .glue [] => pure (.deliver (anonymous []))
    | .deliver v => do
      let frame := (← get).frame
      if let s::_ := frame.opened then throw (.fault ⟨s,.returnOpen⟩)
      for (_,s,_) in frame.loans do
        let some v := (← get).heap.lookup s.block | throw (.fault ⟨s,.freedStorage⟩)
        if (alter s false (fun t => do t.whole s false; return ((),t)) s.path v).isOk == false then
          throw (.fault ⟨s,.returnOpen⟩)
      for (x,_) in (← get).frame.locals do set (← checked ((← get).free x))
      let m ← get
      let r::rs := m.stack | return some v
      set {m with frame := r.caller, stack := rs}
      if let some s := r.dest then write s v
      else checked (v.endAt ⟨m.nextBlock,[]⟩)
      pure r.next
  modify fun m => {m with pc}
  return none

def step (P : Program) (m : Machine) : Except CoverageGap Step :=
  match (advance P).run m with
  | .error (.gap g) => .error g
  | .error (.fault f) => .ok (.stuck f)
  | .error .abort => .ok .aborted
  | .ok (none,next) => .ok (.next next)
  | .ok (some v,last) => .ok (.returned v (last.trace.reverse ++ v.ids.map Event.exportValue))

def run (P : Program) (m : Machine) : Nat → Except CoverageGap Step
  | 0 => .error ⟨"fuel"⟩
  | n+1 => do
    match ← step P m with
    | .next next => run P next n
    | done => return done

end Reference.Owned
