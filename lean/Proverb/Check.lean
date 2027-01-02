/-
The ownership checker of chapter 13, sections "Contexts" and "Checking
statements", for the fragment of Syntax.lean.

The checker is a total function. It threads the symbolic store `G`, the
permission variables of the logical context `L`, the facts known, and the
holds in force.
-/
import Proverb.Foreign
import Proverb.GenericInstantiation
import Proverb.TypedPostcondition
import Proverb.ProofLoop
import Proverb.DeedSteps

namespace Proverb

/-- The content of a local or of one field (core.ctx.content). -/
inductive FC where
  /-- whole, described by a term -/
  | whole (t : Term)
  /-- a place of permission type that holds a permission of this type -/
  | held (ty : Ty)
  | moved
  deriving Repr, BEq, Inhabited

inductive Content where
  | flat (c : FC)
  | opened (fs : List (String × FC))
  deriving Repr, BEq, Inhabited

/-- Keep the opened shape even when every field is moved-out: consuming
the fields alone does not consume an explicit enclosing !Discard obligation.
`discardable` separately checks the remaining fields and parent obligation. -/
def Content.norm (c : Content) : Content := c

def FC.shapeEq : FC → FC → Bool
  | .whole _, .whole _ => true
  | .held a, .held b => a == b
  | .moved, .moved => true
  | _, _ => false

def Content.shapeEq (a b : Content) : Bool :=
  match a.norm, b.norm with
  | .flat x, .flat y => x.shapeEq y
  | .opened xs, .opened ys =>
      xs.length == ys.length && (xs.zip ys).all fun ((f, x), (g, y)) => f == g && x.shapeEq y
  | _, _ => false

/-- A hold in force (core.check.hold, core.check.accessor). -/
structure Hold where
  name : String
  /-- the mode of the path held, or of the accessor's result -/
  mode : Mode
  /-- the places the hold keeps, each with the mode it keeps it by -/
  keeps : List (Place × Mode)
  /-- Index values at acquisition, even if their source locals later change. -/
  indices : List (String × Term) := []
  permissions : List (String × Mode) := []
  /-- for a hold of a path: the path, which a hold of mode `&mut` writes
  back at its release -/
  path : Option Place := none
  /-- A projected hold keeps the identity of its selected constructor field at joins. -/
  payload : Option (String × Nat) := none
  /-- for a hold of an accessor call: its `final` facts, completed at the
  release with `final result` -/
  finals : List Term := []
  entered : Bool := false
  mutableLoan : Bool := false
  /-- the pinned deed, and the `exit` function it is passed to
  (core.check.enter.pinned) -/
  deed : Option (String × String) := none
  logical : List (Option String × Term) := []
  deriving Repr, BEq, Inhabited

/-- The symbolic state: the store `G`, the permission variables of `L`, the
facts known, and the holds in force. -/
structure Sym where
  G : List (String × Ty × Content) := []
  L : List (String × Ty) := []
  /-- Versioned logical values, independent of permission type indices. -/
  P : List (String × Term) := []
  /-- propositions known to hold; they are about terms, so a later write
  does not affect them (core.ctx.read) -/
  facts : List Term := []
  holds : List Hold := []
  /-- Open locals whose enclosing obligation was consumed, or not constructed yet. -/
  consumed : List String := []
  deriving Repr, Inhabited

/-- Agreement of two states at a join (core.check.join, values.open.join,
core.check.hold.exit). -/
def Sym.shapeEq (a b : Sym) : Bool :=
  a.G.length == b.G.length
  && a.G.all (fun (x,t,c) => match b.G.find? (fun (y,_,_) => x == y) with
    | some (_,u,d) => t == u && c.shapeEq d
    | none => false)
  && a.L.all (fun e => b.L.contains e) && b.L.all (fun e => a.L.contains e)
  && a.holds == b.holds
  && a.consumed == b.consumed

/-- State that is not part of the symbolic store. -/
structure Aux where
  fresh : Nat := 0
  breaks : List (String × Sym) := []
  conts : List (String × Sym) := []
  logicalResults : List Term := []
  deriving Inhabited

structure Env where
  prog : Program
  fn : FnDecl
  /-- permission variables borrowed from the caller -/
  borrowed : List String
  /-- the terms that name the parameters on entry -/
  paramTerms : List (String × Term)
  genericScope : Generics.Scope := {}

abbrev Chk := Except String

def err {α : Type} (s : String) : Chk α := .error s

def freshT (a : Aux) : Term × Aux := (.var s!"${a.fresh}", { a with fresh := a.fresh + 1 })

def Place.isStatic : Place → Bool
  | .stat _ | .elem (.stat _) _ | .range (.stat _) _ _ => true
  | _ => false

def holdOf (s : Sym) (x : String) : Option Hold := s.holds.find? (·.name == x)

/-- The mode a name is borrowed by: a parameter's, or a hold's. -/
def Env.modeOf (env : Env) (s : Sym) (x : String) : Option Mode :=
  match (env.fn.params.find? (·.name == x)).map (·.mode) with
  | some m => some m
  | none => (holdOf s x).map (·.mode)

partial def isCopy (prog : Program) : Ty → Bool
  | .int _ | .sint _ | .targetInt .. | .char | .float _ | .bool | .unit | .ptr _ | .fnPtr _ _ | .externFn _ _ => true
  | .named n | .indexed n _ =>
      match prog.struct? n, prog.enum? n with
      | some d, _ => d.copy
      | _, some d => d.copy
      | _, _ => false
  | .array t _ => isCopy prog t
  | .perm _ _ | .slice _ | .str => false
  | .param _ | .assoc .. => false
  | t@(.apply ..) => ((Generics.classes prog {} [] t).toOption.map (·.copy)).getD false

/-- core.ctx.own.cell: a type whose values may be discarded with no action. -/
partial def isPlain (prog : Program) : Ty → Bool
  | .int _ | .sint _ | .targetInt .. | .char | .float _ | .bool | .unit | .ptr _ | .fnPtr _ _ | .externFn _ _ => true
  | .named n | .indexed n _ =>
      match prog.struct? n, prog.enum? n with
      | some d, _ => d.plain
      | _, some d => d.plain
      | _, _ => false
  | .array t _ => isPlain prog t
  | .perm _ _ | .slice _ | .str => false
  | .param _ | .assoc .. => false
  | t@(.apply ..) => ((Generics.classes prog {} [] t).toOption.map (·.plain)).getD false

def permLinear (prog : Program) : Ty → Bool
  | .perm k _ => (prog.perms.lookup k).getD true
  | _ => false

def getLocal (s : Sym) (x : String) : Chk (Ty × Content) :=
  match s.G.lookup x with
  | some v => pure v
  | none => err s!"unknown local {x}"

def setLocal (s : Sym) (x : String) (c : Content) : Sym :=
  { s with G := s.G.map fun (y, t, c') => if y == x then (y, t, c) else (y, t, c') }

def fieldsOf (prog : Program) (ty : Ty) (scope : Option Generics.Scope := none)
    (siblings : List (String × Term) := []) : Chk (List (String × Ty)) := do
  let fs ← if siblings.isEmpty then Generics.fields prog ty
    else match Generics.structInfo prog ty siblings with
      | some d => pure d.fields
      | none => err "expected a struct declaration"
  match scope with
  | none => pure fs
  | some scope => fs.mapM fun (n,t) => do return (n,← Generics.normalize prog scope t)

def staticOf (prog : Program) (x : String) : Chk StaticDecl :=
  match prog.static? x with
  | none => err s!"unknown static {x}"
  | some d => if d.isMut then err s!"static mut {x} is not a place: its storage is reached through acquire" else pure d

/-- The type and content of the root of an element or range place. -/
def rootOf (prog : Program) (s : Sym) : Root → Chk (Ty × Content)
  | .loc x => getLocal s x
  | .stat x => do let d ← staticOf prog x; pure (d.ty, .flat (.whole d.init))

def elemTy : Ty → Chk Ty
  | .array t _ | .slice t => pure t
  | _ => err "an element of a value that is not an array or a slice"

def placeTy (prog : Program) (s : Sym) : Place → Chk Ty
  | .loc x => do let (t, _) ← getLocal s x; pure t
  | .field x f => do
      let (t, _) ← getLocal s x
      let fs ← fieldsOf prog t
      match fs.lookup f with
      | some ft => pure ft
      | none => err s!"no field {f} in {x}"
  | .elem r _ => do let (t, _) ← rootOf prog s r; elemTy t
  | .range r _ _ => do let (t, _) ← rootOf prog s r; let e ← elemTy t; pure (.slice e)
  | .stat x => do let d ← staticOf prog x; pure d.ty

/-- The term an index stands for: a whole integer local, or a literal. -/
def ixTerm (s : Sym) : Ix → Chk Term
  | .lit n => pure (.nat n)
  | .loc y => do
      let (ty, c) ← getLocal s y
      if ty != .int 32 && ty != .targetInt 32 false && ty != .targetInt 64 false then
        err s!"the index {y} is not an integer"
      else
      match c.norm with
      | .flat (.whole t) => pure t
      | _ => err s!"the index {y} is not whole"

def captureIndices (s : Sym) (places : List (Place × Mode)) : Chk (List (String × Term)) := do
  let mut captured := []
  for (p, _) in places do
    let indices := match p with
      | .elem _ i => [i]
      | .range _ lo hi => [lo, hi]
      | _ => []
    for i in indices do
      if let .loc name := i then
        unless (captured.lookup name).isSome do
          captured := (name, ← ixTerm s i) :: captured
  return captured

def heldIndex (captured : List (String × Term)) : Ix → Chk Term
  | .lit n => pure (.nat n)
  | .loc x => match captured.lookup x with
    | some t => pure t
    | none => err s!"index {x} missing from captured hold"

/-- The length of an array or slice whose content is `t`. -/
def lenTerm : Ty → Term → Chk Term
  | .array _ n, _ => pure (.nat n)
  | .slice _, t | .str, t => pure (Term.app (.const "len") t)
  | _, _ => err "the length of a value that is not an array or a slice"

def wholeRoot (prog : Program) (s : Sym) (r : Root) : Chk (Ty × Term) := do
  let (ty, c) ← rootOf prog s r
  match c.norm with
  | .flat (.whole t) => pure (ty, t)
  | _ => err s!"{r.name} is not whole"

/-- core.check.element: the bound of an element or range place. Returns the
content of the place and of its root. -/
def partTerm (prog : Program) (s : Sym) : Place → Chk (Term × Term)
  | .elem r i => do
      let (ty, t) ← wholeRoot prog s r
      let it ← ixTerm s i
      let n ← lenTerm ty t
      if !Term.provable s.facts (Term.mk2 "lt" it n) then
        err s!"cannot prove the index {repr it} of {r.name} is in bounds: {repr it} < {repr n}" else
      pure (Term.mk2 "index" t it, t)
  | .range r lo hi => do
      let (ty, t) ← wholeRoot prog s r
      let l ← ixTerm s lo
      let h ← ixTerm s hi
      let n ← lenTerm ty t
      if !(Term.provable s.facts (Term.mk2 "le" l h) && Term.provable s.facts (Term.mk2 "le" h n)) then
        err s!"cannot prove the range {repr l}..{repr h} of {r.name} is in bounds" else
      pure (Term.app (Term.app (Term.app (.const "slice") t) l) h, t)
  | _ => err "not an element or range place"

/-- The content of a place, for reading. A field of a whole struct reads as a
projection of the struct's term; an element of a whole array as its index. -/
def readFC (prog : Program) (s : Sym) : Place → Chk FC
  | .loc x => do
      let (_, c) ← getLocal s x
      match c.norm with
      | .flat fc => pure fc
      | .opened _ => err s!"{x} is open"
  | .field x f => do
      let (_, c) ← getLocal s x
      match c with
      | .flat (.whole t) => pure (.whole (t.proj f))
      | .flat .moved => pure .moved
      | .flat (.held _) => err s!"{x} is not a struct"
      | .opened fs =>
          match fs.lookup f with
          | some fc => pure fc
          | none => err s!"no field {f} in {x}"
  | .stat x => do let d ← staticOf prog x; pure (.whole d.init)
  | p => do let (t, _) ← partTerm prog s p; pure (.whole t)

/-- The content of a place that is about to be changed: a field of a whole
struct must be opened first (core.check.move), and an element, a range and
a static are never moved (core.check.element, core.check.static). -/
def ownFC (prog : Program) (s : Sym) : Place → Chk FC
  | .loc x => readFC prog s (.loc x)
  | .field x f => do
      let (_, c) ← getLocal s x
      match c with
      | .flat (.whole _) => err s!"{x} is whole: unpack it before changing {x}.{f}"
      | _ => readFC prog s (.field x f)
  | .stat x => err s!"static {x} is never moved or written"
  | p => err s!"an element or range, {repr p}, is never moved, assigned, taken from or put into"

/-- Replace the content of a place. A moved-out struct local is treated as
open with every field moved-out. -/
def setFC (prog : Program) (s : Sym) (p : Place) (c : FC) : Chk Sym :=
  match p with
  | .loc x => pure (setLocal s x (.flat c))
  | .field x f => do
      let (t, cur) ← getLocal s x
      let fs ← match cur with
        | .opened fs => pure fs
        | .flat .moved => do
            let decl ← fieldsOf prog t
            pure (decl.map fun (g, _) => (g, FC.moved))
        | _ => err s!"{x} is whole: unpack it before changing {x}.{f}"
      if (fs.lookup f).isNone then err s!"no field {f} in {x}" else
      pure (setLocal s x (.opened (fs.map fun (g, d) => if g == f then (g, c) else (g, d))))
  | _ => err s!"{repr p} is never the target of an assignment"

def Term.mentions (x : String) : Term → Bool
  | .var y => x == y
  | .app f a => Term.mentions x f || Term.mentions x a
  | _ => false

def Ty.mentions (x : String) : Ty → Bool
  | .perm _ i => Term.mentions x i
  | .indexed _ is => is.any (Term.mentions x)
  | _ => false

/-- core.check.call.part: after a part `p` of a place is passed by `&mut`
(or released from a hold of mode `&mut`), its content is `v`. A field of a
whole struct, an element and a range update the whole's term. -/
def updatePart (prog : Program) (s : Sym) (p : Place) (v : Term)
    (index : Ix → Chk Term := ixTerm s) : Chk Sym :=
  match p with
  | .loc x => do
      let (ty, content) ← getLocal s x
      let mut next := setLocal s x (.flat (.whole v))
      if let .flat (.whole old) := content then
        if ty.isUnsized then
          let before ← lenTerm ty old
          let after ← lenTerm ty v
          next := { next with facts := next.facts ++ [Term.mk2 "eq" after before] }
      pure next
  | .field x f => do
      let (ty, c) ← getLocal s x
      match c with
      | .flat (.whole t) => do
          discard <| fieldsOf prog ty
          if Generics.structDependsOn prog ty f then
            err s!"{x}.{f} is mentioned by another field's type: unpack {x} first" else
          pure (setLocal s x (.flat (.whole (Term.mk2 ("set." ++ f) t v))))
      | _ => setFC prog s p (.whole v)
  | .elem (.loc x) i => do
      let (_, t) ← wholeRoot prog s (.loc x)
      let it ← index i
      pure (setLocal s x (.flat (.whole (Term.app (Term.app (Term.app (.const "update") t) it) v))))
  | .range (.loc x) lo hi => do
      let (_, t) ← wholeRoot prog s (.loc x)
      let l ← index lo
      let h ← index hi
      pure (setLocal s x (.flat (.whole
        (Term.app (Term.app (Term.app (Term.app (.const "splice") t) l) h) v))))
  | _ => err s!"{repr p} is never changed"

/-- core.check.apart: whether two places may share storage, given what is
known. -/
def overlaps (s : Sym) (p q : Place) (rightIndex : Ix → Chk Term := ixTerm s) : Bool :=
  if p.root != q.root then false else
  let ix (i : Ix) : Option Term := (ixTerm s i).toOption
  let held (i : Ix) := (rightIndex i).toOption
  let prov (t : Term) := Term.provable s.facts t
  let lt (a b : Option Term) := match a, b with | some x, some y => prov (Term.mk2 "lt" x y) | _, _ => false
  let le (a b : Option Term) := match a, b with | some x, some y => prov (Term.mk2 "le" x y) | _, _ => false
  match p, q with
  | .field _ f, .field _ g => f == g
  | .elem _ i, .elem _ j =>
      !(match ix i, held j with | some x, some y => prov (Term.mk2 "ne" x y) | _, _ => false)
  | .elem _ i, .range _ lo hi => !(lt (ix i) (held lo) || le (held hi) (ix i))
  | .range _ lo hi, .elem _ i => !(lt (held i) (ix lo) || le (ix hi) (held i))
  | .range _ l1 h1, .range _ l2 h2 => !(le (ix h1) (held l2) || le (held h2) (ix l1))
  | _, _ => true

/-- core.check.hold: a use of `q` against a hold in force. A read is
allowed against a hold of mode `&`. -/
private def checkHeldAccess (s : Sym) (q : Place) (reading : Bool) (exitAnchor : Option String := none) : Chk Unit := do
  for h in s.holds do
    if h.mutableLoan && q.root == h.name && exitAnchor != some h.name then
      err s!"{h.name} may only be used by the exit of its mutable lending scope"
    for (p, m) in h.keeps do
      if overlaps s q p (heldIndex h.indices) then
        if m == .mut then
          err s!"{repr q} is held by &mut while {h.name} lasts, and is used only through {h.name}"
        else if !reading then
          err s!"{repr q} is held by & while {h.name} lasts, and is only read"

/-- Evaluating a projection reads its index locals, even when the projected
storage itself is a different root. A captured bound is never read again. -/
def holdCheck (s : Sym) (q : Place) (reading : Bool) (exitAnchor : Option String := none) : Chk Unit := do
  let indices := match q with
    | .elem _ i => [i]
    | .range _ lo hi => [lo, hi]
    | _ => []
  for index in indices do
    if let .loc name := index then checkHeldAccess s (.loc name) true
  checkHeldAccess s q reading exitAnchor

/-- The pinned deed named `k`, with the hold it belongs to. -/
def pinnedOf (s : Sym) (k : String) : Option Hold :=
  s.holds.find? fun h => match h.deed with
    | some (t, _) => t == k
    | none => false

def Env.paramMode (env : Env) (x : String) : Option Mode :=
  (env.fn.params.find? (·.name == x)).map (·.mode)

/-- core.check.move and core.check.copy. Returns the value's term and type. -/
def evalOp (env : Env) (s : Sym) : Operand → Chk (Term × Ty × Sym)
  | .integer bits signed value =>
      let widthOK := [8, 16, 32, 64, 128].contains bits
      let low : Int := if signed then -(2 ^ (bits - 1) : Int) else 0
      let high : Int := if signed then 2 ^ (bits - 1) else 2 ^ bits
      if !widthOK || value < low || value >= high then err "integer literal is outside its resolved type" else
      let t := if value < 0 then Term.app (.const "neg") (.nat value.natAbs) else .nat value.toNat
      pure (t, if signed then .sint bits else .int bits, s)
  | .targetInteger bits signed value =>
      let low : Int := if signed then -(2 ^ (bits - 1) : Int) else 0
      let high : Int := if signed then 2 ^ (bits - 1) else 2 ^ bits
      if ![32,64].contains bits || value < low || value >= high then
        err "integer literal is outside its resolved target integer type" else
      let t := if value < 0 then Term.app (.const "neg") (.nat value.natAbs) else .nat value.toNat
      pure (t, .targetInt bits signed, s)
  | .nat n => if n < 4294967296 then pure (.nat n, .int 32, s)
      else err "runtime integer literal is outside u32"
  | .char n =>
      if n ≤ 0x10FFFF && (n < 0xD800 || 0xE000 ≤ n) then pure (.nat n, .char, s)
      else err "character literal is not a Unicode scalar value"
  | .bool b => pure (.bool b, .bool, s)
  | .unit => pure (.const "()", .unit, s)
  | .fnAddr f => do
      -- core.check.fn-address
      let some d := env.prog.fn? f | err s!"unknown function {f}"
      if !(d.needs.isEmpty && d.needsP.isEmpty && d.gives.isEmpty && d.givesP.isEmpty
          && d.lparams.isEmpty && d.lresults.isEmpty && d.retMode == .val && d.typedPostcondition.isNone
          && !d.permissionStep && d.deedContract.isNone) then
        err s!"the address of {f}: a function pointer is taken only of a function with no contract and no logical parameter" else
      if env.prog.isEnter f || env.prog.isExit f then err s!"the address of {f}, a function of Scope" else
      let ty := if d.linkage == .internal
        then Ty.fnPtr (d.params.map fun p => (p.mode, p.ty)) d.ret
        else Ty.externFn (d.params.map fun p => (p.mode, p.ty)) d.ret
      pure (.const ("fn." ++ f), ty, s)
  | .fnInstance target => do
      let call ← Generics.resolveCall env.prog env.genericScope target
      let d := call.signature
      if call.logical || d.permissionStep || d.deedContract.isSome || !(d.needs.isEmpty && d.needsP.isEmpty && d.gives.isEmpty && d.givesP.isEmpty
          && d.lresults.isEmpty && d.retMode == .val && d.typedPostcondition.isNone) then
        err "a generic function pointer requires an ordinary function with no contract"
      if env.prog.isEnter call.implementation || env.prog.isExit call.implementation then
        err "the address of a function of Scope"
      let ty := Ty.fnPtr (d.params.map fun p => (p.mode,p.ty)) d.ret
      -- Different ordinary arguments can select different dictionary entries
      -- even when layouts coincide. A declaration name alone is not an entry.
      pure (.app (.const "fn.instance") (.const (reprStr target)),ty,s)
  | .copy p => do
      let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
      if !(← Generics.classes env.prog env.genericScope [] ty).copy then
        err s!"copy of a place whose type is not Copy" else
      holdCheck s p true
      match ← readFC env.prog s p with
      | .whole t => pure (t, ty, s)
      | _ => err s!"copy of a place that is not whole: {repr p}"
  | .move p => do
      let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
      if ty.isPerm then err "a permission place is not moved; use take" else
      if ty.isUnsized then err "a place of an unsized type is not moved" else
      if env.modeOf s p.root == some .shr then err s!"move out of a place held by &: {repr p}" else
      holdCheck s p false
      match ← ownFC env.prog s p with
      | .whole t => do
          let s' ← setFC env.prog s p .moved
          pure (t, ty, s')
      | _ => err s!"use of a place that is not whole: {repr p}"

def permissionAccess (s : Sym) (k : String) (mode : Mode) : Chk Unit :=
  if s.holds.any (fun h => h.permissions.any (fun (n,m) => n == k && (m != .shr || mode != .shr))) then
    err s!"permission {k} is kept by an accessor hold" else pure ()

def lookupPerm (s : Sym) (k : String) : Chk Ty :=
  match s.L.lookup k with
  | some t => pure t
  | none => err s!"no permission {k} in scope"

def stateTerm (s : Sym) (k : String) : Term := (s.P.lookup k).getD (.var ("#" ++ k))
def setStateTerm (s : Sym) (k : String) (v : Term) : Sym := { s with P := (k,v) :: s.P.filter (·.1 != k) }
def permTerm (s : Sym) (k : String) : Term := stateTerm s ("deed:" ++ k)
def setPermTerm (s : Sym) (k : String) (v : Term) : Sym := setStateTerm s ("deed:" ++ k) v
def placeKey (p : Place) : String := "place:" ++ reprStr p
def removePerm (s : Sym) (k : String) : Sym := { s with L := s.L.filter (·.1 != k), P := s.P.filter (·.1 != "deed:" ++ k) }

/-- Pass the permission arguments of a call or step (core.check.call,
core.check.step). The callee's logical parameters are found by matching the
needed types against the types held. A pinned deed is passed by value only
where `allow` names it (core.check.enter.pinned). -/
def passPerms (env : Env) (lps : List String) (m : List (String × Term)) (allow : Option String) :
    List Param → List LArg → Sym → List (String × Term) → Chk (Sym × List (String × Term))
  | [], [], s, b => pure (s, b)
  | pp :: ps, la :: ls, s, b => do
      let want := pp.ty.substIdx m
      let (k, mode) := match la with
        | .own k => (k, Mode.val)
        | .shr k => (k, Mode.shr)
        | .mut k => (k, Mode.mut)
      if mode != pp.mode then err s!"permission {k} is passed in the wrong mode" else
      if mode == .mut && env.fn.needs.any (fun p => p.name == k && p.mode == .shr) then err s!"permission {k} is borrowed by &" else
      permissionAccess s k mode
      let have_ ← lookupPerm s k
      match want.matchT lps have_ b with
      | none => err s!"permission {k} has type {repr have_}, but {repr want} is needed"
      | some b' =>
          if mode == .val && env.borrowed.contains k then
            err s!"permission {k} is borrowed and cannot be given away" else
          if mode == .val && (pinnedOf s k).isSome && allow != some k then
            err s!"{k} is the deed of the scope entered on {((pinnedOf s k).map (·.name)).getD ""}, and is passed by value only to its exit" else
          let s' := if mode == .val then removePerm s k else s
          passPerms env lps m allow ps ls s' ((pp.name, permTerm s k) :: b')
  | _, _, _, _ => err "wrong number of permission arguments"

def addPerm (s : Sym) (k : String) (t : Ty) : Chk Sym :=
  if (s.L.lookup k).isSome then err s!"permission name {k} is already in use"
  else pure { s with L := s.L ++ [(k, t)] }

def bindGives (m : List (String × Term)) : List (String × Ty) → List String → Sym → Chk Sym
  | [], [], s => pure s
  | (_, t) :: gs, b :: bs, s => do
      let s' ← addPerm s b (t.substIdx m)
      bindGives m gs bs s'
  | _, _, _ => err "wrong number of names for the permissions a call gives"

/-- The runtime arguments of a call. Returns the substitution for parameter
names, the places passed by `&mut`, and all places passed. -/
def passArgs (env : Env) (lps : List String) (exitAnchor : Option String := none) : List Param → List Arg → Sym → Aux →
    List (String × Term) → List Place → List Place →
    Chk (List (String × Term) × List Place × List Place × Sym × Aux)
  | [], [], s, a, m, muts, all => pure (m, muts, all, s, a)
  | pm :: ps, arg :: as, s, a, m, muts, all => do
      match arg with
      | .val o =>
          if pm.mode != .val then err s!"argument for {pm.name} must be borrowed" else
          let (t, ty, s') ← evalOp env s o
          -- a logical parameter of the callee is bound by the type of a value passed
          match pm.ty.matchT lps ty m with
          | none => err s!"argument for {pm.name} has the wrong type"
          | some m' => passArgs env lps exitAnchor ps as s' a ((pm.name, t) :: m') muts all
      | .shr p =>
          if pm.mode != .shr then err s!"argument for {pm.name} is not taken by &" else
          let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
          let some m' := pm.ty.matchT lps ty m | err s!"argument for {pm.name} has the wrong type"
          holdCheck s p true exitAnchor
          match ← readFC env.prog s p with
          | .whole t => passArgs env lps exitAnchor ps as s a ((pm.name, t) :: m') muts (p :: all)
          | _ => err s!"&{repr p}: the place is not whole"
      | .mut p =>
          if pm.mode != .mut then err s!"argument for {pm.name} is not taken by &mut" else
          if env.modeOf s p.root == some .shr then err s!"&mut of a place held by &" else
          let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
          let some m' := pm.ty.matchT lps ty m | err s!"argument for {pm.name} has the wrong type"
          holdCheck s p false
          match ← readFC env.prog s p with
          | .whole t => do
              let (v, a') := freshT a
              let s' ← updatePart env.prog s p v
              passArgs env lps exitAnchor ps as s' a' (("final " ++ pm.name, v) :: (pm.name, t) :: m') (p :: muts) (p :: all)
          | _ => err s!"&mut {repr p}: the place is not whole"
  | _, _, _, _, _, _, _ => err "wrong number of arguments"

/-- No place passed by `&mut` overlaps another argument (core.check.apart). -/
def noOverlap (s : Sym) (muts all : List Place) : Bool :=
  muts.all fun p => (all.filter fun q => overlaps s p q).length ≤ 1

def Term.hasFinal : Term → Bool
  | .var y => y.startsWith "final "
  | .app f a => Term.hasFinal f || Term.hasFinal a
  | _ => false

/-- How a call is made: by a call statement, as the head of a hold, or by
`enter`. -/
inductive CallKind where
  | plain | accessor | enter | permissionStep | typedRuntime
  deriving BEq

/-- core.check.call. Returns the result's term and type, and for an
accessor its `final` facts. -/
def scopedLogical (s : Sym) : List (String × Term) := s.holds.flatMap fun h => h.logical.filterMap fun (n, t) => n.map fun name => (name, t)

private def containsTypedLoop : Stmt → Bool
  | .loop .. => true
  | .seq a b => containsTypedLoop a || containsTypedLoop b
  | .caseE _ arms | .casePlace _ _ arms => containsTypedLoopArms arms
  | _ => false
where
  containsTypedLoopArms : Arms → Bool
    | .nil => false
    | .cons _ _ body rest => containsTypedLoop body || containsTypedLoopArms rest

def checkCall (env : Env) (s : Sym) (a : Aux) (f : String) (args : List Arg)
    (largs : List LArg) (binds : List String) (kind : CallKind := .plain)
    (instantiated : Option FnDecl := none) :
    Chk (Term × Ty × Sym × Aux × List Term) := do
  let some d := instantiated.orElse (fun _ => env.prog.fn? f) | err s!"unknown function {f}"
  if (d.typedPostcondition.bind (·.requirement)).isSome &&
      env.fn.typedPostcondition.isNone then
    err "call requires a checked typed requirement certificate"
  if d.permissionStep != (kind == .permissionStep) then
    err "an erased permission step must call a permission-step declaration"
  unless d.deedContract.isSome == (kind == .typedRuntime) do
    err "a typed deed signature needs typed call arguments"
  let bound := d.lparams ++ d.lresults ++ (d.params ++ d.needs).map (·.name) ++ d.gives.map (·.1)
  let d := Generics.substFn [] ((scopedLogical s).filter fun (name,_) => !bound.contains name) d
  if env.prog.isEnter f && kind != .enter then err s!"{f} implements Scope::enter and is called only by enter" else
  if kind == .accessor && d.retMode == .val then err s!"{f} is not an accessor; a hold is of a place or an accessor call" else
  if kind != .accessor && d.retMode != .val then err s!"{f} is an accessor and is called only as the head of a hold" else
  -- core.check.enter.pinned: `exit` takes the deed pinned to the place it is called on
  let exit ← if env.prog.isExit f then
      match args with
      | [.shr (.loc x)] =>
          match (holdOf s x).bind (·.deed) with
          | some (k, ex) =>
              if ex == f then pure (some (x, k)) else err s!"{f} is not the exit of the scope entered on {x}"
          | none => err s!"{f} implements Scope::exit and is called only on a place with an active scope"
      | _ => err s!"{f} implements Scope::exit and is called only on a held place"
    else pure none
  let allow := exit.map (·.2)
  if let some k := allow then
    unless largs.any (· == .own k) do err s!"{f} must consume the pinned deed {k}"
  let exitAnchor := if d.intrinsic == some .endMutableLifetime then
    match allow, args with
    | some _, [.shr (.loc x)] => some x
    | _, _ => none
  else none
  let (m, muts, all, s1, a1) ← passArgs env d.lparams exitAnchor d.params args s a [] [] []
  if !noOverlap s1 muts all then err s!"call of {f}: a place passed by &mut overlaps another argument" else
  let uses := largs.map fun la => match la with | .own k => (k,Mode.val) | .shr k => (k,Mode.shr) | .mut k => (k,Mode.mut)
  if uses.any (fun (k,m) => m != .shr && (uses.filter (fun (n,_) => n == k)).length > 1) then
    err "an exclusive permission argument aliases another argument" else
  let (s2, lb) ← passPerms env d.lparams m allow d.needs largs s1 []
  let s2 := match exit with
    | none => s2
    | some (x, _) => {s2 with holds := s2.holds.map fun h =>
        if h.name == x then {h with deed := none} else h}
  -- The typed deed checker has already verified the explicit live indices
  -- of the instance. Ordinary calls still determine their logical binders here.
  if kind != .typedRuntime && !(d.lparams.all fun x => ((lb ++ m).lookup x).isSome) then
    err s!"call of {f}: a logical parameter is not determined by the arguments passed" else
  -- each logical result is a fresh variable (core.check.call)
  let (lr, a2) := d.lresults.foldl (fun (acc, a) x => let (v, a') := freshT a; (acc ++ [(x, v)], a'))
    (([] : List (String × Term)), a1)
  let m2 := lr ++ lb ++ m
  for p in d.needsP do
    if !Term.provable s2.facts (p.substMany m2) then
      err s!"call of {f}: cannot prove {repr (p.substMany m2)}"
  let (r, a3) := freshT a2
  let m3 := ("result", r) :: m2
  let s3 ← bindGives m3 d.gives binds s2
  let (s3, pm, a3) := (d.needs.zip largs).foldl (fun (st, m, a) (pm, la) =>
    match la with
    | .mut k => let (v,a') := freshT a; (setPermTerm st k v, ("final " ++ pm.name,v)::m,a')
    | _ => (st,m,a)) (s3, ([] : List (String × Term)), a3)
  let (s3, gm, a3) := (d.gives.zip binds).foldl (fun (st, m, a) ((n,_),k) =>
    let (v,a') := freshT a; (setPermTerm st k v, (n,v)::m,a')) (s3, ([] : List (String × Term)), a3)
  let gp := d.givesP.map (·.substMany (gm ++ pm ++ m3))
  let (now, later) := if kind == .accessor then (gp.filter (!·.hasFinal), gp.filter (·.hasFinal)) else (gp, [])
  pure (r, d.ret.substIdx m3, { s3 with facts := s3.facts ++ now },
    {a3 with logicalResults := lr.map (·.2)}, later)

def checkOperands (env : Env) : List Ty → List Operand → Sym → Chk Sym
  | [], [], s => pure s
  | t :: ts, o :: os, s => do
      let (_, ty, s') ← evalOp env s o
      if ty != t then err "operand has the wrong type" else checkOperands env ts os s'
  | _, _, _ => err "wrong number of operands"

def evalOps (env : Env) : List Operand → Sym → Chk (List Term × List Ty × Sym)
  | [], s => pure ([], [], s)
  | o :: os, s => do
      let (t, ty, s1) ← evalOp env s o
      let (ts, tys, s2) ← evalOps env os s1
      pure (t :: ts, ty :: tys, s2)

private def evalLen (env : Env) (s : Sym) (a : Aux) (p : Place) (result : Ty) :
    Chk (Term × Ty × Sym × Aux) := do
  let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
  holdCheck s p true
  match ← readFC env.prog s p with
  | .whole t => do let n ← lenTerm ty t; pure (n, result, s, a)
  | _ => err s!"len of {repr p}: the place is not whole"

def evalR (env : Env) (s : Sym) (a : Aux) : RVal → Chk (Term × Ty × Sym × Aux)
  | .use o => do let (t, ty, s') ← evalOp env s o; pure (t, ty, s', a)
  | .unary op value => do
      let (x, ty, next) ← evalOp env s value
      match op with
      | .charCode =>
          if ty != .char then err "char_code requires a character" else
          let facts := next.facts ++ [Term.app (.const "unicodeScalar") x, Term.mk2 "le" x (.nat 0x10FFFF)]
          pure (x, .int 32, { next with facts }, a)
      | .charFrom =>
          if ty != .int 32 then err "char_from requires u32" else
          let ok := Term.provable next.facts
          let valid := ok (Term.app (.const "unicodeScalar") x) ||
            (ok (Term.mk2 "le" x (.nat 0x10FFFF)) &&
              (ok (Term.mk2 "lt" x (.nat 0xD800)) || ok (Term.mk2 "le" (.nat 0xE000) x)))
          if valid then pure (x, .char, next, a) else err "cannot prove the character code is a Unicode scalar value"
      | .floatFromBits =>
        match ty with
        | .int w =>
          if w == 32 || w == 64 then
            let f := match x with
              | .app (.const n) x => if n == s!"bits{w}" then x else .app (.const s!"float{w}") x
              | _ => .app (.const s!"float{w}") x
            pure (f, .float w, next, a)
          else err "float_from_bits requires u32 or u64"
        | _ => err "float_from_bits requires u32 or u64"
      | .floatToBits =>
        match ty with
        | .float w =>
          let bits := match x with
            | .app (.const n) b => if n == s!"float{w}" then b else .app (.const s!"bits{w}") x
            | _ => .app (.const s!"bits{w}") x
          pure (bits, .int w, next, a)
        | _ => err "float_to_bits requires a float"
  | .prim op x y => do
      let (tx, tyx, s1) ← evalOp env s x
      let (ty_, tyy, s2) ← evalOp env s1 y
      let typed := integerOp op
      let (base, bits, signed) := typed.getD (op, 32, false)
      let shift := base == "shl" || base == "shr" || base == "shl32" || base == "shr32"
      if (if shift && typed.isSome then tyy != .int 32 else tyx != tyy) then err s!"{op}: operands differ in type" else
      let numeric := match tyx with
        | .int w => [8,16,32,64,128].contains w
        | .sint w => [8,16,32,64,128].contains w
        | .targetInt w _ => [32,64].contains w
        | _ => false
      let res ← if ["eq", "lt", "ne"].contains op && (numeric || tyx == .bool || tyx == .char) then pure Ty.bool
        else if typed.isSome then
          if tyx == (if signed then .sint bits else .int bits) || tyx == .targetInt bits signed then pure tyx
          else err s!"{op}: unsupported primitive or operand type"
        else match op, tyx with
          | "add", .int 32 | "sub", .int 32 | "mul", .int 32 | "div", .int 32
          | "mod", .int 32 | "shl32", .int 32 | "shr32", .int 32 => pure (.int 32)
          | "band", .int 32 | "bor", .int 32 | "bxor", .int 32 => pure (.int 32)
          | "band", .bool | "bor", .bool | "bxor", .bool => pure Ty.bool
          | _, _ => err s!"{op}: unsupported primitive or operand type"
      if (base == "div" || base == "mod") && !Term.provable s2.facts (Term.mk2 "ne" ty_ (.nat 0)) then
        err "division: the divisor is not known to be non-zero" else
      if base == "mod" && signed &&
          !(Term.provable s2.facts (Term.mk2 "ne" tx (Term.ofInt (-(2 ^ (bits - 1) : Int)))) ||
            Term.provable s2.facts (Term.mk2 "ne" ty_ (Term.ofInt (-1)))) then
        err "remainder: cannot exclude signed minimum with divisor minus one" else
      if shift && !Term.provable s2.facts (Term.mk2 "lt" ty_ (.nat bits)) then
        err s!"shift: the count is not known to be less than {bits}" else
      let result := Term.mk2 op tx ty_
      let s2 := if base == "mod" && !signed then { s2 with facts := s2.facts ++ [Term.mk2 "lt" result ty_] } else s2
      let s2 := if base == "sub" && !signed then { s2 with facts := s2.facts ++ [Term.mk2 "le" result tx] } else s2
      pure (result, res, s2, a)
  | .call f args largs binds => do
      let (r, ty, s1, a1, _) ← checkCall env s a f args largs binds
      pure (r, ty, s1, a1)
  | .instance target args largs binds => do
      let call ← Generics.resolveCall env.prog env.genericScope target
      if call.logical then err "a logical member is called in the logical context, not as a runtime value"
      let signature := {call.signature with lparams := []}
      let (r,ty,s1,a1,_) ← checkCall env s a call.implementation args largs binds .plain (some signature)
      pure (r,ty,s1,a1)
  | .construct ty fs => do
      let ty := ty.substIdx (scopedLogical s)
      Generics.wellFormed env.prog env.genericScope ty
      let ty ← Generics.normalize env.prog env.genericScope ty
      let some d := Generics.structInfo env.prog ty | err "construction requires a struct type"
      let expected ← fieldsOf env.prog ty (some env.genericScope)
      if expected.any (fun (_,t) => t.isPerm) || !d.invariants.isEmpty then
        err "permissions and invariants require field initialization followed by pack"
      if expected.map (·.1) != fs.map (·.1) then err "generic struct fields do not match"
      let s' ← checkOperands env (expected.map (·.2)) (fs.map (·.2)) s
      let (v,a') := freshT a
      pure (v,ty,s',a')
  | .variant ty name args => do
      let ty := ty.substIdx (scopedLogical s)
      Generics.wellFormed env.prog env.genericScope ty
      let ty ← Generics.normalize env.prog env.genericScope ty
      let .apply n ts ls := ty | err "a generic variant needs an enum application"
      let some d := env.prog.genericEnums.find? (·.definition.name == n) | err s!"unknown generic enum {n}"
      let some fields := d.definition.variants.lookup name | err s!"unknown variant {name}"
      let types := (d.parameters.map (·.name)).zip ts
      let indices := d.indices.zip ls
      let fields ← (fields.map (Generics.subst types indices)).mapM (Generics.normalize env.prog env.genericScope)
      let s' ← checkOperands env fields args s
      let (v,a') := freshT a
      pure (v,ty,s',a')
  | .struct n fields => do
      let some d := env.prog.struct? n | err s!"unknown struct {n}"
      if d.sharedReference || d.mutableReference then err s!"{n} has a sealed runtime representation" else
      if d.fields.any (fun (_, t) => t.isPerm) || !d.invariants.isEmpty then
        err s!"{n} holds a permission: initialize its fields one by one, then pack" else
      if d.fields.map (·.1) != fields.map (·.1) then err s!"{n}: fields do not match" else
      let s' ← checkOperands env (d.fields.map (·.2)) (fields.map (·.2)) s
      let (v, a') := freshT a
      pure (v, .named n, s', a')
  | .enum n v args => do
      let some d := env.prog.enum? n | err s!"unknown enum {n}"
      let some tys := d.variants.lookup v | err s!"{n} has no variant {v}"
      let s' ← checkOperands env tys args s
      let (t, a') := freshT a
      pure (t, .named n, s', a')
  | .array os => do
      let (ts, tys, s1) ← evalOps env os s
      match tys with
      | [] => err "an array value with no elements has no type in this model"
      | t :: rest =>
          if rest.any (· != t) then err "the elements of an array value differ in type" else
          pure (ts.foldl Term.app (.const "arr"), .array t ts.length, s1, a)
  | .emptyArray elem => do
      let elem := elem.substIdx (scopedLogical s)
      let t ← Generics.normalize env.prog env.genericScope elem
      pure (.const "arr", .array t 0, s, a)
  | .arrayRepeat elem count => do
      if count == 0 then err "array repetition needs a positive count"
      let (v, t, s') ← evalOp env s elem
      if count > 1 && !(← Generics.classes env.prog env.genericScope [] t).copy then err "a repeated element is not Copy"
      pure (Term.mk2 "arrRepeat" v (.nat count), .array t count, s', a)
  | .len p =>
      let result := env.prog.pointerBits.map (Ty.targetInt · false) |>.getD (.int 32)
      evalLen env s a p result
  | .callPtr o args => do
      -- core.check.call-pointer
      let (_, ty, s1) ← evalOp env s o
      match ty with
      | .fnPtr ps ret => do
          let params := (ps.zip (List.range ps.length)).map fun ((m, t), i) => ({ name := s!"#{i}", mode := m, ty := t } : Param)
          let (_, muts, all, s2, a1) ← passArgs env [] none params args s1 a [] [] []
          if !noOverlap s2 muts all then err "call through a pointer: a place passed by &mut overlaps another argument" else
          let (r, a2) := freshT a1
          pure (r, ret, s2, a2)
      | .externFn _ _ => err "a value of an extern fn type is not called in the core (trust.abi.call)"
      | _ => err "call through a value that is not a function pointer"

/-- Keep what two states agree on; name the rest afresh. -/
def mergeFC (x y : FC) (a : Aux) : FC × Aux :=
  match x, y with
  | .whole t, .whole u => if t == u then (x, a) else let (v, a') := freshT a; (.whole v, a')
  | _, _ => (x, a)

def mergeFields : List (String × FC) → List (String × FC) → Aux → List (String × FC) × Aux
  | (f, x) :: xs, (_, y) :: ys, a =>
      let (c, a1) := mergeFC x y a
      let (rest, a2) := mergeFields xs ys a1
      ((f, c) :: rest, a2)
  | xs, _, a => (xs, a)

def mergeG : List (String × Ty × Content) → List (String × Ty × Content) → Aux →
    List (String × Ty × Content) × Aux
  | (x, t, c) :: xs, (_, _, d) :: ys, a =>
      let (c', a1) := match c.norm, d.norm with
        | .flat p, .flat q => let (r, a') := mergeFC p q a; (Content.flat r, a')
        | .opened ps, .opened qs => let (r, a') := mergeFields ps qs a; (Content.opened r, a')
        | c0, _ => (c0, a)
      let (rest, a2) := mergeG xs ys a1
      ((x, t, c') :: rest, a2)
  | xs, _, a => (xs, a)

/-- Whole/moved joins of owned, unborrowed plain locals lose availability. -/
def unavailableAtJoin (env : Env) (left right : Sym) : List String :=
  left.G.filterMap fun (x, ty, c) => do
    let some (y,_,d) := right.G.find? (fun (y,_,_) => x == y) | none
    let owned := env.modeOf left x == none || env.modeOf left x == some .val
    let unheld := !(left.holds ++ right.holds).any fun h =>
      h.name == x || h.keeps.any (fun (p, _) => p.root == x)
    let mismatch := match c, d with
      | .flat (.whole _), .flat .moved | .flat .moved, .flat (.whole _) => true
      | _, _ => false
    if x == y && owned && unheld && isPlain env.prog ty && mismatch then some x else none

def makeUnavailable (s : Sym) (xs : List String) : Sym :=
  { s with G := s.G.map fun (x, t, c) => (x, t, if xs.contains x then .flat .moved else c) }

/-- Join two states that both continue (core.check.join). -/
def joinSym (env : Env) (what : String) (x y : Sym) (a : Aux) : Chk (Sym × Aux) :=
  let unavailable := unavailableAtJoin env x y
  let x := makeUnavailable x unavailable
  let y := makeUnavailable y unavailable
  if !x.shapeEq y then err s!"{what}: the branches leave places, permissions or holds in different states" else
  let aligned := x.G.filterMap fun (n,_,_) => y.G.find? (fun (m,_,_) => n == m)
  let (g, a') := mergeG x.G aligned a
  let (ps,a') := x.P.foldl (fun (out,a) (k,v) =>
    if y.P.lookup k == some v then (out ++ [(k,v)],a)
    else let (w,a') := freshT a; (out ++ [(k,w)],a')) (([] : List (String × Term)),a')
  pure ({ x with G := g, P := ps, facts := x.facts.filter y.facts.contains }, a')

def joinOpt (env : Env) (what : String) (x y : Option Sym) (a : Aux) : Chk (Option Sym × Aux) :=
  match x, y with
  | some sx, some sy => do let (s, a') ← joinSym env what sx sy a; pure (some s, a')
  | some sx, none => pure (some sx, a)
  | none, sy => pure (sy, a)

def joinFold (env : Env) (what : String) : Sym → List Sym → Aux → Chk (Sym × Aux)
  | acc, [], a => pure (acc, a)
  | acc, s :: rest, a => do
      let (st, a') ← joinSym env what acc s a
      joinFold env what st rest a'

def joinAll (env : Env) (what : String) : List Sym → Aux → Chk (Option Sym × Aux)
  | [], a => pure (none, a)
  | s :: rest, a => do
      let (st, a') ← joinFold env what s rest a
      pure (some st, a')

/-- The locals whose content differs between a loop's entry and one of its
back edges. -/
def varying (entry back : Sym) : List String :=
  entry.G.filterMap fun (x,_,c) => match back.G.find? (fun (y,_,_) => x == y) with
    | some (_,_,d) => if c.norm == d.norm then none else some x
    | none => some x

def freshenLocals (xs : List String) : List (String × Ty × Content) → Aux →
    List (String × Ty × Content) × Aux
  | [], a => ([], a)
  | (x, t, c) :: rest, a =>
      let (c', a1) :=
        if xs.contains x then
          match c.norm with
          | .flat (.whole _) => let (v, a') := freshT a; (Content.flat (.whole v), a')
          | c0 => (c0, a)
        else (c, a)
      let (rest', a2) := freshenLocals xs rest a1
      ((x, t, c') :: rest', a2)

/-- A local that may go out of scope: moved-out, of plain type, or open with
every field moved-out or of plain type. -/
def discardable (prog : Program) (ty : Ty) (c : Content) (consumed : Bool := false) : Bool :=
  let enclosing := ((Generics.structInfo prog ty).map (·.linear)).getD false
  if enclosing && !consumed && (match c with | .opened _ => true | _ => false) then false else
  isPlain prog ty ||
  match c.norm with
  | .flat .moved => true
  | .opened fs =>
      match Generics.structInfo prog ty with
      | some d => fs.all fun (f, fc) =>
          fc == .moved || (match fc, d.fields.lookup f with
            | .whole _, some ft => isPlain prog ft
            | _, _ => false)
      | none => false
  | _ => false

/-- The content term of each whole local, for a proposition written with
local names. -/
def localTerms (s : Sym) : List (String × Term) :=
  ((s.L.filter (fun (k,_) => !(s.holds.any (fun h => h.permissions.contains (k,.mut))))).map fun (k,_) => (k,permTerm s k)) ++
    (s.G.filterMap fun (x, _, c) =>
      match c.norm with
      | .flat (.whole t) => some (x, t)
      | _ => none) ++ scopedLogical s

/-- The same exit obligations apply to a returned value and a yielded place. -/
private def finishReturn (env : Env) (s1 : Sym) (t : Term) (ty : Ty)
    (gives : List String) : Chk Unit := do
  if ty != env.fn.ret then err "the returned value has the wrong type" else
  let m := ("result", t) :: env.paramTerms
  let rec give : List (String × Ty) → List String → Sym → Chk Sym
    | [], [], s => pure s
    | (_, gt) :: gs, k :: ks, s => do
        let have_ ← lookupPerm s k
        if have_ != gt.substIdx m then
          err s!"returned permission {k} has type {repr have_}, not {repr (gt.substIdx m)}" else
        if env.borrowed.contains k then err s!"permission {k} is borrowed and cannot be returned" else
        give gs ks (removePerm s k)
    | _, _, _ => err "wrong number of returned permissions"
  let s2 ← give env.fn.gives gives s1
  let finals := s2.G.filterMap fun (x, _, c) =>
    match env.paramMode x, c.norm with
    | some .mut, .flat (.whole t) => some ("final " ++ x, t)
    | _, _ => none
  let given := (env.fn.gives.zip gives).map fun ((n,_),k) => (n,permTerm s1 k)
  let pf := (env.fn.needs.filter (·.mode == .mut)).map fun p => ("final " ++ p.name,permTerm s2 p.name)
  for p in env.fn.givesP do
    if !Term.provable s2.facts (p.substMany (given ++ pf ++ finals ++ m)) then
      err s!"at return, cannot prove {repr (p.substMany (finals ++ m))}"
  for (x, ty, c) in s2.G do
    match env.paramMode x with
    | some .shr | some .mut =>
        match c.norm with
        | .flat (.whole _) => pure ()
        | _ => err s!"at return, the borrowed parameter {x} is not whole"
    | _ =>
        if discardable env.prog ty c (s2.consumed.contains x) then pure ()
        else err s!"at return, {x} still holds a value that cannot be discarded"
  for (k, ty) in s2.L do
    if env.borrowed.contains k then pure ()
    else if permLinear env.prog ty then err s!"at return, the linear permission {k} is still held"
    else pure ()
  for k in env.borrowed do
    if (s2.L.lookup k).isNone then err s!"at return, the borrowed permission {k} is gone"

def checkReturn (env : Env) (s : Sym) (o : Operand) (gives : List String) : Chk Unit := do
  if env.fn.retMode != .val then err "an accessor must return a place"
  if let some h := s.holds.head? then
    err s!"at return, the hold {h.name} is still in force (core.check.hold.exit)"
  let (t, ty, s1) ← evalOp env s o
  finishReturn env s1 t ty gives

private def checkReturnedPlace (env : Env) (s : Sym) (p : Place) (gives : List String) :
    Chk Unit := do
  let mode := env.fn.retMode
  unless mode != .val do err "an accessor result is required"
  if let .loc alias := p then
    if let some h := holdOf s alias then
      if h.payload.isSome then
        let [(.loc parent, kept)] := h.keeps | err "payload return requires a parameter"
        unless kept == mode && env.paramMode parent == some mode && s.holds.all (fun other =>
          other.payload.isSome && other.mode == mode && other.keeps == h.keeps) do
          err "payload return requires sibling holds of one shared parameter"
        let ty ← placeTy env.prog s p
        let .whole t ← readFC env.prog s p | err "the returned payload is not whole"
        -- These binders alias storage owned by the caller. Retiring the
        -- frame removes the aliases without consuming any of the fields.
        let locals := s.G.filter fun entry => (holdOf s entry.1).isNone
        return ← finishReturn env { s with G := locals, holds := [] } t ty gives
  unless mode == .shr && (match p with | .loc _ | .field .. | .elem (.loc _) _ => true | _ => false) && env.paramMode p.root == some .shr do
    err "the returned place must be rooted in a shared parameter"
  unless s.holds.isEmpty do err "passing an outstanding hold is not yet supported"
  let ty ← placeTy env.prog s p
  let .whole t ← readFC env.prog s p | err "the returned place is not whole"
  finishReturn env s t ty gives

/-- Check access at discriminator capture. No payload or lasting alias is created. -/
def borrowedCaseDecl (env : Env) (s : Sym) (mode : Mode) (p : Place) : Chk EnumDecl := do
  if mode == .val then err "a borrowed case requires & or &mut"
  if mode == .mut && (p.isStatic || env.modeOf s p.root == some .shr) then
    err "a mutable case requires an exclusively accessible place"
  holdCheck s p (mode == .shr)
  let .whole _ ← readFC env.prog s p | err "a borrowed case requires a whole place"
  let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
  let some d := Generics.enumInfo env.prog ty | err "a borrowed case requires an enum"
  return d

/-- Decide ownership for this arm after selecting its tag. Value case operands
were already evaluated. A place case may move the original only here. -/
def enumArmState (env : Env) (s : Sym) (subject : Option (CaseAccess × Place))
    (tag : String) (binds : List String) (fields : List Ty) : Chk Sym := do
  match subject with
  | some (.borrow .shr, _) | some (.borrow .val, _) =>
      unless binds.isEmpty do err s!"borrowed case arm {tag}: payload aliases are not represented"
      return s
  | some (.shareBound, place) | some (.borrow .mut, place) =>
      if binds.isEmpty then return s
      unless binds.length == fields.length do err s!"arm {tag}: wrong number of names"
      let mode := if subject.any (fun s => s.1 == .mut) then Mode.mut else Mode.shr
      let keeps := [(place, mode)]
      let indices ← captureIndices s keeps
      let mut holds := s.holds
      for (name, field) in binds.zipIdx do
        if (s.G.lookup name).isSome || holds.any (·.name == name) then
          err s!"arm {tag}: payload hold {name} is already declared"
        holds := holds ++ [{ name, mode, keeps, indices, payload := some (tag, field) }]
      return { s with holds }
  | some (.moveBound, place) =>
      if binds.isEmpty then return s
      unless binds.length == fields.length do err s!"arm {tag}: wrong number of names"
      let (_, _, moved) ← evalOp env s (.move place)
      return moved
  | none =>
      unless binds.length == fields.length do err s!"arm {tag}: wrong number of names"
      return s

/-- The arm names of a `case`; an arm that binds names is not an arm of a
branch on a bool. -/
def armNames : Arms → List String
  | .nil => []
  | .cons v [] _ rest => v :: armNames rest
  | .cons _ _ _ rest => "" :: armNames rest

def declareLocal (s : Sym) (x : String) (t : Ty) (c : Content) : Chk Sym :=
  if (s.G.lookup x).isSome then err s!"{x} is already declared"
  else pure { s with G := s.G ++ [(x, t, c)] }

private def checkAccessor (env : Env) (s : Sym) (a : Aux) (x : String) (d : FnDecl)
    (args : List Arg) (largs : List LArg) (binds : List String) : Chk (Option Sym × Aux) := do
  let (r, ty, s1, a1, finals) ← checkCall env s a d.name args largs binds .accessor (some d)
  let keeps := args.filterMap fun arg => match arg with
    | .shr p => some (p, Mode.shr)
    | .mut p => some (p, Mode.mut)
    | .val _ => none
  let permissions := largs.filterMap fun a => match a with
    | .shr k => some (k, Mode.shr) | .mut k => some (k, Mode.mut) | _ => none
  let s2 ← declareLocal s1 x ty (.flat (.whole r))
  pure (some { s2 with holds := s2.holds ++ [{ name := x, mode := d.retMode, keeps := keeps, indices := ← captureIndices s keeps, permissions := permissions, finals := finals }] }, a1)

private def checkEnter (env : Env) (s : Sym) (a : Aux) (v x : String)
    (fn : FnDecl) (finish : String) (names : List String) : Chk (Option Sym × Aux) := do
  let some h := holdOf s x | err s!"enter: {x} is not a held place"
  if h.mode != .shr then err s!"enter: {x} is held by &mut; a scope is entered on a place held by &"
  if h.entered then err s!"enter: the scope of {x} has already been entered"
  let (keys, binds) ←
    if names.length == fn.gives.length then pure ([],names)
    else if names.length == fn.gives.length + fn.lresults.length then
      pure (names.take fn.lresults.length, names.drop fn.lresults.length)
    else err "enter: wrong number of result names"
  if !keys.Nodup || keys.any (fun k => ((scopedLogical s).lookup k).isSome) then
    err "enter: a logical result name is already bound"
  let some deed := binds.getLast? | err "enter: the deed is not named"
  let (r,ty,s1,a1,_) ← checkCall env s a fn.name [.shr (.loc x)] [] binds .enter (some fn)
  let mutableLoan := fn.intrinsic == some .beginMutableLifetime
  let (s1, a1, keeps) ← if mutableLoan then do
    let some (.loc parent) := h.path | err "mutable lending requires a direct exclusive parent hold"
    let some parentHold := holdOf s parent | err "mutable lending requires an exclusive parent hold"
    if parentHold.mode != .mut then err "mutable lending requires an exclusive parent hold"
    if s.holds.any (fun other => other.name != x && other.keeps.any
        (fun (p, _) => p.root == parent || p.root == x)) then
      err "another hold overlaps the mutable lending scope"
    -- The live reference has exclusive access. The parent retains its
    -- extent, and its old content gives no fact about the restored value.
    let (unknown, a2) := freshT a1
    let s2 ← updatePart env.prog s1 (.loc parent) unknown
    pure (s2, a2, [(.loc parent, .mut)])
  else pure (s1, a1, h.keeps)
  let s2 ← declareLocal s1 v ty (.flat (.whole r))
  let hs := s2.holds.map fun g => if g.name == x then
    { g with entered := true, keeps := keeps, mutableLoan := mutableLoan, deed := some (deed,finish)
             logical := a1.logicalResults.zipIdx |>.filterMap fun (key,i) =>
               let name := keys[i]?
               if name.isSome || mutableLoan || fn.intrinsic == some .beginSharedLifetime then
                 some (name, key)
               else none }
    else g
  pure (some {s2 with holds := hs}, a1)

private def checkAssign (env : Env) (s : Sym) (p : Place)
    (rhs : Unit → Chk (Term × Ty × Sym × Aux)) : Chk (Option Sym × Aux) := do
  let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
  if ty.isPerm then err "a permission place is not assigned; use put" else
  if env.modeOf s p.root == some .shr then err s!"assignment to a place held by &" else
  holdCheck s p false
  match ← ownFC env.prog s p with
  | .moved => do
      let (t, rty, s1, a1) ← rhs ()
      -- a local declared with type `_` takes the type of its first value;
      -- this is how a value whose type mentions a fresh key gets a local
      let infer := ty == .named "_" && p == .loc p.root
      let s1 := if infer then
        { s1 with G := s1.G.map fun (y, t0, c) => if y == p.root then (y, rty, c) else (y, t0, c) }
        else s1
      if !infer && rty != ty then err s!"assignment to {repr p}: wrong type" else
      -- the target is checked again: the right side may not have filled it
      match ← readFC env.prog s1 p with
      | .moved => do
          let s2 ← setFC env.prog s1 p (.whole t)
          let s2 := match p with
            | .loc x => { s2 with consumed := s2.consumed.filter (· != x) }
            | _ => s2
          pure (some s2, a1)
      | _ => err s!"assignment to {repr p}: the place is not moved-out"
  | _ => err s!"assignment to {repr p}: the place is not moved-out"

mutual

/-- `D; J; G; L |- s`. The result is the state after `s`, or `none` when no
path through `s` reaches its end. `heads` is `J`: the entry state of each
enclosing loop. -/
def checkStmt (env : Env) (heads : List (String × Sym)) :
    Stmt → Sym → Aux → Chk (Option Sym × Aux)
  | .skip, s, a => pure (some s, a)
  | .seq x y, s, a => do
      match ← checkStmt env heads x s a with
      | (some s1, a1) => checkStmt env heads y s1 a1
      | (none, a1) => pure (none, a1)
  | .var x t, s, a => do
      Generics.checkTargetWidth t
      if !env.prog.genericFns.isEmpty || !env.prog.genericStructs.isEmpty ||
          !env.prog.genericEnums.isEmpty || !env.prog.traits.isEmpty ||
          !env.prog.genericPermissions.isEmpty then
        Generics.wellFormed env.prog env.genericScope t
      let t ← Generics.normalize env.prog env.genericScope (t.substIdx (scopedLogical s))
      unless env.prog.genericPermissions.isEmpty do Generics.checkRuntimeType env.prog t
      if t.isUnsized then err s!"{x}: a local of an unsized type is not declared (core.ctx.unsized)" else
      let s1 ← declareLocal s x t (.flat .moved)
      let linear := (Generics.structInfo env.prog t).map (·.linear) |>.getD false
      pure (some { s1 with consumed := if linear then s1.consumed ++ [x] else s1.consumed }, a)
  | .assign p r, s, a => checkAssign env s p (fun _ => evalR env s a r)
  | .step g largs binds, s, a => do
      let (_, _, s1, a1, _) ← checkCall env s a g [] largs binds .permissionStep
      pure (some s1, a1)
  | .stepInstance target largs binds, s, a => do
      let .function .. := target | err "a permission step requires a free declaration"
      let call ← Generics.resolveCall env.prog env.genericScope target
      if call.logical then err "a pure logical declaration is not a permission step"
      let signature := {call.signature with lparams := []}
      let (_, _, s1, a1, _) ← checkCall env s a call.implementation [] largs binds .permissionStep (some signature)
      pure (some s1, a1)
  | .deedStep (.snapshot name ty), s, a | .deedStep (.captureSnapshot name ty _), s, a => do
      let (_, actual, _) ← evalOp env s (.copy (.loc name))
      unless actual == ty do err "deed snapshot type does not match its place"
      pure (some s, a)
  | .deedStep (.return_ ..), s, a => do
      unless env.fn.permissionStep && env.fn.deedContract.isSome do
        err "a logical deed return belongs to an erased permission step"
      checkReturn env s .unit []
      pure (none, a)
  | .deedStep (.runtimeReturn value ..), s, a => do
      if env.fn.permissionStep || env.fn.deedContract.isNone then
        err "a runtime deed return needs an ordinary typed deed signature"
      checkReturn env s value []
      pure (none, a)
  | .deedStep (.runtimeCall p name args _ _ _), s, a => do
      if env.fn.permissionStep then
        err "this body needs an ordinary deed-call context"
      checkAssign env s p fun _ => do
        let (value,ty,next,a,_) ← checkCall env s a name args [] [] .typedRuntime
        return (value,ty,next,a)
  | .deedStep (.runtimeCallInstance p target args _ _ _), s, a => do
      if env.fn.permissionStep then
        err "this body needs an ordinary deed-call context"
      checkAssign env s p fun _ => do
        let call ← Generics.resolveCall env.prog env.genericScope target
        if call.logical then err "a runtime deed call needs an ordinary declaration"
        let (value,ty,next,a,_) ← checkCall env s a call.implementation args [] []
          .typedRuntime (some call.signature)
        return (value,ty,next,a)
  | .deedStep _, s, a => pure (some s, a)
  | .logicalIf _ yes no, s, a => do
      unless env.fn.permissionStep && env.fn.deedContract.isSome do
        err "a logical condition requires a typed erased charter body"
      let (yesEnds, a) ← checkStmt env heads yes s a
      let (noEnds, a) ← checkStmt env heads no s a
      unless yesEnds.isNone && noEnds.isNone do
        err "a terminal logical charter condition must return on both branches"
      pure (none, a)
  | .take k p, s, a => do
      holdCheck s p false
      match ← ownFC env.prog s p with
      | .held ty => do
          let s1 ← setFC env.prog s p .moved
          let s2 ← addPerm s1 k ty
          pure (some (setPermTerm s2 k (stateTerm s (placeKey p))), a)
      | _ => err s!"take from {repr p}: the place does not hold a permission"
  | .put p k, s, a => do
      let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
      if !ty.isPerm then err s!"put into {repr p}: not a permission place" else
      permissionAccess s k .val
      let kty ← lookupPerm s k
      if env.borrowed.contains k then err s!"permission {k} is borrowed and cannot be stored" else
      if (pinnedOf s k).isSome then err s!"{k} is the deed of a scope and is never put in a place" else
      holdCheck s p false
      match ← ownFC env.prog s p with
      | .moved => do
          -- a field's declared type mentions its siblings; it is checked at pack
          let ok := match p with
            | .loc _ => kty == ty
            | _ => true
          if !ok then err s!"put into {repr p}: the permission has type {repr kty}" else
          let s1 ← setFC env.prog s p (.held kty)
          pure (some (setStateTerm (removePerm s1 k) (placeKey p) (permTerm s k)), a)
      | _ => err s!"put into {repr p}: the place is not moved-out"
  | .unpack x, s, a => do
      holdCheck s (.loc x) false
      if env.modeOf s x == some .shr && (holdOf s x).isSome then err s!"unpack {x}: it is held by &" else
      let (ty, c) ← getLocal s x
      match c with
      | .flat .moved => do
          let decl ← fieldsOf env.prog ty (some env.genericScope)
          pure (some (setLocal s x (.opened (decl.map fun (f, _) => (f, .moved)))), a)
      | .flat (.whole t) => do
          let decl ← fieldsOf env.prog ty (some env.genericScope)
          let sibs := decl.map fun (f, _) => (f, t.proj f)
          let instantiated ← fieldsOf env.prog ty (some env.genericScope) sibs
          let fs := instantiated.map fun (f, ft) =>
            if ft.isPerm then (f, FC.held ft) else (f, FC.whole (t.proj f))
          let inv := ((Generics.structInfo env.prog ty [] sibs).map (·.invariants)).getD []
          let s := { s with facts := s.facts ++ inv }
          let s1 := decl.foldl (fun st (f,ft) => if ft.isPerm then setStateTerm st (placeKey (.field x f)) (t.proj f) else st) s
          pure (some (setLocal s1 x (.opened fs)), a)
      | _ => err s!"unpack {x}: the place is not whole"
  | .destruct x, s, a => do
      if env.modeOf s x != none && env.modeOf s x != some .val then
        err s!"destruct {x}: a borrowed enclosing value cannot be consumed" else
      holdCheck s (.loc x) false
      let (ty, c) ← getLocal s x
      match c with
      | .flat (.whole t) => do
          let decl ← fieldsOf env.prog ty (some env.genericScope)
          let sibs := decl.map fun (f, _) => (f, t.proj f)
          let instantiated ← fieldsOf env.prog ty (some env.genericScope) sibs
          let fs := instantiated.map fun (f, ft) =>
            if ft.isPerm then (f, FC.held ft) else (f, FC.whole (t.proj f))
          let inv := ((Generics.structInfo env.prog ty [] sibs).map (·.invariants)).getD []
          let s := { s with facts := s.facts ++ inv }
          let s1 := decl.foldl (fun st (f,ft) => if ft.isPerm then setStateTerm st (placeKey (.field x f)) (t.proj f) else st) s
          pure (some { setLocal s1 x (.opened fs) with consumed := s.consumed ++ [x] }, a)
      | _ => err s!"destruct {x}: the place is not whole"
  | .pack x, s, a => do
      let (ty, c) ← getLocal s x
      match c with
      | .opened fs => do
          let sibs := fs.filterMap fun (f, fc) => match fc with
            | .whole t => some (f, t)
            | _ => none
          let decl ← fieldsOf env.prog ty (some env.genericScope) sibs
          for (f, ft) in decl do
            match fs.lookup f with
            | some (.whole _) => if ft.isPerm then err s!"pack {x}: field {f} holds no permission"
            | some (.held hty) =>
                if hty != ft then
                  err s!"pack {x}: field {f} holds {repr hty}, but {repr ft} is needed"
            | _ => err s!"pack {x}: field {f} is moved-out"
          let states := fs.filterMap fun (f,fc) => match fc with | .held _ => some (f,stateTerm s (placeKey (.field x f))) | _ => none
          let inv := ((Generics.structInfo env.prog ty [] (sibs ++ states)).map (·.invariants)).getD []
          for q in inv do
            if !Term.provable s.facts q then err s!"pack {x}: a proof field is not restored"
          let (v, a1) := freshT a
          let snapshots := fs.filterMap fun (f, fc) => match fc with | .held _ => some (f,stateTerm s (placeKey (.field x f))) | _ => none
          let known := (sibs ++ snapshots).map fun (f, t) => Term.mk2 "eq" (v.proj f) t
          pure (some { setLocal s x (.flat (.whole v)) with facts := s.facts ++ known, consumed := s.consumed.filter (· != x) }, a1)
      | _ => err s!"pack {x}: the place is not open"
  | .caseE o arms, s, a => do
      let (c, ty, s0) ← evalOp env s o
      match ty with
      | .bool =>
          -- a branch on a bool: each arm knows c === true, or c === false
          let names := armNames arms
          if !(names.length == 2 && names.contains "true" && names.contains "false") then
            err "case on a bool has exactly the arms true and false, with no names bound" else
          let (outs, a1) ← checkBoolArms env heads c arms s0 a
          joinAll env "case" outs a1
      | _ =>
          match Generics.enumInfo env.prog ty with
          | some d =>
              let (outs, a1) ← checkArms env heads d none [] arms s0 a
              joinAll env "case" outs a1
          | none => err "case on a value that is not an enum or a bool"
  | .casePlace mode p arms, s, a => do
      let d ← borrowedCaseDecl env s mode.inspection p
      let (outs, a1) ← checkArms env heads d (some (mode,p)) [] arms s a
      joinAll env "case" outs a1
  | .loop l body, s, a => do
      -- First pass: find the locals the body changes.
      let (r1, a1) ← checkStmt env ((l, s) :: heads) body s { a with conts := [] }
      let backs1 := (a1.conts.filter (·.1 == l)).map (·.2) ++ r1.toList
      let vs := (backs1.map (varying s)).flatten
      -- Second pass: check the body knowing nothing about those locals.
      let (g, a0) := freshenLocals vs s.G { a with conts := [] }
      let (ps,a0) := s.P.foldl (fun (out,a) (k,v) =>
        if backs1.any (fun b => b.P.lookup k != some v) then
          let (w,a') := freshT a; (out ++ [(k,w)],a')
        else (out ++ [(k,v)],a)) (([] : List (String × Term)),a0)
      let entry : Sym := { s with G := g, P := ps }
      let (r2, a2) ← checkStmt env ((l, entry) :: heads) body entry a0
      let backs2 := (a2.conts.filter (·.1 == l)).map (·.2) ++ r2.toList
      for b in backs2 do
        if !entry.shapeEq b then
          err s!"loop {l}: an iteration leaves places, permissions or holds in a different state" else
        if !((varying entry b).all vs.contains) then
          err s!"loop {l}: the state does not settle (limit of this model)"
      let outs := (a2.breaks.filter (·.1 == l)).map (·.2)
      -- a `continue` of an enclosing loop met in this body goes on to that loop
      let a3 : Aux := { a2 with breaks := a2.breaks.filter (·.1 != l) ++ a.breaks.filter (·.1 == l), conts := a2.conts.filter (·.1 != l) ++ a.conts }
      joinAll env s!"loop {l}" outs a3
  | .brk l, s, a =>
      if (heads.lookup l).isNone then err s!"break {l}: no such loop"
      else pure (none, { a with breaks := (l, s) :: a.breaks })
  | .cont l, s, a =>
      if (heads.lookup l).isNone then err s!"continue {l}: no such loop"
      else pure (none, { a with conts := (l, s) :: a.conts })
  | .ret o gives, s, a => do
      checkReturn env s o (if env.fn.deedContract.isSome then [] else gives)
      pure (none, a)
  | .returnPlace p gives, s, a => do
      checkReturnedPlace env s p gives
      pure (none, a)
  | .eliminateFalse, _, a =>
      if env.fn.typedPostcondition.isSome then pure (none, a)
      else err "elimination of False requires a checked body certificate"
  | .abort, _, a => pure (none, a)
  | .let_ _ p, s, a =>
      let q := p.substMany (localTerms s)
      if Term.provable s.facts q then pure (some { s with facts := s.facts ++ [q] }, a)
      else err s!"cannot prove {repr q}"
  | .end_ x, s, a => do
      let (ty, c) ← getLocal s x
      if (env.modeOf s x).isSome && env.modeOf s x != some .val then
        err s!"end {x}: a borrowed parameter or a held name does not leave scope" else
      holdCheck s (.loc x) false
      if discardable env.prog ty c (s.consumed.contains x) then
        pure (some { s with G := s.G.filter (·.1 != x), consumed := s.consumed.filter (· != x) }, a)
      else err s!"end {x}: it still holds a value that cannot be discarded"
  | .drop p, s, a => do
      let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
      if !(← Generics.classes env.prog env.genericScope [] ty).discard then
        err "drop requires Discard evidence"
      if env.modeOf s p.root == some .shr then err "drop through a shared borrow"
      holdCheck s p false
      match ← ownFC env.prog s p with
      | .whole _ => do
        let s' ← setFC env.prog s p .moved
        pure (some s',a)
      | _ => err "drop requires a whole value"
  | .hold x m p, s, a => do
      -- core.check.hold
      if m == .val then err s!"hold {x}: a hold is by & or &mut" else
      let ty ← Generics.normalize env.prog env.genericScope (← placeTy env.prog s p)
      if m == .mut && env.modeOf s p.root == some .shr then err s!"hold {x}: &mut of a place held by &" else
      if m == .mut && p.isStatic then err s!"hold {x}: a static is never held by &mut" else
      holdCheck s p (m == .shr)
      match ← readFC env.prog s p with
      | .whole t => do
          let s1 ← declareLocal s x ty (.flat (.whole t))
          pure (some { s1 with holds := s1.holds ++ [{ name := x, mode := m, keeps := [(p, m)], indices := ← captureIndices s [(p,m)], path := some p }] }, a)
      | _ => err s!"hold {x}: {repr p} is not whole"
  | .holdCall x f args largs binds, s, a => do
      let some d := env.prog.fn? f | err s!"unknown function {f}"
      checkAccessor env s a x d args largs binds
  | .holdCallInstance x target args largs binds, s, a => do
      let call ← Generics.resolveCall env.prog env.genericScope target
      if call.logical then err "a logical declaration cannot yield a runtime place"
      checkAccessor env s a x {call.signature with lparams := []} args largs binds
  | .release x, s, a => do
      -- core.check.release
      let some h := holdOf s x | err s!"release {x}: no hold of that name is in force"
      if s.holds.any (fun g => g.name != x && g.keeps.any (fun (q, _) => q.root == x)) then
        err s!"release {x}: another hold still keeps it" else
      if let some (k, _) := h.deed then
        err s!"release {x}: the scope entered on {x} has not been exited; its deed {k} is still held"
      for (_, key) in h.logical do
        if let .var name := key then
          let live := s.G.any fun (y,ty,c) => y != x && (match c.norm with
            | .flat .moved => false
            | _ => (Generics.indexVariables ty).contains name)
          if live || s.L.any (fun (_,ty) => (Generics.indexVariables ty).contains name) then
            err s!"release {x}: a value or permission still carries the scope's key"
      let (_, c) ← getLocal s x
      let content ← match c.norm with
        | .flat (.whole t) => pure (some t)
        | _ => if h.mode == .mut then err s!"release {x}: the place is not whole" else pure none
      let s1 := { s with G := s.G.filter (·.1 != x), holds := s.holds.filter (·.name != x) }
      let some t := (if h.mode == .mut then content else none) | pure (some s1, a)
      if h.payload.isSome then
        let [(p, .mut)] := h.keeps | err "invalid exclusive payload origin"
        -- The arm may have changed any of its bound fields. A fresh parent
        -- version prevents entry-value facts from proving claims after release.
        let (latest, a1) := freshT a
        let s2 ← updatePart env.prog s1 p latest (heldIndex h.indices)
        pure (some s2, a1)
      else if let some p := h.path then
        let s2 ← updatePart env.prog s1 p t (heldIndex h.indices)
        pure (some s2, a)
      else
        pure (some { s1 with facts := s1.facts ++ h.finals.map (·.substMany [("final result", t)]) }, a)
  | .enter v f x binds, s, a => do
      let some (_, ex) := env.prog.scopes.find? (·.1 == f) | err s!"enter: {f} does not implement Scope::enter"
      let some fn := env.prog.fn? f | err s!"unknown function {f}"
      checkEnter env s a v x fn ex binds
  | .enterInstance v enter exit x binds, s, a => do
      let .function start _ _ := enter | err "scope entry requires a free declaration"
      let .function finish _ _ := exit | err "scope exit requires a free declaration"
      if !env.prog.scopes.contains (start,finish) then
        err "the enter and exit instances belong to different scopes"
      let call ← Generics.resolveCall env.prog env.genericScope enter
      discard <| Generics.resolveCall env.prog env.genericScope exit
      checkEnter env s a v x {call.signature with lparams := []} finish binds

/-- Each declared variant must occur exactly once among the arms of a `case`. -/
def checkArms (env : Env) (heads : List (String × Sym)) (d : EnumDecl) (subject : Option (CaseAccess × Place)) (seen : List String) :
    Arms → Sym → Aux → Chk (List Sym × Aux)
  | .nil, _, a => if seen.length == d.variants.length then pure ([], a) else err s!"case on {d.name}: a variant has no arm"
  | .cons v binds body rest, s, a => do
      let some tys := d.variants.lookup v | err s!"{d.name} has no variant {v}"
      if seen.contains v then err s!"case on {d.name}: duplicate arm {v}" else
      let selected ← enumArmState env s subject v binds tys
      let rec bind : List String → List Ty → Sym → Aux → Sym × Aux
        | x :: xs, t :: ts, s, a =>
            let (tv, a') := freshT a
            bind xs ts { s with G := s.G ++ [(x, t, .flat (.whole tv))] } a'
        | _, _, s, a => (s, a)
      let (s1, a1) := bind binds tys selected a
      let (r, a2) ← checkStmt env heads body s1 a1
      let (others, a3) ← checkArms env heads d subject (v :: seen) rest s a2
      pure (r.toList ++ others, a3)

/-- The arms of a branch on a bool whose value is `c`. -/
def checkBoolArms (env : Env) (heads : List (String × Sym)) (c : Term) :
    Arms → Sym → Aux → Chk (List Sym × Aux)
  | .nil, _, a => pure ([], a)
  | .cons v _ body rest, s, a => do
      let fact := if v == "true" then c else c.not_
      let (r, a1) ← checkStmt env heads body { s with facts := s.facts ++ [fact] } a
      let (others, a2) ← checkBoolArms env heads c rest s a1
      pure (r.toList ++ others, a2)

end

/-- Direct shared projections have no open edits, transferred holds or
release-time obligations. More general bodies need restoration certificates. -/
private def emptyCallResult (name : String) : Stmt → Bool
  | .caseE (.move (.loc x)) .nil => x == name
  | .seq s .skip | .seq .skip s => emptyCallResult name s
  | _ => false

private def payloadReturn (names : List String) : Stmt → Bool
  | .returnPlace (.loc alias) _ => names.contains alias
  | .seq (.var x _) (.seq (.assign (.loc y) (.call ..)) rest)
  | .seq (.var x _) (.seq (.assign (.loc y) (.instance ..)) rest) => x == y && emptyCallResult x rest
  | .seq s .skip | .seq .skip s => payloadReturn names s
  | _ => false

private def payloadReturns : Arms → Bool
  | .nil => true
  | .cons _ names body rest => payloadReturn names body && payloadReturns rest

private def directProjection : Stmt → Bool
  | .returnPlace .. => true
  | .casePlace .shareBound (.loc _) arms => payloadReturns arms
  | .seq s .skip | .seq .skip s => directProjection s
  | .caseE _ (.cons "true" [] yes (.cons "false" [] no .nil)) =>
    directProjection yes && directProjection no
  | _ => false

private def projectionPrefix : Stmt → Bool
  | .skip | .var .. | .drop .. | .end_ .. | .assign .. => true
  | .seq a b => projectionPrefix a && projectionPrefix b
  | _ => false

private def boundProjection (names : List String) : Stmt → Bool
  | .seq a .skip => boundProjection names a
  | .seq a b => payloadReturn names (.seq a b) || (projectionPrefix a && boundProjection names b)
  | body => payloadReturn names body

mutual
  private def exclusiveProjection (parent : String) : Stmt → Bool
    | .casePlace .mut (.loc p) arms => p == parent && unaryProjectionArms parent arms
    | .seq s .skip => exclusiveProjection parent s
    | .seq a b => projectionPrefix a && exclusiveProjection parent b
    | _ => false

  /-- Without a bound payload the arm retains the whole parent. It may
  replace the parent and obtain the return place by dispatching again. -/
  private def unaryProjectionArms (parent : String) : Arms → Bool
    | .nil => true
    | .cons _ names body rest =>
      names.length ≤ 1 && (boundProjection names body ||
        (names.isEmpty && exclusiveProjection parent body)) && unaryProjectionArms parent rest
end

/-- A function definition (core.syntax.functions). -/
def checkFn (prog : Program) (f : FnDecl) (genericScope : Generics.Scope := {})
    (kernelEnvironment : Option Lean.Environment := none) : Chk Unit := do
  let f ← Generics.normalizeSignature prog genericScope f
  checkForeign prog f
  for p in f.params do
    if p.ty.isUnsized && p.mode == .val then err s!"parameter {p.name}: a value of an unsized type is not passed by value"
  if prog.isEnter f.name && prog.isExit f.name then err s!"{f.name} implements both enter and exit"
  match f.body with
  | none =>
      if f.trusted.isSome then
        if let some signature := f.deedContract then
          DeedSteps.checkDeclaration kernelEnvironment prog genericScope signature
  | some body => do
      DeedSteps.check kernelEnvironment prog genericScope f.deedContract
        (f.typedPostcondition.isSome && f.trusted.isNone && f.intrinsic.isNone &&
          !f.permissionStep && !prog.isEnter f.name && !prog.isExit f.name) body
      let direct := match f.retMode, f.params with
        | .mut, params => match params.filter (·.mode != .val) with
          | [param] => param.mode == .mut && exclusiveProjection param.name body &&
              f.givesP.isEmpty && f.gives.isEmpty && f.needs.isEmpty
          | _ => false
        | .shr, params => directProjection body && params.all (·.mode != .mut)
        | _, _ => false
      if f.retMode != .val && !(direct && !f.ret.isUnsized &&
          f.lresults.isEmpty &&
          (f.params.map (·.name)).Nodup &&
          f.needs.all (·.mode != .mut) && !f.givesP.any Term.hasFinal) then
        err "this accessor body requires a restoration certificate" else
      if f.params.any (·.ty.isPerm) then err "a permission is not a runtime parameter" else
      let pt := (f.params ++ f.needs).map fun p => (p.name, Term.var ("#" ++ p.name))
      let g := f.params.map fun p => (p.name, p.ty, Content.flat (.whole (.var ("#" ++ p.name))))
      let l := f.needs.map fun p => (p.name, p.ty.substIdx pt)
      let env : Env := {
        prog := prog, fn := f,
        borrowed := (f.needs.filter (·.mode != .val)).map (·.name),
        paramTerms := pt, genericScope }
      match ← checkStmt env [] body { G := g, L := l, P := f.needs.map (fun p => ("deed:" ++ p.name, Term.var ("#" ++ p.name))), facts := f.needsP.map (·.substMany pt) } {} with
      | (some _, _) => err "control reaches the end of the function without a return"
      | (none, _) => pure ()

def checkStatics (prog : Program) : Chk Unit := do
  for d in prog.statics do
    -- static.class: a static holds no permission and no linear value
    if d.ty == .str then
      match d.init with
      | .bytes _ => if d.isMut then err "a text literal is immutable"
      | _ => err "a text static needs a UTF-8 literal"
    else if !isPlain prog d.ty then err s!"static {d.name}: its type is not plain"

/-- Certificate components never replace runtime ownership/type or callee
admission below. Only actual loops select the independently derived loop VC. -/
private def checkTypedBody (env : Lean.Environment) (prog : Program) (f : FnDecl)
    (parameters : List TypeParameter) (bounds : List TraitApplication) : Chk Unit := do
  if f.body.any containsTypedLoop then
    let some post := f.typedPostcondition | err "missing typed loop postcondition"
    ProofLoop.check env prog.logicalDefinitions f post prog.fns parameters prog.genericFns prog bounds
  else
    TypedPostcondition.check env prog.logicalDefinitions prog.fns f parameters prog.genericFns prog bounds

private def checkTrust (f : FnDecl) : Chk Unit := do
  match f.trusted with
  | some reason =>
    if reason.toList.all Char.isWhitespace || f.body.isSome || f.typedPostcondition.isSome then
      err s!"{f.name}: a trusted declaration needs a reason and no checked body"
  | none =>
    if f.body.isNone && f.linkage == .internal then
      err s!"{f.name}: a function with no body must be marked trusted"

private def aliveStake (key : Term) : Ty :=
  .perm "Deed" (.app (.const "std::lifetime::exclusive stake") key)

def deadLifetime (key : Term) : Term := .app (.const "std::lifetime::Dead") key

private def referencePointee (prog : Program) (ty : Ty) (mutable : Bool := false) : Option (Term × Ty) := do
  let key ← match ty with
    | .apply _ [_] [k] | .indexed _ [k] => some k
    | .apply _ [] keys => keys.getLast?
    | _ => none
  let shape ← Generics.structInfo prog ty
  if shape.mutableReference != mutable || shape.sharedReference == mutable ||
      shape.copy == mutable || !shape.plain || shape.linear ||
      !shape.invariants.isEmpty then none else
  match shape.fields with
  | [("pointer", .ptr t)] => some (key,t)
  | _ => none

private def pairedIntrinsic (prog : Program) (name : String) (enter : Bool) (mutable : Bool := false) : Bool :=
  let peers := prog.scopes.filterMap (fun (start,finish) =>
    if enter && start == name then some finish
    else if !enter && finish == name then some start else none)
  let expected := if mutable then
    if enter then Intrinsic.endMutableLifetime else Intrinsic.beginMutableLifetime
    else if enter then Intrinsic.endSharedLifetime else Intrinsic.beginSharedLifetime
  let valid := fun peer =>
    let fn := (prog.fn? peer).orElse fun _ =>
      (prog.genericFns.find? (·.definition.name == peer)).map (·.definition)
    fn.bind (·.intrinsic) == some expected
  !peers.isEmpty && (!enter || peers.length == 1) && peers.all valid

def sharedReferent (reference : Term) : Term := .app (.const "$held referent") reference

private def checkIntrinsic (prog : Program) (f : FnDecl) (scope : Generics.Scope := {}) : Chk Unit := do
  let some binding := f.intrinsic | return ()
  let invalid := s!"{f.name}: invalid signature for the runtime binding"
  let [param] := f.params | err invalid
  let expectedMode := match binding with
    | .borrowSharedRef => Mode.shr
    | .borrowMutableRef => Mode.mut
    | _ => Mode.val
  if f.trusted.isNone || f.linkage != .internal || f.retMode != expectedMode ||
      !f.needsP.isEmpty || f.typedPostcondition.isSome then err invalid
  let result := Term.var "result"
  let argument := Term.var param.name
  let provesExactly := fun expected => f.givesP.isEmpty || f.givesP == [expected]
  let valid ← match binding with
    | .readSharedRef => do
      let [deed] := f.needs | err invalid
      let some (key,pointee) := referencePointee prog param.ty | err invalid
      let classes ← Generics.classes prog scope [] pointee
      pure (param.mode == .val && deed.mode == .shr && deed.ty == aliveStake key &&
        f.ret == pointee && f.gives.isEmpty && f.lresults.isEmpty && classes.copy &&
        provesExactly (Term.mk2 "eq" result (sharedReferent argument)))
    | .borrowSharedRef => do
      let [deed] := f.needs | err invalid
      let some (key,pointee) := referencePointee prog param.ty | err invalid
      pure (param.mode == .val && deed.mode == .shr && deed.ty == aliveStake key &&
        f.ret == pointee && f.gives.isEmpty && f.lresults.isEmpty &&
        provesExactly (Term.mk2 "eq" result (sharedReferent argument)))
    | .freezeMutableRef => do
      let some (key,pointee) := referencePointee prog param.ty true | err invalid
      let some (outKey,outPointee) := referencePointee prog f.ret | err invalid
      pure (param.mode == .val && key == outKey && pointee == outPointee &&
        f.needs.isEmpty && f.gives.isEmpty && f.lresults.isEmpty && f.givesP.isEmpty)
    | .borrowMutableRef => do
      let [deed] := f.needs | err invalid
      let some (key,pointee) := referencePointee prog param.ty true | err invalid
      pure (param.mode == .mut && deed.mode == .shr && deed.ty == aliveStake key &&
        f.ret == pointee && f.gives.isEmpty && f.lresults.isEmpty && f.givesP.isEmpty)
    | .beginMutableLifetime => do
      let [key] := f.lresults | err invalid
      let [(_,deed)] := f.gives | err invalid
      let some (index,pointee) := referencePointee prog f.ret true | err invalid
      pure (pairedIntrinsic prog f.name true true &&
        param.mode == .shr && param.ty == pointee && index == .var key &&
        deed == aliveStake index && f.lparams.isEmpty && f.needs.isEmpty &&
        f.givesP.isEmpty)
    | .endMutableLifetime => do
      let [deed] := f.needs | err invalid
      let .perm _ (.app _ key) := deed.ty | err invalid
      pure (pairedIntrinsic prog f.name false true &&
        param.mode == .shr && deed.mode == .val && deed.ty == aliveStake key &&
        f.ret == .unit && f.gives.isEmpty && f.lresults.isEmpty &&
        (f.givesP.isEmpty || f.givesP == [deadLifetime key]))
    | .beginSharedLifetime => do
      let [key] := f.lresults | err invalid
      let [(_,deed)] := f.gives | err invalid
      let some (index,pointee) := referencePointee prog f.ret | err invalid
      pure (pairedIntrinsic prog f.name true &&
        param.mode == .shr && param.ty == pointee && index == .var key &&
        deed == aliveStake index && f.lparams.isEmpty && f.needs.isEmpty &&
        provesExactly (Term.mk2 "eq" (sharedReferent result) argument))
    | .endSharedLifetime => do
      let [deed] := f.needs | err invalid
      let .perm _ (.app _ key) := deed.ty | err invalid
      pure (pairedIntrinsic prog f.name false &&
        param.mode == .shr && deed.mode == .val && deed.ty == aliveStake key &&
        f.ret == .unit && f.gives.isEmpty && f.lresults.isEmpty &&
        (f.givesP.isEmpty || f.givesP == [deadLifetime key]))
  if !valid then err invalid

namespace PermissionStepCallGraph


inductive Body where
  | function (name : String)
  | defaultBody (traitName name : String)
  | implementation (owner name : String)
  deriving Inhabited, BEq, Repr

def memberDefault (program : Program) (traitName name : String) : Option Body :=
  if program.traits.any (fun trait =>
      trait.name == traitName && trait.members.any (fun member =>
        member.definition.name == name && member.definition.body.isSome)) then
    some (.defaultBody traitName name)
  else none

def memberOverride (name : String) (implementation : ImplDecl) : Option Body :=
  if implementation.members.any (fun member => member.definition.name == name) then
    some (.implementation implementation.name name)
  else none

def targets (program : Program) (scope : Generics.Scope) :
    CallTarget → Except String (List Body)
  | .function name _ _ => pure [.function name]
  | target@(.member application name _ _) => do
    let resolved ← Generics.resolveCall program scope target
    unless resolved.logical && resolved.signature.permissionStep do
      throw "a permission step must call another permission step"
    match ← Generics.evidence program scope application with
    | .implementation selection =>
      let some body := (memberOverride name selection.implementation).orElse
          (fun _ => memberDefault program application.name name)
        | throw "missing charter body"
      pure [body]
    | .bound =>
      -- Check the declared default even if no current implementation inherits it.
      let overrides := program.impls.filterMap fun implementation =>
        if implementation.application.name == application.name then
          memberOverride name implementation
        else none
      return (memberDefault program application.name name).toList ++ overrides

abbrev Graph := List (Body × List Body)

def visit (graph : Graph) (body : Body) (path checked : List Body) :
    Nat → Except String (List Body)
  | 0 => throw "cyclic erased permission steps"
  | depth + 1 => do
    if checked.contains body then return checked
    if path.contains body then throw "cyclic erased permission steps"
    let some calls := graph.lookup body | throw "missing charter body"
    let checked ← calls.foldlM (fun known callee => visit graph callee (body :: path) known depth) checked
    return body :: checked

def check (graph : Graph) : Except String Unit := do
  discard <| graph.foldlM (fun checked (body, _) => visit graph body [] checked (graph.length + 1)) []

end PermissionStepCallGraph

private inductive CharterRequest where
  | named (name : String)
  | instance_ (target : CallTarget)
  deriving Inhabited

/-- Runtime operations cannot be hidden in a body erased at its call. -/
private def permissionStepCallees : Stmt → Option (List CharterRequest)
  | .deedStep (.call name ..) => some [.named name]
  | .deedStep (.callInstance (.function name ..) ..) => some [.named name]
  | .deedStep (.callInstance target@(.member ..) ..) => some [.instance_ target]
  | .deedStep (.snapshot ..) | .deedStep (.captureSnapshot ..)
  | .deedStep (.runtimeCall ..) | .deedStep (.runtimeCallInstance ..)
  | .deedStep (.runtimeReturn ..) => none
  | .skip | .let_ .. | .ret .unit _ | .deedStep _ => some []
  | .step name _ _ => some [.named name]
  | .stepInstance (.function name _ _) _ _ => some [.named name]
  | .logicalIf _ yes no => (· ++ ·) <$> permissionStepCallees yes <*> permissionStepCallees no
  | .seq left right => (· ++ ·) <$> permissionStepCallees left <*> permissionStepCallees right
  | _ => none

private def charterEdges (prog : Program) (scope : Generics.Scope)
    (body : Option Stmt) (name : String) : Chk (List PermissionStepCallGraph.Body) := do
  let some requests := body.elim (some []) permissionStepCallees
    | err s!"{name}: unsupported operation in an erased permission step"
  let edges ← requests.mapM fun request => match request with
    | .named name => pure [PermissionStepCallGraph.Body.function name]
    | .instance_ target => PermissionStepCallGraph.targets prog scope target
  return edges.flatten

private def checkCharterMember (prog : Program) (member : GenericFnDecl)
    (parentIndices : List String) (declared : Bool) : Chk Unit := do
  let f := member.definition
  let some signature := f.deedContract | return
  let executionKind := if f.permissionStep then
      member.logical && f.params.isEmpty && f.ret == .unit && f.typedPostcondition.isNone
    else !member.logical
  unless executionKind && f.linkage == .internal &&
      f.retMode == .val && f.trusted.isNone &&
      f.needs.isEmpty && f.gives.isEmpty && f.needsP.isEmpty && f.givesP.isEmpty &&
      f.intrinsic.isNone && f.lparams.isEmpty && f.lresults.isEmpty &&
      signature.indexInputs == parentIndices &&
      (parentIndices.isEmpty || f.permissionStep) &&
      !signature.hasRecordInputs && signature.recordGives.isEmpty &&
      !(signature.needs.isEmpty && signature.gives.isEmpty && signature.results.isEmpty) &&
      prog.traits.any (·.charter) && (declared || f.body.isSome) do
    err s!"{f.name}: invalid typed charter member"

private def checkPermissionSteps (prog : Program) : Chk Unit := do
  let fns := prog.fns ++ prog.genericFns.map (·.definition)
  for f in fns do
    if let some signature := f.deedContract then
      unless (fns.filter (·.name == f.name)).length == 1 do
        err "typed permission step call needs a unique free function"
      let admissible := (f.body.isSome && f.trusted.isNone) ||
        (f.permissionStep && f.body.isNone && f.trusted.isSome)
      let indexedInputs := !signature.indexInputs.isEmpty &&
        signature.indexInputs.length < signature.domains.length
      unless admissible &&
          (signature.indexInputs.isEmpty ||
            ((f.permissionStep || signature.hasRecordInputs || !signature.recordGives.isEmpty || indexedInputs) &&
              prog.genericFns.any (·.definition.name == f.name))) &&
          f.needs.isEmpty && f.gives.isEmpty && f.needsP.isEmpty && f.givesP.isEmpty &&
          f.lparams == signature.indexInputs && f.lresults.isEmpty &&
          !(signature.needs.isEmpty && !signature.hasRecordInputs &&
            signature.results.isEmpty && signature.gives.isEmpty && signature.recordGives.isEmpty &&
            !indexedInputs) do
        err s!"{f.name}: invalid typed deed signature"
      unless f.permissionStep || (f.name != "main" &&
          f.linkage == .internal && f.retMode == .val &&
          f.intrinsic.isNone && !prog.isEnter f.name && !prog.isExit f.name) do
        err s!"{f.name}: unsupported runtime deed signature"
  let steps := fns.filter (·.permissionStep)
  for interface in prog.traits do
    for member in interface.members do
      checkCharterMember prog member interface.indices true
  for implementation in prog.impls do
    for member in implementation.members do
      checkCharterMember prog member implementation.indices false
  for f in steps do
    if !f.params.isEmpty || f.ret != .unit || f.retMode != .val || f.linkage != .internal ||
        f.intrinsic.isSome || f.typedPostcondition.isSome ||
        (f.deedContract.isNone && f.needs.isEmpty && f.gives.isEmpty) || prog.isEnter f.name || prog.isExit f.name then
      err s!"{f.name}: invalid erased permission-step signature"

private def checkCharterGraph (prog : Program) : Chk Unit := do
  let mut graph : PermissionStepCallGraph.Graph := []
  for f in prog.fns do
    if f.permissionStep then
      graph := (.function f.name, ← charterEdges prog {} f.body f.name) :: graph
  for member in prog.genericFns do
    let f := member.definition
    if f.permissionStep then
      let scope := Generics.memberScope {} member
      graph := (.function f.name, ← charterEdges prog scope f.body f.name) :: graph
  for trait in prog.traits do
    for member in trait.members do
      let f := member.definition
      if f.permissionStep && f.body.isSome then
        let scope := Generics.memberScope (Generics.traitScope trait) member
        graph := (.defaultBody trait.name f.name, ← charterEdges prog scope f.body f.name) :: graph
  for implementation in prog.impls do
    for member in implementation.members do
      let f := member.definition
      if f.permissionStep && f.body.isSome then
        let scope := Generics.memberScope (Generics.implScope implementation) member
        graph := (.implementation implementation.name f.name, ← charterEdges prog scope f.body f.name) :: graph
  PermissionStepCallGraph.check graph

def checkProgram (prog : Program) (kernelEnvironment : Option Lean.Environment := none) : Chk Unit := do
  checkPermissionSteps prog
  if !prog.logicalDefinitions.isEmpty then
    let some initial := kernelEnvironment | err "logical definitions require the proof kernel environment"
    ProofKernel.check initial {
      definitions := prog.logicalDefinitions
      term := .constant "True.intro" []
      type := .constant "True" [] }

  if prog.structs.any (·.modelOrigin.isSome) || prog.genericStructs.any (·.definition.modelOrigin.isSome) ||
      prog.enums.any (·.modelOrigin.isSome) || prog.genericEnums.any (·.definition.modelOrigin.isSome) then
    let some env := kernelEnvironment | err "runtime model metadata requires the proof kernel environment"
    RuntimeModel.validate env prog

  if prog.fns.any (fun f => (f.typedPostcondition.bind (·.requirement)).isSome) then
    let names := prog.fns.map (·.name)
    unless names.eraseDups.length == names.length do err "typed requirements: duplicate function name"
  let free := prog.fns ++ prog.genericFns.map (·.definition)
  let declared := prog.traits.flatMap (·.members)
  let supplied := prog.impls.flatMap (·.members)
  for (f,mayOmitBody) in free.map (·,false) ++ declared.map (fun m => (m.definition,true)) ++
      supplied.map (fun m => (m.definition,false)) do
    if (f.typedPostcondition.bind (·.requirement)).isSome then
      unless f.linkage == .internal && (mayOmitBody || f.body.isSome) &&
          f.trusted.isNone && f.intrinsic.isNone && !f.permissionStep do
        err "typed requirements need a checked internal declaration"
  for f in free do
    if (f.typedPostcondition.bind (·.requirement)).isSome && (prog.isEnter f.name || prog.isExit f.name) then
      err "typed requirements on scope entry or exit require a scope certificate"
  for f in prog.fns do
    if f.typedPostcondition.isSome then
      let some env := kernelEnvironment | err "typed postconditions require the proof kernel environment"
      checkTypedBody env prog f [] []
  for f in prog.genericFns do
    if f.definition.typedPostcondition.isSome then
      let some env := kernelEnvironment | err "typed postconditions require the proof kernel environment"
      checkTypedBody env prog f.definition f.parameters f.bounds
  for t in prog.traits do
    for member in t.members do
      if member.definition.typedPostcondition.isSome then
        let some env := kernelEnvironment | err "typed postconditions require the proof kernel environment"
        let scope := Generics.memberScope (Generics.traitScope t) member
        if member.definition.body.isSome then
          checkTypedBody env prog member.definition scope.parameters scope.bounds
        else
          TypedPostcondition.checkDeclaration env prog member.definition scope.parameters scope.bounds
  for d in prog.impls do
    for member in d.members do
      if member.definition.typedPostcondition.isSome then
        let some env := kernelEnvironment | err "typed postconditions require the proof kernel environment"
        let scope := Generics.memberScope (Generics.implScope d) member
        checkTypedBody env prog member.definition scope.parameters scope.bounds

  if prog.traits.any (fun t => t.charter || t.charterAsset.isSome || t.logicalInterface.isSome || !t.logicalModels.isEmpty || t.logicalSelfSnapshot) || prog.impls.any (·.logicalWitness.isSome) then
    let some env := kernelEnvironment | err "logical trait witnesses require the proof kernel environment"
    LogicalWitness.check env prog

  for f in prog.fns do
    checkTrust f
    checkIntrinsic prog f
  for f in prog.genericFns do
    checkTrust f.definition
    checkIntrinsic prog f.definition (Generics.memberScope {} f)
  for d in prog.impls do
    for f in d.members do
      checkTrust f.definition
      if f.definition.intrinsic.isSome ||
          (f.definition.permissionStep && f.definition.deedContract.isNone) then
        err "an intrinsic or erased permission-step binding requires a free declaration"
  for t in prog.traits do
    for f in t.members do
      if f.definition.trusted.isSome || f.definition.intrinsic.isSome ||
          (f.definition.permissionStep && f.definition.deedContract.isNone) then
        err s!"{f.definition.name}: a trait member cannot declare a trusted body"

  Generics.coherent prog.impls
  Generics.checkResolutionTermination prog
  Generics.Instantiation.check prog
  -- This older calculus has neither RFC 0244's header graph nor its
  -- evidence rules. Keep its restriction local to this entry point.
  for d in prog.impls do
    if let .param _ := d.application.receiver then
      throw s!"{d.name}: a general blanket implementation is not permitted"
  Generics.checkDeclarations prog
  checkCharterGraph prog
  DeedSteps.checkMembers kernelEnvironment prog
  checkStatics prog
  for f in prog.fns do
    match checkFn prog f {} kernelEnvironment with
    | .ok _ => pure ()
    | .error e => err s!"{f.name}: {e}"
  for f in prog.genericFns do
    let scope : Generics.Scope := {parameters := f.parameters,bounds := f.bounds,equalities := f.equalities}
    match checkFn prog f.definition scope kernelEnvironment with
    | .ok _ => pure ()
    | .error e => err s!"{f.definition.name}: {e}"
  for t in prog.traits do
    for m in t.members do
      match checkFn prog {m.definition with name := t.name ++ "::" ++ m.definition.name}
          (Generics.memberScope (Generics.traitScope t) m) kernelEnvironment with
      | .ok _ => pure ()
      | .error e => err s!"{t.name}::{m.definition.name}: {e}"
  for d in prog.impls do
    for m in d.members do
      match checkFn prog {m.definition with name := d.name ++ "::" ++ m.definition.name}
          (Generics.memberScope (Generics.implScope d) m) kernelEnvironment with
      | .ok _ => pure ()
      | .error e => err s!"{d.name}::{m.definition.name}: {e}"

end Proverb
