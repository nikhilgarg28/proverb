/-
The ownership checker of chapter 13, sections "Contexts" and "Checking
statements", for the fragment of Syntax.lean.

The checker is a total function. It threads the symbolic store `G` and the
permission variables of the logical context `L`.
-/
import Proverb.Foreign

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

/-- An open place whose every field is moved-out is moved-out
(core.check.drop-def). -/
def Content.norm : Content → Content
  | .opened fs => if fs.all (fun (_, c) => c == .moved) then .flat .moved else .opened fs
  | c => c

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

/-- The symbolic state: the store `G` and the permission variables of `L`. -/
structure Sym where
  G : List (String × Ty × Content) := []
  L : List (String × Ty) := []
  /-- propositions known to hold; they are about terms, so a later write
  does not affect them (core.ctx.read) -/
  facts : List Term := []
  /-- locals lent for a lifetime: the key, and whether exclusively -/
  lent : List (String × Term × Bool) := []
  deriving Repr, Inhabited

/-- Agreement of two states at a join (core.check.join, values.open.join). -/
def Sym.shapeEq (a b : Sym) : Bool :=
  a.G.length == b.G.length
  && (a.G.zip b.G).all (fun ((x, t, c), (y, u, d)) => x == y && t == u && c.shapeEq d)
  && a.L.all (fun e => b.L.contains e) && b.L.all (fun e => a.L.contains e)
  && a.lent == b.lent

/-- State that is not part of the symbolic store. -/
structure Aux where
  fresh : Nat := 0
  breaks : List (String × Sym) := []
  conts : List (String × Sym) := []
  deriving Inhabited

structure Env where
  prog : Program
  fn : FnDecl
  /-- permission variables borrowed from the caller -/
  borrowed : List String
  /-- the terms that name the parameters on entry -/
  paramTerms : List (String × Term)

abbrev Chk := Except String

def err {α : Type} (s : String) : Chk α := .error s

def freshT (a : Aux) : Term × Aux := (.var s!"${a.fresh}", { a with fresh := a.fresh + 1 })

def Env.paramMode (env : Env) (x : String) : Option Mode :=
  (env.fn.params.find? (·.name == x)).map (·.mode)

def isCopy (prog : Program) : Ty → Bool
  | .int _ | .bool | .unit | .ptr _ => true
  | .named n =>
      match prog.struct? n, prog.enum? n with
      | some d, _ => d.copy
      | _, some d => d.copy
      | _, _ => false
  | .perm _ _ => false
  | .ref _ m _ => !m

/-- core.ctx.own.cell: a type whose values may be discarded with no action. -/
def isPlain (prog : Program) : Ty → Bool
  | .int _ | .bool | .unit | .ptr _ => true
  | .named n =>
      match prog.struct? n, prog.enum? n with
      | some d, _ => d.plain
      | _, some d => d.plain
      | _, _ => false
  | .perm _ _ => false
  | .ref _ _ _ => true

def permLinear (prog : Program) : Ty → Bool
  | .perm k _ => (prog.perms.lookup k).getD true
  | _ => false

def getLocal (s : Sym) (x : String) : Chk (Ty × Content) :=
  match s.G.lookup x with
  | some v => pure v
  | none => err s!"unknown local {x}"

def setLocal (s : Sym) (x : String) (c : Content) : Sym :=
  { s with G := s.G.map fun (y, t, c') => if y == x then (y, t, c) else (y, t, c') }

def fieldsOf (prog : Program) (ty : Ty) : Chk (List (String × Ty)) :=
  match ty with
  | .named n =>
      match prog.struct? n with
      | some d => pure d.fields
      | none => err s!"{n} is not a struct"
  | _ => err "not a struct type"

def placeTy (prog : Program) (s : Sym) : Place → Chk Ty
  | .loc x => do let (t, _) ← getLocal s x; pure t
  | .field x f => do
      let (t, _) ← getLocal s x
      let fs ← fieldsOf prog t
      match fs.lookup f with
      | some ft => pure ft
      | none => err s!"no field {f} in {x}"

/-- The content of a place, for reading. A field of a whole struct reads as a
projection of the struct's term. -/
def readFC (s : Sym) : Place → Chk FC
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

/-- The content of a place that is about to be changed: a field of a whole
struct must be opened first (core.check.move). -/
def ownFC (s : Sym) : Place → Chk FC
  | .loc x => readFC s (.loc x)
  | .field x f => do
      let (_, c) ← getLocal s x
      match c with
      | .flat (.whole _) => err s!"{x} is whole: unpack it before changing {x}.{f}"
      | _ => readFC s (.field x f)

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

def lookupPerm (s : Sym) (k : String) : Chk Ty :=
  match s.L.lookup k with
  | some t => pure t
  | none => err s!"no permission {k} in scope"

def removePerm (s : Sym) (k : String) : Sym := { s with L := s.L.filter (·.1 != k) }

def addPerm (s : Sym) (k : String) (t : Ty) : Chk Sym :=
  if (s.L.lookup k).isSome then err s!"permission name {k} is already in use"
  else pure { s with L := s.L ++ [(k, t)] }

/-- A place that is lent may be read if lent shared, and nothing else. -/
def lentCheck (s : Sym) (x : String) (reading : Bool) : Chk Unit :=
  match s.lent.lookup x with
  | none => pure ()
  | some (_, m) =>
      if reading && !m then pure ()
      else err s!"{x} is lent for a lifetime and cannot be used this way until it ends"

def Place.overlaps : Place → Place → Bool
  | .loc x, q => x == q.root
  | p, .loc y => p.root == y
  | .field x f, .field y g => x == y && f == g

/-- core.check.move and core.check.copy. Returns the value's term and type. -/
def evalOp (env : Env) (s : Sym) : Operand → Chk (Term × Ty × Sym)
  | .nat n => if n < 4294967296 then pure (.nat n, .int 32, s)
      else err "runtime integer literal is outside u32"
  | .bool b => pure (.bool b, .bool, s)
  | .unit => pure (.const "()", .unit, s)
  | .copy p => do
      let ty ← placeTy env.prog s p
      if !isCopy env.prog ty then err s!"copy of a place whose type is not Copy" else
      lentCheck s p.root true
      match ← readFC s p with
      | .whole t => pure (t, ty, s)
      | _ => err s!"copy of a place that is not whole: {repr p}"
  | .move p => do
      let ty ← placeTy env.prog s p
      if ty.isPerm then err "a permission place is not moved; use take" else
      if env.paramMode p.root == some .shr then err s!"move out of a place held by &: {repr p}" else
      lentCheck s p.root false
      match ← ownFC s p with
      | .whole t => do
          let s' ← setFC env.prog s p .moved
          pure (t, ty, s')
      | _ => err s!"use of a place that is not whole: {repr p}"

/-- Pass the permission arguments of a call or step (core.check.call,
core.check.step). The callee's logical parameters are found by matching the
needed types against the types held. Returns what they were bound to. -/
def passPerms (env : Env) (lps : List String) (m : List (String × Term)) :
    List Param → List LArg → Sym → List (String × Term) → Chk (Sym × List (String × Term))
  | [], [], s, b => pure (s, b)
  | pp :: ps, la :: ls, s, b => do
      let want := pp.ty.substIdx m
      let (k, mode) := match la with
        | .own k => (k, Mode.val)
        | .shr k => (k, Mode.shr)
        | .mut k => (k, Mode.mut)
      if mode != pp.mode then err s!"permission {k} is passed in the wrong mode" else
      let have_ ← lookupPerm s k
      let bound := match want, have_ with
        | .perm kw iw, .perm kh ih => if kw == kh then Term.matchT lps iw ih b else none
        | _, _ => none
      match bound with
      | none => err s!"permission {k} has type {repr have_}, but {repr want} is needed"
      | some b' =>
          if mode == .val && env.borrowed.contains k then
            err s!"permission {k} is borrowed and cannot be given away" else
          let s' := if mode == .val then removePerm s k else s
          passPerms env lps m ps ls s' b'
  | _, _, _, _ => err "wrong number of permission arguments"

def bindGives (m : List (String × Term)) : List (String × Ty) → List String → Sym → Chk Sym
  | [], [], s => pure s
  | (_, t) :: gs, b :: bs, s => do
      let s' ← addPerm s b (t.substIdx m)
      bindGives m gs bs s'
  | _, _, _ => err "wrong number of names for the permissions a call gives"

/-- The runtime arguments of a call. Returns the substitution for parameter
names, the places passed by `&mut`, and all places passed. -/
def passArgs (env : Env) (lps : List String) : List Param → List Arg → Sym → Aux →
    List (String × Term) → List Place → List Place →
    Chk (List (String × Term) × List Place × List Place × Sym × Aux)
  | [], [], s, a, m, muts, all => pure (m, muts, all, s, a)
  | pm :: ps, arg :: as, s, a, m, muts, all => do
      match arg with
      | .val o =>
          if pm.mode != .val then err s!"argument for {pm.name} must be borrowed" else
          let (t, ty, s') ← evalOp env s o
          -- a lifetime parameter of the callee is bound by the type of a reference passed
          match pm.ty.matchT lps ty m with
          | none => err s!"argument for {pm.name} has the wrong type"
          | some m' => passArgs env lps ps as s' a ((pm.name, t) :: m') muts all
      | .shr p =>
          if pm.mode != .shr then err s!"argument for {pm.name} is not taken by &" else
          let ty ← placeTy env.prog s p
          if ty != pm.ty then err s!"argument for {pm.name} has the wrong type" else
          lentCheck s p.root true
          match ← readFC s p with
          | .whole t => passArgs env lps ps as s a ((pm.name, t) :: m) muts (p :: all)
          | _ => err s!"&{repr p}: the place is not whole"
      | .mut p =>
          if pm.mode != .mut then err s!"argument for {pm.name} is not taken by &mut" else
          if env.paramMode p.root == some .shr then err s!"&mut of a place held by &" else
          let ty ← placeTy env.prog s p
          if ty != pm.ty then err s!"argument for {pm.name} has the wrong type" else
          lentCheck s p.root false
          match ← ownFC s p with
          | .whole t =>
              let (v, a') := freshT a
              let s' ← setFC env.prog s p (.whole v)
              passArgs env lps ps as s' a' (("final " ++ pm.name, v) :: (pm.name, t) :: m) (p :: muts) (p :: all)
          | _ => err s!"&mut {repr p}: the place is not whole"
  | _, _, _, _, _, _, _ => err "wrong number of arguments"

def noOverlap (muts all : List Place) : Bool :=
  muts.all fun p => (all.filter fun q => p.overlaps q).length ≤ 1

/-- core.check.call. Returns the result's term and type. -/
def checkCall (env : Env) (s : Sym) (a : Aux) (f : String) (args : List Arg)
    (largs : List LArg) (binds : List String) : Chk (Term × Ty × Sym × Aux) := do
  let some d := env.prog.fn? f | err s!"unknown function {f}"
  let (m, muts, all, s1, a1) ← passArgs env d.lparams d.params args s a [] [] []
  if !noOverlap muts all then err s!"call of {f}: a place passed by &mut overlaps another argument" else
  let (s2, lb) ← passPerms env d.lparams m d.needs largs s1 []
  if !(d.lparams.all fun x => ((lb ++ m).lookup x).isSome) then
    err s!"call of {f}: a logical parameter is not determined by the permissions passed" else
  let m2 := lb ++ m
  for p in d.needsP do
    if !Term.provable s2.facts (p.substMany m2) then
      err s!"call of {f}: cannot prove {repr (p.substMany m2)}"
  let (r, a2) := freshT a1
  let m3 := ("result", r) :: m2
  let s3 ← bindGives m3 d.gives binds s2
  pure (r, d.ret.substKeys m3, { s3 with facts := s3.facts ++ d.givesP.map (·.substMany m3) }, a2)

def checkOperands (env : Env) : List Ty → List Operand → Sym → Chk Sym
  | [], [], s => pure s
  | t :: ts, o :: os, s => do
      let (_, ty, s') ← evalOp env s o
      if ty != t then err "operand has the wrong type" else checkOperands env ts os s'
  | _, _, _ => err "wrong number of operands"

def evalR (env : Env) (s : Sym) (a : Aux) : RVal → Chk (Term × Ty × Sym × Aux)
  | .use o => do let (t, ty, s') ← evalOp env s o; pure (t, ty, s', a)
  | .prim op x y => do
      let (tx, tyx, s1) ← evalOp env s x
      let (ty_, tyy, s2) ← evalOp env s1 y
      if tyx != tyy then err s!"{op}: operands differ in type" else
      let res ← match op, tyx with
        | "add", .int 32 | "sub", .int 32 | "mul", .int 32 | "div", .int 32 => pure (.int 32)
        | "eq", .int 32 | "eq", .bool | "lt", .int 32 | "ne", .int 32 => pure Ty.bool
        | _, _ => err s!"{op}: unsupported primitive or operand type"
      -- a proved operation (ops.split): the obligation is discharged here
      if op == "div" && !Term.provable s2.facts (Term.mk2 "ne" ty_ (.nat 0)) then
        err "division: the divisor is not known to be non-zero" else
      pure (.app (.app (.const op) tx) ty_, res, s2, a)
  | .call f args largs binds => checkCall env s a f args largs binds
  | .struct n fields => do
      let some d := env.prog.struct? n | err s!"unknown struct {n}"
      if d.fields.any (fun (_, t) => t.isPerm) then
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
  | .deref r alive => do
      let (rty, c) ← getLocal s r
      match rty, c with
      | .ref k _ t, .flat (.whole _) =>
          if !isCopy env.prog t then err s!"read through {r}: the referent's type is not Copy" else
          if (← lookupPerm s alive) != .perm "Alive" k then
            err s!"read through {r}: {alive} is not the token of its lifetime" else
          let (v, a') := freshT a
          pure (v, t, s, a')
      | _, _ => err s!"{r} is not a whole reference"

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

/-- Join two states that both continue (core.check.join). -/
def joinSym (what : String) (x y : Sym) (a : Aux) : Chk (Sym × Aux) :=
  if !x.shapeEq y then err s!"{what}: the branches leave places or permissions in different states" else
  let (g, a') := mergeG x.G y.G a
  pure ({ x with G := g, facts := x.facts.filter y.facts.contains }, a')

def joinOpt (what : String) (x y : Option Sym) (a : Aux) : Chk (Option Sym × Aux) :=
  match x, y with
  | some sx, some sy => do let (s, a') ← joinSym what sx sy a; pure (some s, a')
  | some sx, none => pure (some sx, a)
  | none, sy => pure (sy, a)

def joinFold (what : String) : Sym → List Sym → Aux → Chk (Sym × Aux)
  | acc, [], a => pure (acc, a)
  | acc, s :: rest, a => do
      let (st, a') ← joinSym what acc s a
      joinFold what st rest a'

def joinAll (what : String) : List Sym → Aux → Chk (Option Sym × Aux)
  | [], a => pure (none, a)
  | s :: rest, a => do
      let (st, a') ← joinFold what s rest a
      pure (some st, a')

/-- The locals whose content differs between a loop's entry and one of its
back edges. -/
def varying (entry back : Sym) : List String :=
  (entry.G.zip back.G).filterMap fun ((x, _, c), (_, _, d)) => if c.norm == d.norm then none else some x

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
def discardable (prog : Program) (ty : Ty) (c : Content) : Bool :=
  isPlain prog ty ||
  match c.norm with
  | .flat .moved => true
  | .opened fs =>
      match prog, ty with
      | prog, .named n =>
          match prog.struct? n with
          | some d => fs.all fun (f, fc) =>
              fc == .moved || (match fc, d.fields.lookup f with
                | .whole _, some ft => isPlain prog ft
                | _, _ => false)
          | none => false
      | _, _ => false
  | _ => false

/-- The content term of each whole local, for a proposition written with
local names. -/
def localTerms (s : Sym) : List (String × Term) :=
  s.G.filterMap fun (x, _, c) =>
    match c.norm with
    | .flat (.whole t) => some (x, t)
    | _ => none

/-- core.check.return. -/
def checkReturn (env : Env) (s : Sym) (o : Operand) (gives : List String) : Chk Unit := do
  let (t, ty, s1) ← evalOp env s o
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
  if !s2.lent.isEmpty then err "at return, a local is still lent" else
  let finals := s2.G.filterMap fun (x, _, c) =>
    match env.paramMode x, c.norm with
    | some .mut, .flat (.whole t) => some ("final " ++ x, t)
    | _, _ => none
  for p in env.fn.givesP do
    if !Term.provable s2.facts (p.substMany (finals ++ m)) then
      err s!"at return, cannot prove {repr (p.substMany (finals ++ m))}"
  for (x, ty, c) in s2.G do
    match env.paramMode x with
    | some .shr | some .mut =>
        match c.norm with
        | .flat (.whole _) => pure ()
        | _ => err s!"at return, the borrowed parameter {x} is not whole"
    | _ =>
        if discardable env.prog ty c then pure ()
        else err s!"at return, {x} still holds a value that cannot be discarded"
  for (k, ty) in s2.L do
    if env.borrowed.contains k then pure ()
    else if permLinear env.prog ty then err s!"at return, the linear permission {k} is still held"
    else pure ()
  for k in env.borrowed do
    if (s2.L.lookup k).isNone then err s!"at return, the borrowed permission {k} is gone"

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
  | .var x t, s, a =>
      if (s.G.lookup x).isSome then err s!"{x} is already declared"
      else pure (some { s with G := s.G ++ [(x, t, .flat .moved)] }, a)
  | .assign p r, s, a => do
      let ty ← placeTy env.prog s p
      if ty.isPerm then err "a permission place is not assigned; use put" else
      if env.paramMode p.root == some .shr then err s!"assignment to a place held by &" else
      lentCheck s p.root false
      match ← readFC s p with
      | .moved => do
          let (t, rty, s1, a1) ← evalR env s a r
          -- a local declared with type `_` takes the type of its first value;
          -- this is how a reference, whose key has no name, gets a local
          let infer := ty == .named "_" && p == .loc p.root
          let s1 := if infer then
            { s1 with G := s1.G.map fun (y, t0, c) => if y == p.root then (y, rty, c) else (y, t0, c) }
            else s1
          if !infer && rty != ty then err s!"assignment to {repr p}: wrong type" else
          -- the target is checked again: the right side may not have filled it
          match ← readFC s1 p with
          | .moved => do
              let s2 ← setFC env.prog s1 p (.whole t)
              pure (some s2, a1)
          | _ => err s!"assignment to {repr p}: the place is not moved-out"
      | _ => err s!"assignment to {repr p}: the place is not moved-out"
  | .step g largs binds, s, a => do
      let (_, _, s1, a1) ← checkCall env s a g [] largs binds
      pure (some s1, a1)
  | .take k p, s, a => do
      lentCheck s p.root false
      match ← ownFC s p with
      | .held ty => do
          let s1 ← setFC env.prog s p .moved
          let s2 ← addPerm s1 k ty
          pure (some s2, a)
      | _ => err s!"take from {repr p}: the place does not hold a permission"
  | .put p k, s, a => do
      let ty ← placeTy env.prog s p
      if !ty.isPerm then err s!"put into {repr p}: not a permission place" else
      let kty ← lookupPerm s k
      if env.borrowed.contains k then err s!"permission {k} is borrowed and cannot be stored" else
      match ← readFC s p with
      | .moved => do
          -- a field's declared type mentions its siblings; it is checked at pack
          let ok := match p with
            | .loc _ => kty == ty
            | .field _ _ => true
          if !ok then err s!"put into {repr p}: the permission has type {repr kty}" else
          let s1 ← setFC env.prog s p (.held kty)
          pure (some (removePerm s1 k), a)
      | _ => err s!"put into {repr p}: the place is not moved-out"
  | .lend r x alive m, s, a => do
      let (ty, c) ← getLocal s x
      if (s.lent.lookup x).isSome then err s!"{x} is already lent" else
      if (env.paramMode x).isSome && env.paramMode x != some .val then
        err s!"lending a borrowed parameter is outside this model" else
      if (s.G.lookup r).isSome then err s!"{r} is already declared" else
      match c with
      | .flat (.whole _) => do
          -- a fresh lifetime: no name in the program can denote it (ops.using.key)
          let (k, a1) := freshT a
          let (rv, a2) := freshT a1
          let s1 ← addPerm s alive (.perm "Alive" k)
          pure (some { s1 with
            G := s1.G ++ [(r, .ref k m ty, .flat (.whole rv))],
            lent := (x, k, m) :: s1.lent }, a2)
      | _ => err s!"{x} is not whole, so it cannot be lent"
  | .unlend x alive, s, a => do
      let some (k, m) := s.lent.lookup x | err s!"{x} is not lent"
      if (← lookupPerm s alive) != .perm "Alive" k then
        err s!"{alive} is not the token of the lifetime {x} is lent for" else
      let s1 := { removePerm s alive with lent := s.lent.filter (·.1 != x) }
      if m then
        -- life.lend.final: the place now holds whatever the reference last held
        let (v, a1) := freshT a
        pure (some (setLocal s1 x (.flat (.whole v))), a1)
      else pure (some s1, a)
  | .store r o alive, s, a => do
      let (rty, c) ← getLocal s r
      match rty, c with
      | .ref k true t, .flat (.whole _) =>
          if !isPlain env.prog t then err s!"write through {r}: the old value could not be discarded" else
          if (← lookupPerm s alive) != .perm "Alive" k then
            err s!"write through {r}: {alive} is not the token of its lifetime" else
          let (_, ty, s1) ← evalOp env s o
          if ty != t then err s!"write through {r}: wrong type" else pure (some s1, a)
      | _, _ => err s!"{r} is not a whole exclusive reference"
  | .unpack x, s, a => do
      lentCheck s x false
      let (ty, c) ← getLocal s x
      match c with
      | .flat (.whole t) => do
          let decl ← fieldsOf env.prog ty
          let sibs := decl.map fun (f, _) => (f, t.proj f)
          let fs := decl.map fun (f, ft) =>
            if ft.isPerm then (f, FC.held (ft.substIdx sibs)) else (f, FC.whole (t.proj f))
          pure (some (setLocal s x (.opened fs)), a)
      | _ => err s!"unpack {x}: the place is not whole"
  | .pack x, s, a => do
      let (ty, c) ← getLocal s x
      match c with
      | .opened fs => do
          let decl ← fieldsOf env.prog ty
          let sibs := fs.filterMap fun (f, fc) => match fc with
            | .whole t => some (f, t)
            | _ => none
          for (f, ft) in decl do
            match fs.lookup f with
            | some (.whole _) => if ft.isPerm then err s!"pack {x}: field {f} holds no permission"
            | some (.held hty) =>
                if hty != ft.substIdx sibs then
                  err s!"pack {x}: field {f} holds {repr hty}, but {repr (ft.substIdx sibs)} is needed"
            | _ => err s!"pack {x}: field {f} is moved-out"
          let (v, a1) := freshT a
          let known := sibs.map fun (f, t) => Term.mk2 "eq" (v.proj f) t
          pure (some { setLocal s x (.flat (.whole v)) with facts := s.facts ++ known }, a1)
      | _ => err s!"pack {x}: the place is not open"
  | .ite o t e, s, a => do
      let (c, ty, s0) ← evalOp env s o
      if ty != .bool then err "the condition is not a bool" else
      let (r1, a1) ← checkStmt env heads t { s0 with facts := s0.facts ++ [c] } a
      let (r2, a2) ← checkStmt env heads e { s0 with facts := s0.facts ++ [c.not_] } a1
      joinOpt "if" r1 r2 a2
  | .caseE o arms, s, a => do
      let (_, ty, s0) ← evalOp env s o
      match ty with
      | .named n =>
          let some d := env.prog.enum? n | err s!"{n} is not an enum"
          let (outs, a1) ← checkArms env heads d d.variants.length arms s0 a
          joinAll "case" outs a1
      | _ => err "case on a value that is not an enum"
  | .loop l body, s, a => do
      -- First pass: find the locals the body changes.
      let (r1, a1) ← checkStmt env ((l, s) :: heads) body s { a with conts := [] }
      let backs1 := (a1.conts.filter (·.1 == l)).map (·.2) ++ r1.toList
      let vs := (backs1.map (varying s)).flatten
      -- Second pass: check the body knowing nothing about those locals.
      let (g, a0) := freshenLocals vs s.G { a with conts := [] }
      let entry : Sym := { s with G := g }
      let (r2, a2) ← checkStmt env ((l, entry) :: heads) body entry a0
      let backs2 := (a2.conts.filter (·.1 == l)).map (·.2) ++ r2.toList
      for b in backs2 do
        if !entry.shapeEq b then
          err s!"loop {l}: an iteration leaves places or permissions in a different state" else
        if !((varying entry b).all vs.contains) then
          err s!"loop {l}: the state does not settle (limit of this model)"
      let outs := (a2.breaks.filter (·.1 == l)).map (·.2)
      -- a `continue` of an enclosing loop met in this body goes on to that loop
      let a3 : Aux := { a2 with breaks := a2.breaks.filter (·.1 != l) ++ a.breaks.filter (·.1 == l), conts := a2.conts.filter (·.1 != l) ++ a.conts }
      joinAll s!"loop {l}" outs a3
  | .brk l, s, a =>
      if (heads.lookup l).isNone then err s!"break {l}: no such loop"
      else pure (none, { a with breaks := (l, s) :: a.breaks })
  | .cont l, s, a =>
      if (heads.lookup l).isNone then err s!"continue {l}: no such loop"
      else pure (none, { a with conts := (l, s) :: a.conts })
  | .ret o gives, s, a => do
      checkReturn env s o gives
      pure (none, a)
  | .abort, _, a => pure (none, a)
  | .prove p, s, a =>
      let q := p.substMany (localTerms s)
      if Term.provable s.facts q then pure (some { s with facts := s.facts ++ [q] }, a)
      else err s!"cannot prove {repr q}"
  | .assert o, s, a => do
      let (c, ty, s0) ← evalOp env s o
      if ty != .bool then err "assert of a value that is not a bool" else
      pure (some { s0 with facts := s0.facts ++ [c] }, a)
  | .end_ x, s, a => do
      let (ty, c) ← getLocal s x
      if (env.paramMode x).isSome && env.paramMode x != some .val then
        err s!"end {x}: a borrowed parameter does not leave scope" else
      lentCheck s x false
      if discardable env.prog ty c then
        pure (some { s with G := s.G.filter (·.1 != x) }, a)
      else err s!"end {x}: it still holds a value that cannot be discarded"

/-- The arms of a `case`. `left` counts the variants not yet seen. -/
def checkArms (env : Env) (heads : List (String × Sym)) (d : EnumDecl) (left : Nat) :
    Arms → Sym → Aux → Chk (List Sym × Aux)
  | .nil, _, a => if left == 0 then pure ([], a) else err s!"case on {d.name}: a variant has no arm"
  | .cons v binds body rest, s, a => do
      let some tys := d.variants.lookup v | err s!"{d.name} has no variant {v}"
      if tys.length != binds.length then err s!"arm {v}: wrong number of names" else
      let rec bind : List String → List Ty → Sym → Aux → Sym × Aux
        | x :: xs, t :: ts, s, a =>
            let (tv, a') := freshT a
            bind xs ts { s with G := s.G ++ [(x, t, .flat (.whole tv))] } a'
        | _, _, s, a => (s, a)
      let (s1, a1) := bind binds tys s a
      let (r, a2) ← checkStmt env heads body s1 a1
      let (others, a3) ← checkArms env heads d (left - 1) rest s a2
      pure (r.toList ++ others, a3)

end

/-- A function definition (core.syntax.functions). -/
def checkFn (prog : Program) (f : FnDecl) : Chk Unit := do
  checkForeign prog f
  match f.body with
  | none => pure ()
  | some body => do
      if f.params.any (·.ty.isPerm) then err "a permission is not a runtime parameter" else
      let pt := f.params.map fun p => (p.name, Term.var ("#" ++ p.name))
      let g := f.params.map fun p => (p.name, p.ty, Content.flat (.whole (.var ("#" ++ p.name))))
      let l := f.needs.map fun p => (p.name, p.ty.substIdx pt)
      let env : Env := {
        prog := prog, fn := f,
        borrowed := (f.needs.filter (·.mode != .val)).map (·.name),
        paramTerms := pt }
      match ← checkStmt env [] body { G := g, L := l, facts := f.needsP.map (·.substMany pt) } {} with
      | (some _, _) => err "control reaches the end of the function without a return"
      | (none, _) => pure ()

def checkProgram (prog : Program) : Chk Unit := do
  checkExportNames prog
  for f in prog.fns do
    match checkFn prog f with
    | .ok _ => pure ()
    | .error e => err s!"{f.name}: {e}"

end Proverb
