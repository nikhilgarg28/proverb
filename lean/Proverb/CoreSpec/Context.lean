import Proverb.CoreSpec.Syntax

/-!
# Chapter 13 core, as specified: the logic, the declarations and the contexts

What the checking rules of `CoreSpec.Rules` stand on:

- `Logic`: what the core takes from the kernel (`core.syntax.terms`);
- `Decls`: the declarations `D` (`core.syntax.decls`);
- `State`: the contexts `G` and `L` with the holds in force (`core.ctx`);
- how a place is read and written (`core.ctx.content`,
  `core.check.call.part`) and when two places are apart
  (`core.check.apart`).
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type}

/-- Two lists of one length whose elements are related in order. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a b as bs} : R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-! ## Resolved places -/

/-- One step of a place's path, with each index evaluated: a path is fixed
where it is used (`core.check.hold`). -/
inductive RProj (Tm : Type) where
  | field (f : String)
  | elem (i : Tm)
  | range (lo hi : Tm)
  | fixed (width : Len) (proof : Tm)
  | payload (v : String)
  /-- `p@any` (`core.any.open`). -/
  | any
  deriving DecidableEq

inductive Root where
  | loc (x : String)
  | stat (x : String)
  deriving DecidableEq, Repr

/-- A place with its indices evaluated. -/
structure RPlace (Tm : Type) where
  root : Root
  path : List (RProj Tm) := []
  deriving DecidableEq

def RPlace.push (p : RPlace Tm) (j : RProj Tm) : RPlace Tm := { p with path := p.path ++ [j] }

/-- `a` is `b` or a place that `b` is a part of. -/
def RPlace.prefixOf [DecidableEq Tm] (a b : RPlace Tm) : Bool :=
  a.root = b.root && a.path.isPrefixOf b.path

/-- An element or range step, whose index may name any position. -/
def RProj.indexed : RProj Tm → Bool
  | .elem _ | .range _ _ | .fixed _ _ => true
  | _ => false

/-- Paths `a` and `b` may reach a common position from `a`'s end down:
equal steps, until both take an index step, after which they may meet
whatever their index terms (two indices are one at run time unless proved
apart). -/
def mayLead [DecidableEq Tm] : List (RProj Tm) → List (RProj Tm) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x.indexed && y.indexed) || (decide (x = y) && mayLead xs ys)

/-- `a` may be `b` or a place that `b` is a part of, at whichever positions
their indices name. -/
def RPlace.mayLead [DecidableEq Tm] (a b : RPlace Tm) : Bool :=
  a.root = b.root && Proverb.CoreSpec.mayLead a.path b.path

/-! ## The logic and the declarations -/

/-- Type and term arguments for the parameters of a signature. -/
structure Inst (Tm LT : Type) where
  types : List (String × CTy Tm LT) := []
  terms : List (String × Tm) := []
  /-- The type parameters `types` instantiate, whose bounds say which
  dictionaries the logical variables of each stand for. -/
  params : List (TyParam Tm LT) := []
  /-- The evidence for each parameter's bounds at its type, in declaration
  order, by parameter: the dictionaries and associated types of the
  parameter's logical variables are those it names
  (`core.check.evidence`). -/
  evidence : List (String × List (Ev Tm LT)) := []

def Inst.bind (σ : Inst Tm LT) (x : String) (t : Tm) : Inst Tm LT :=
  { σ with terms := (x, t) :: σ.terms }

/-- The values of a struct's fields, or a tuple's components, for the names
their siblings' types call them by. -/
def Inst.fields {Tm LT : Type} (values : List (String × Tm)) : Inst Tm LT :=
  { terms := values.map fun e => (fieldName e.1, e.2) }
/-- A const argument with const parameters replaced (`core.check.const`). -/
def Len.subst (types : List (String × CTy Tm LT)) : Len → Len
  | .param n => match types.lookup n with
    | some (.const c) => c
    | _ => .param n
  | c => c

/-- The const parameter `a` is the const argument. -/
def Len.mentions (a : String) : Len → Bool
  | .param n => a == n
  | .lit _ => false

mutual
/-- A runtime type with type and const parameters replaced, and with `tm`
and `lt` applied to the terms and logical types in it. -/
def CTy.subst (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) :
    CTy Tm LT → CTy Tm LT
  | .ptr t => .ptr (subst types tm lt ev t)
  | .static t => .static (subst types tm lt ev t)
  | .array t n => .array (subst types tm lt ev t) (n.subst types)
  | .slice t => .slice (subst types tm lt ev t)
  | .tuple ts ps => .tuple (substAll types tm lt ev ts) ps
  | .named n ts is es => .named n (substAll types tm lt ev ts) (is.map tm) (es.map ev)
  | .fnPtr ms ps r => .fnPtr ms (substAll types tm lt ev ps) (subst types tm lt ev r)
  | .externFn ms ps r => .externFn ms (substAll types tm lt ev ps) (subst types tm lt ev r)
  | .assoc i n ts is es => .assoc i n (substAll types tm lt ev ts) (is.map tm) (es.map ev)
  | .param a => (types.lookup a).getD (.param a)
  | .const c => .const (c.subst types)
  | .logical A f => .logical (lt A) (substForm types tm lt ev f)
  | .any bs ls b => .any (substBinders types tm lt ev bs) (ls.map lt) (subst types tm lt ev b)
  | t => t
termination_by structural t => t
def CTy.substForm (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) : Form Tm LT → Form Tm LT
  | .plain => .plain
  | .snap t => .snap (subst types tm lt ev t)
  | .model t => .model (subst types tm lt ev t)
  | .self t => .self (subst types tm lt ev t)
  | .parts fs => .parts (substForms types tm lt ev fs)
termination_by structural f => f
def CTy.substForms (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) : List (Form Tm LT) → List (Form Tm LT)
  | [] => []
  | f :: fs => substForm types tm lt ev f :: substForms types tm lt ev fs
termination_by structural fs => fs
def CTy.substBinders (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) :
    List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks) → List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks)
  | [] => []
  | (bs, d) :: rest => (substBounds types tm lt ev bs, d) :: substBinders types tm lt ev rest
termination_by structural bs => bs
def CTy.substBounds (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) :
    List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) → List (String × List (CTy Tm LT) × List (String × (CTy Tm LT)))
  | [] => []
  | (i, args, eqs) :: rest => (i, substAll types tm lt ev args, substFixed types tm lt ev eqs) :: substBounds types tm lt ev rest
termination_by structural bs => bs
def CTy.substFixed (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) :
    List (String × CTy Tm LT) → List (String × CTy Tm LT)
  | [] => []
  | (n, t) :: ts => (n, subst types tm lt ev t) :: substFixed types tm lt ev ts
termination_by structural ts => ts
def CTy.substAll (types : List (String × CTy Tm LT)) (tm : Tm → Tm) (lt : LT → LT)
    (ev : Ev Tm LT → Ev Tm LT := id) :
    List (CTy Tm LT) → List (CTy Tm LT)
  | [] => []
  | t :: ts => CTy.subst types tm lt ev t :: substAll types tm lt ev ts
termination_by structural ts => ts
end

mutual
/-- A trait value type's body with the binders of the trait value type `d`
levels out replaced (`core.any.type`): type binder `i` by `tys[i]`, and
the logical binders by what `tm d` and `lt d` do to a term and a logical
type there. Entering a nested trait value type adds one level. This both
opens a trait value (`core.any.open`, with the opened names) and types a
construction (`core.any.construct`, with the witnesses). -/
def CTy.instAny (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    CTy Tm LT → CTy Tm LT
  | .ptr t => .ptr (instAny d tys tm lt t)
  | .static t => .static (instAny d tys tm lt t)
  | .array t n => .array (instAny d tys tm lt t) n
  | .slice t => .slice (instAny d tys tm lt t)
  | .tuple ts ps => .tuple (instAll d tys tm lt ts) ps
  | .named n ts is es => .named n (instAll d tys tm lt ts) (is.map (tm d)) (instEvidence d tys tm lt es)
  | .fnPtr ms ps r => .fnPtr ms (instAll d tys tm lt ps) (instAny d tys tm lt r)
  | .externFn ms ps r => .externFn ms (instAll d tys tm lt ps) (instAny d tys tm lt r)
  | .assoc i n ts is es => .assoc i n (instAll d tys tm lt ts) (is.map (tm d)) (instEvidence d tys tm lt es)
  | .param a =>
    match (List.range tys.length).find? (fun i => anyBinder d i == a) with
    | some i => tys.getD i (.param a)
    | none => .param a
  | .logical A f => .logical (lt d A) (instForm d tys tm lt f)
  -- a nested trait value type's bounds stand inside its own binders, as
  -- its logical binders' types and its body do
  | .any bs ls b => .any (instBinders (d + 1) tys tm lt bs) (ls.map (lt (d + 1)))
      (instAny (d + 1) tys tm lt b)
  | t => t
termination_by structural t => t
def CTy.instForm (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) : Form Tm LT → Form Tm LT
  | .plain => .plain
  | .snap t => .snap (instAny d tys tm lt t)
  | .model t => .model (instAny d tys tm lt t)
  | .self t => .self (instAny d tys tm lt t)
  | .parts fs => .parts (instForms d tys tm lt fs)
termination_by structural f => f
def CTy.instForms (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) : List (Form Tm LT) → List (Form Tm LT)
  | [] => []
  | f :: fs => instForm d tys tm lt f :: instForms d tys tm lt fs
termination_by structural fs => fs
def CTy.instAll (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    List (CTy Tm LT) → List (CTy Tm LT)
  | [] => []
  | t :: ts => instAny d tys tm lt t :: instAll d tys tm lt ts
termination_by structural ts => ts
def CTy.instBinders (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks) → List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks)
  | [] => []
  | (bs, m) :: rest => (instBounds d tys tm lt bs, m) :: instBinders d tys tm lt rest
termination_by structural bs => bs
def CTy.instBounds (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) → List (String × List (CTy Tm LT) × List (String × (CTy Tm LT)))
  | [] => []
  | (i, args, eqs) :: rest => (i, instAll d tys tm lt args, instFixed d tys tm lt eqs) :: instBounds d tys tm lt rest
termination_by structural bs => bs
def CTy.instFixed (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    List (String × CTy Tm LT) → List (String × CTy Tm LT)
  | [] => []
  | (n, t) :: ts => (n, instAny d tys tm lt t) :: instFixed d tys tm lt ts
termination_by structural ts => ts
/-- Evidence carried by a named type or a projection lives under the
same binders as its arguments, including nested implementation premises. -/
def CTy.instEvidence (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    List (Ev Tm LT) → List (Ev Tm LT)
  | [] => []
  | e :: es => instEv d tys tm lt e :: instEvidence d tys tm lt es
termination_by structural es => es
def CTy.instEv (d : Nat) (tys : List (CTy Tm LT)) (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) :
    Ev Tm LT → Ev Tm LT
  | .bound recv k via => .bound (instAny d tys tm lt recv) k via
  | .impl n ts is es => .impl n (instAll d tys tm lt ts) (is.map (tm d)) (instEvidence d tys tm lt es)
termination_by structural e => e
end

mutual
/-- A runtime type with `tm d` and `lt d` applied to the terms and logical
types in it, `d` the number of term binders they stand under: element `i`
of a tuple is under the binders of the `i` elements before it
(`types.tuple.dependent`). -/
def CTy.mapAt (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) : CTy Tm LT → CTy Tm LT
  | .ptr t => .ptr (mapAt tm lt d ev t)
  | .static t => .static (mapAt tm lt d ev t)
  | .array t n => .array (mapAt tm lt d ev t) n
  | .slice t => .slice (mapAt tm lt d ev t)
  | .tuple ts ps => .tuple (mapTuple tm lt d ev ts) ps
  | .named n ts is es => .named n (mapAll tm lt d ev ts) (is.map (tm d)) (es.map (ev d))
  | .fnPtr ms ps r => .fnPtr ms (mapAll tm lt d ev ps) (mapAt tm lt d ev r)
  | .externFn ms ps r => .externFn ms (mapAll tm lt d ev ps) (mapAt tm lt d ev r)
  | .assoc i n ts is es => .assoc i n (mapAll tm lt d ev ts) (is.map (tm d)) (es.map (ev d))
  | .logical A f => .logical (lt d A) (mapForm tm lt d ev f)
  | .any bs ls b => .any (mapBinders tm lt d ev bs) (ls.map (lt d)) (mapAt tm lt d ev b)
  | t => t
termination_by structural t => t
def CTy.mapForm (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) : Form Tm LT → Form Tm LT
  | .plain => .plain
  | .snap t => .snap (mapAt tm lt d ev t)
  | .model t => .model (mapAt tm lt d ev t)
  | .self t => .self (mapAt tm lt d ev t)
  | .parts fs => .parts (mapForms tm lt d ev fs)
termination_by structural f => f
def CTy.mapForms (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) : List (Form Tm LT) → List (Form Tm LT)
  | [] => []
  | f :: fs => mapForm tm lt d ev f :: mapForms tm lt d ev fs
termination_by structural fs => fs
def CTy.mapTuple (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) :
    List (CTy Tm LT) → List (CTy Tm LT)
  | [] => []
  | t :: ts => mapAt tm lt d ev t :: mapTuple tm lt (d + 1) ev ts
termination_by structural ts => ts
def CTy.mapAll (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) :
    List (CTy Tm LT) → List (CTy Tm LT)
  | [] => []
  | t :: ts => mapAt tm lt d ev t :: mapAll tm lt d ev ts
termination_by structural ts => ts
def CTy.mapBinders (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) :
    List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks) → List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks)
  | [] => []
  | (bs, m) :: rest => (mapBounds tm lt d ev bs, m) :: mapBinders tm lt d ev rest
termination_by structural bs => bs
def CTy.mapBounds (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) :
    List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) → List (String × List (CTy Tm LT) × List (String × (CTy Tm LT)))
  | [] => []
  | (i, args, eqs) :: rest => (i, mapAll tm lt d ev args, mapFixed tm lt d ev eqs) :: mapBounds tm lt d ev rest
termination_by structural bs => bs
def CTy.mapFixed (tm : Nat → Tm → Tm) (lt : Nat → LT → LT) (d : Nat)
    (ev : Nat → Ev Tm LT → Ev Tm LT := fun _ e => e) :
    List (String × CTy Tm LT) → List (String × CTy Tm LT)
  | [] => []
  | (n, t) :: ts => (n, mapAt tm lt d ev t) :: mapFixed tm lt d ev ts
termination_by structural ts => ts
end

mutual
/-- The logical indices of a type, at any depth, in order: those of each
named and associated type, after those of its arguments
(`logic.transport`). A trait value type's are not read. -/
def CTy.indicesOf : CTy Tm LT → List Tm
  | .ptr t | .static t | .array t _ | .slice t => indicesOf t
  | .tuple ts .. => indicesOfAll ts
  | .named _ ts is _ | .assoc _ _ ts is _ => indicesOfAll ts ++ is
  | .fnPtr _ ps r | .externFn _ ps r => indicesOfAll ps ++ indicesOf r
  | _ => []
termination_by structural t => t
def CTy.indicesOfAll : List (CTy Tm LT) → List Tm
  | [] => []
  | t :: ts => indicesOf t ++ indicesOfAll ts
termination_by structural ts => ts
end

/-- `is` with its first terms replaced by `vs`, as far as `vs` goes, and
the rest of `vs`. -/
def replaceFront : List Tm → List Tm → List Tm × List Tm
  | [], vs => ([], vs)
  | is, [] => (is, [])
  | _ :: is, v :: vs => let (is, rest) := replaceFront is vs; (v :: is, rest)

mutual
/-- The type with its logical indices, in the order of `CTy.indicesOf`,
replaced by `vs` as far as it goes, and what is left of `vs`. -/
def CTy.putIndices : CTy Tm LT → List Tm → CTy Tm LT × List Tm
  | .ptr t, vs => let (t, vs) := putIndices t vs; (.ptr t, vs)
  | .static t, vs => let (t, vs) := putIndices t vs; (.static t, vs)
  | .array t n, vs => let (t, vs) := putIndices t vs; (.array t n, vs)
  | .slice t, vs => let (t, vs) := putIndices t vs; (.slice t, vs)
  | .tuple ts ps, vs => let (ts, vs) := putIndicesAll ts vs; (.tuple ts ps, vs)
  | .named n ts is _, vs =>
    let (ts, vs) := putIndicesAll ts vs
    let (is, vs) := replaceFront is vs
    (.named n ts is [], vs)
  | .assoc i n ts is _, vs =>
    let (ts, vs) := putIndicesAll ts vs
    let (is, vs) := replaceFront is vs
    (.assoc i n ts is [], vs)
  | .fnPtr ms ps r, vs =>
    let (ps, vs) := putIndicesAll ps vs
    let (r, vs) := putIndices r vs
    (.fnPtr ms ps r, vs)
  | .externFn ms ps r, vs =>
    let (ps, vs) := putIndicesAll ps vs
    let (r, vs) := putIndices r vs
    (.externFn ms ps r, vs)
  | t, vs => (t, vs)
termination_by structural t => t
def CTy.putIndicesAll : List (CTy Tm LT) → List Tm → List (CTy Tm LT) × List Tm
  | [], vs => ([], vs)
  | t :: ts, vs =>
    let (t, vs) := putIndices t vs
    let (ts, vs) := putIndicesAll ts vs
    (t :: ts, vs)
termination_by structural ts => ts
end

/-- The instantiation of a return's logical results: the first gives,
which are terms, for the first `gives` of the signature
(`core.check.logical-results`). -/
def resultsInst : List (String × LT) → List (LArg Tm LT) → Inst Tm LT
  | (y, _) :: rest, .term t :: gs => (resultsInst rest gs).bind y t
  | _, _ => {}

/-- The positions at which two lists of indices differ
(`logic.transport`). -/
def changedIndices [DecidableEq Tm] (src dst : List Tm) : List Nat :=
  (List.range src.length).filter fun i => src[i]? != dst[i]?

/-- The type with its logical indices replaced by `vs`, in order
(`logic.transport`). -/
def CTy.withIndices (t : CTy Tm LT) (vs : List Tm) : CTy Tm LT := (t.putIndices vs).1

mutual
/-- The type parameter, const parameter or opened name `a` occurs in the
type, or the logical variable `a` occurs in a term or logical type in it, as `tm` and
`lt` decide (`core.any.witness`, `core.any.exit`). -/
def CTy.mentions (a : String) (tm : Tm → Bool) (lt : LT → Bool) : CTy Tm LT → Bool
  | .ptr t | .static t | .slice t => mentions a tm lt t
  | .array t n => n.mentions a || mentions a tm lt t
  | .const c => c.mentions a
  | .tuple ts .. => mentionsAll a tm lt ts
  | .named _ ts is _ | .assoc _ _ ts is _ => mentionsAll a tm lt ts || is.any tm
  | .fnPtr _ ps r | .externFn _ ps r => mentionsAll a tm lt ps || mentions a tm lt r
  | .param b => a == b
  | .logical A f => lt A || mentionsForm a tm lt f
  | .any bs ls b => mentionsBinders a tm lt bs || ls.any lt || mentions a tm lt b
  | _ => false
termination_by structural t => t
def CTy.mentionsForm (a : String) (tm : Tm → Bool) (lt : LT → Bool) : Form Tm LT → Bool
  | .plain => false
  | .snap t | .model t | .self t => mentions a tm lt t
  | .parts fs => mentionsForms a tm lt fs
termination_by structural f => f
def CTy.mentionsForms (a : String) (tm : Tm → Bool) (lt : LT → Bool) : List (Form Tm LT) → Bool
  | [] => false
  | f :: fs => mentionsForm a tm lt f || mentionsForms a tm lt fs
termination_by structural fs => fs
def CTy.mentionsAll (a : String) (tm : Tm → Bool) (lt : LT → Bool) : List (CTy Tm LT) → Bool
  | [] => false
  | t :: ts => mentions a tm lt t || mentionsAll a tm lt ts
termination_by structural ts => ts
def CTy.mentionsBinders (a : String) (tm : Tm → Bool) (lt : LT → Bool) :
    List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks) → Bool
  | [] => false
  | (bs, _) :: rest => mentionsBounds a tm lt bs || mentionsBinders a tm lt rest
termination_by structural bs => bs
def CTy.mentionsBounds (a : String) (tm : Tm → Bool) (lt : LT → Bool) :
    List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) → Bool
  | [] => false
  | (_, args, eqs) :: rest => mentionsAll a tm lt args || mentionsFixed a tm lt eqs || mentionsBounds a tm lt rest
termination_by structural bs => bs
def CTy.mentionsFixed (a : String) (tm : Tm → Bool) (lt : LT → Bool) :
    List (String × CTy Tm LT) → Bool
  | [] => false
  | (_, t) :: ts => mentions a tm lt t || mentionsFixed a tm lt ts
termination_by structural ts => ts
end

def Form.mentions (a : String) (tm : Tm → Bool) (lt : LT → Bool) (f : Form Tm LT) : Bool :=
  CTy.mentionsForm a tm lt f

/-- A bound with the type parameters in its arguments replaced. -/
def Bound.subst (b : Bound Tm LT) (types : List (String × CTy Tm LT)) : Bound Tm LT :=
  { b with args := b.args.map (CTy.subst types id id),
           bindings := b.bindings.map fun (n, t) => (n, t.subst types id id) }

/-- `core.ctx.unsized`. -/
def CTy.unsized : CTy Tm LT → Bool
  | .slice _ | .str => true
  | _ => false

def CTy.isLogical : CTy Tm LT → Bool
  | .logical .. => true
  -- a logical trait value type (`core.any.held`)
  | .any _ _ (.logical ..) => true
  | _ => false

/-- A payload's values in the order of its types `Us`: the runtime values
`ts` and the logical values `lts`, each in its own order. -/
def mergePayload {α : Type} : List (CTy Tm LT) → List α → List α → List α
  | U :: Us, ts, lts =>
    if U.isLogical then
      match lts with
      | l :: ls => l :: mergePayload Us ts ls
      | [] => []
    else
      match ts with
      | t :: ts => t :: mergePayload Us ts lts
      | [] => []
  | [], _, _ => []

/-- What the core takes from the logic (`core.syntax.terms`): the kernel
judgement, the types and terms that describe runtime values, and the
propositions the rules ask proofs of. The core defines none of them. -/
structure Logic (Tm LT : Type) where
  /-- A logical variable as a term. -/
  var : String → Tm
  /-- The kernel judgement `L |- t : A`. -/
  hasType : List (String × LT) → Tm → LT → Prop
  /-- `Snap T`, the type of a runtime value's description. -/
  snap : CTy Tm LT → LT
  subst : Inst Tm LT → LT → LT
  /-- Does this premise concern the borrowed input itself? The type
  parameter and the binder are checked after actual substitution. -/
  takesLoan : String → String → String → Inst Tm LT → LT → Bool := fun _ _ _ _ _ => false
  /-- Only a loan of a real place has the trusted byte bound. -/
  partsEntry : Bool → Option String → List (String × LT) → Inst Tm LT → LT → LT :=
    fun _ _ _ _ A => A
  /-- An elimination rule for the sealed relation at a structural result.
  The result variable retains the type declared by the callee. -/
  partsResult : Option String → List (String × LT) → Inst Tm LT → LT → Option LT :=
    fun _ _ _ _ => none
  /-- Given a replayed side condition, return the actual goal and
  any implication available for this one proof argument. -/
  partsNeed : Inst Tm LT → LT → LT → LT × Option LT := fun _ _ condition => (condition, none)
  /-- A single scoped representation introduction at a needs entry.
  Recompute this fact even when replaying an already filled call. -/
  imageIntro : Option String → List (String × LT) → Inst Tm LT → LT → Option LT := fun _ _ _ _ => none
  substTm : Inst Tm LT → Tm → Tm
  /-- Substitution carries evidence (`core.check.evidence`, RFC 0089): a
  type before an instantiation, each projection of one of its parameters
  given the evidence of the bound it projects from where the instantiation
  gives evidence for that bound; and evidence under the
  instantiation, a parameter's bound becoming the evidence the
  instantiation gives for it. -/
  annotateEv : Inst Tm LT → CTy Tm LT → CTy Tm LT := fun _ T => T
  substEv : Inst Tm LT → Ev Tm LT → Ev Tm LT := fun _ e => e
  /-- The type mentions `final x` for some `x`. -/
  mentionsFinal : LT → Bool
  /-- The logical variable occurs in the logical type, or in the term
  (`core.any.witness`, `core.any.exit`). -/
  occurs : String → LT → Bool
  occursTm : String → Tm → Bool
  /-- The logical variables a type parameter of that name with those
  bounds brings into `L` (`core.check.trait`): what `open` adds for each
  type it binds (`core.any.kernel`). -/
  typeVarContext : String → List (Bound Tm LT) → List (String × LT)
  /-- Two logical types are equal given the proofs in scope and the proofs
  written (`core.check.call`). -/
  conv : List (String × LT) → List Tm → LT → LT → Prop
  /-- Two runtime types are equal up to their indices, likewise
  (`core.check.pack`). -/
  convTy : List (String × LT) → List Tm → CTy Tm LT → CTy Tm LT → Prop
  /-- The value of a constant. -/
  const : Const → Tm
  /-- The content of a function pointer: it grants nothing and no
  proposition examines it (`core.check.fn-address`). -/
  fnAddr : String → Tm
  /-- The part of a value at a field or a payload. -/
  part : Tm → RProj Tm → Tm
  /-- A value of the type given with the part at one step of a path, `x`,
  replaced by `f x`: `t{f := f t.f}` at a field, the list with its element
  at `i` so replaced at an element, and at a payload a case on `t` whose arm
  for that variant rebuilds it from `f` of its payload and whose other arms
  rebuild their variant unchanged (`core.check.call.part`). -/
  withPart : CTy Tm LT → Tm → RProj Tm → (Tm → Tm) → Tm
  /-- `len(&p)` of a slice of content `t`: its length, a `usize`
  (`core.check.len`). -/
  len : CTy Tm LT → Tm → Tm
  /-- The number of elements of a slice of content `t`, the model of its
  `len` (`core.check.element`). -/
  count : CTy Tm LT → Tm → Tm
  /-- The length an array type gives. -/
  lenOf : Len → Tm
  /-- The exact length and the snapshot for a fixed-width loan. -/
  widthEq : Tm → Len → LT
  fixed : CTy Tm LT → Tm → Len → Tm → Tm
  /-- The content of the element at the index model `i` of an array or a
  slice of content `t`, given `h : @(i < len)` (`core.check.element`). -/
  elem : CTy Tm LT → Tm → Tm → Tm → Tm
  /-- The content of the range `lo..hi` of an array or a slice of content
  `t`, a slice, given `f`, a proof that `hi` fits `usize`
  (`core.check.element`). A range that `covers` an array has the element
  list of `t` itself. -/
  range : CTy Tm LT → Tm → Tm → Tm → Tm → Tm
  /-- The range `lo..hi` covers an array of length `n`
  (`core.check.element`): `lo` is the literal 0 and `hi` is `n`, the same
  literal or the same const parameter. Nothing is computed or proved. -/
  covers : Tm → Tm → Tm → Bool := fun _ _ _ => false
  /-- The proof that the model of an index, a snapshot of the unsigned type
  of the width given, fits `usize`. -/
  indexFits : Nat → Tm → Tm
  struct : CTy Tm LT → List (String × Tm) → Tm
  variant : CTy Tm LT → String → List Tm → Tm
  /-- A tuple value of the tuple type given, from its components. -/
  tuple : CTy Tm LT → List Tm → Tm
  /-- An array value of the element type given, from its elements. -/
  array : CTy Tm LT → List Tm → Tm
  /-- `[t; n]`, of the element type given. -/
  repeated : CTy Tm LT → Tm → Len → Tm
  /-- The bounded byte offset of a field, if the record declares it. -/
  offsetOf : CTy Tm LT → String → Option Tm := fun _ _ => none
  /-- The content of the operand that names a const parameter: a `usize`
  whose model is the parameter's variable (`core.check.const`). -/
  constParam : String → Tm
  /-- `@(t === V(..))`, for a value of the type given: for an enum or
  union, that `t`'s variant is `V` (`core.check.select`). -/
  isVariant : CTy Tm LT → Tm → String → LT
  /-- `@(t === V(y..))`, for a value of the enum or `bool` type: the fact an
  arm of a `case` starts with, its payload named (`core.check.case`). -/
  variantEq : CTy Tm LT → Tm → String → List Tm → LT
  /-- `@False`, what `absurd` takes a proof of (`core.check.absurd`). -/
  falseProp : LT
  /-- The model of a snapshot of the unsigned integer type of the width
  given, a natural: what an index stands for in a path and in the
  propositions below (`core.check.element`). -/
  indexModel : Nat → Tm → Tm
  /-- Exclusive upper endpoint of an element, in mathematical naturals. -/
  nextIndex : Tm → Option Tm := fun _ => none
  /-- The value a primitive operation computes, over its parameters `x..`
  of the types given, where the logic states it (`core.check.prim`): a
  comparison's is its decider, a `Bool` that is `true` exactly when the
  comparison holds of the operands' models. `none` leaves the result a
  fresh variable. The first list names the operation's type parameters,
  whose snapshot types the value may name (`size_of<T>()`). -/
  primValue : Intrinsic → List String → List (String × CTy Tm LT) → CTy Tm LT → List String → Option Tm
  /-- `A := t`: the type of a variable defined as `t` (`core.ctx`). -/
  defined : LT → Tm → LT
  /-- Two terms the kernel converts to each other, given `L`
  (`core.check.join`). -/
  same : List (String × LT) → Tm → Tm → Prop := fun _ t u => t = u
  /-- `@(a === b)`, at the type of `a`, under `L` (`logic.transport`):
  none when `a` does not check. -/
  eqAt : List (String × LT) → Tm → Tm → Option LT := fun _ _ _ => none
  /-- `q.addr()`, the virtual address of the pointer `q`, a `u64`. -/
  virtual : Tm → Option Tm := fun _ => none
  /-- `q.addr()` for a value `q` of the pointer type given, which is `Ptr<T>`
  or an enum that is stored as one: 0 where there is no pointer. None for
  another type (`core.asm.mem.ptr`). -/
  pointerAddress : CTy Tm LT → Tm → Option Tm := fun _ _ => none
  /-- The form of an operand as a value of the type given, which is declared as
  `foundation::arch::Operand` is (`core.asm.form`). None for another type. -/
  form : LT → OperandForm Tm → Option Tm := fun _ _ => none
  /-- `Ptr`, the type of a pointer in logic. -/
  ptrTy : Option LT := none
  /-- The way of one step out of a value of the type given, in bytes, with
  what is known of it (`core.place.offset`). -/
  stepWay : CTy Tm LT → RProj Tm → Option (Tm × List LT) := fun _ _ => none
  /-- What is known of the address of the pointer `q` of a place of the type
  and, for a slice, the content given (`core.place.ptr`): the pointers named
  for the same place, with `none`, or for one around it, with the way from
  there; then the bounds and the alignment; then the facts of the ways. -/
  addressFacts : CTy Tm LT → Option Tm → Tm → List (Tm × Option (List Tm)) → List LT → Option LT :=
    fun _ _ _ _ _ => none
  /-- `@((b + i * c + n) mod 2^64 === q.addr())`, with `n` as `2^64 + n`
  where it is negative (`core.asm.mem.at`). -/
  addressIs : Tm → Option (Tm × Nat) → Int → Tm → Option LT := fun _ _ _ _ => none
  /-- `@(t === a)`, for the addresses `t` and `a` (`core.rval.ptr`). -/
  sameAddress : Tm → Tm → Option LT := fun _ _ => none
  /-- `b + i * c + n` modulo `2^64`, a `u64` (`core.asm.addr`). -/
  addressSum : Tm → Option (Tm × Nat) → Int → Option Tm := fun _ _ _ => none
  /-- `@(t < 2^b)`, for a `u64` `t` (`core.asm.part`). -/
  fitsPart : Nat → Tm → Option LT := fun _ _ => none
  /-- The unsigned integer of `b` bits that is the `u64` given, where the
  proof shows that it fits, or its lowest bits without one
  (`core.asm.part`). -/
  partOf : Nat → Tm → Option Tm → Option Tm := fun _ _ _ => none
  /-- `w`, a value of `motive a`, cast along `h : @(a === b)` to a value
  of `motive b`, under `L` (`logic.transport`): `Eq.rec` with the motive
  `fun z _ => motive z`. None when the logic does not represent the
  parts. -/
  cast : List (String × LT) → Tm → Tm → Tm → (Tm → LT) → Tm → Option Tm :=
    fun _ _ _ _ _ _ => none
  /-- `@(i < len)` (`core.check.element`). -/
  inBounds : Tm → Tm → LT
  /-- `@(lo <= hi && hi <= len)` -/
  rangeIn : Tm → Tm → Tm → LT
  /-- `@(i !== j)` (`core.check.apart`). -/
  ne : Tm → Tm → LT
  /-- `@(i < lo || hi <= i)` -/
  outside : Tm → Tm → Tm → LT
  /-- `@(hi1 <= lo2 || hi2 <= lo1)` -/
  rangesApart : Tm → Tm → Tm → Tm → LT

namespace Logic

variable (K : Logic Tm LT)

def substTy (σ : Inst Tm LT) (T : CTy Tm LT) : CTy Tm LT :=
  (K.annotateEv σ T).subst σ.types (K.substTm σ) (K.subst σ) (K.substEv σ)

/-- A bound under an instantiation: its arguments and its logical indices,
which may name the callee's logical parameters. -/
def substBound (σ : Inst Tm LT) (b : Bound Tm LT) : Bound Tm LT :=
  { b with args := b.args.map (K.substTy σ), indices := b.indices.map (K.substTm σ),
           bindings := b.bindings.map fun (n, t) => (n, K.substTy σ t) }

/-- The logical type of the fresh variable `r` that is the content of a
call's result, for a function with the signature `fs` and the result type
`R`, its parameters bound by `σ`: defined as the value a primitive operation
computes, where the logic states one (`core.check.call`,
`core.check.prim`, `core.ctx`). -/
def resultTy (fs : FnSig Tm LT) (σ : Inst Tm LT) (R : CTy Tm LT) : LT :=
  match fs.intrinsic.bind (K.primValue · (fs.typeParams.map (·.name)) (fs.params.map fun p => (p.1, p.2.2)) R (fs.needs.map (·.name))) with
  | some v => K.defined (K.snap (K.substTy σ R)) (K.substTm σ v)
  | none => K.snap (K.substTy σ R)

/-- The fields of a struct value as arguments for the sibling names its
field types mention (`core.check.unpack`). -/
def siblings (t : Tm) (fields : List (String × CTy Tm LT)) : Inst Tm LT :=
  Inst.fields (fields.map fun f => (f.1, K.part t (.field f.1)))

/-- The element type and the length of an array or a slice whose content is
`t` (`core.check.element`). -/
def elems : CTy Tm LT → Tm → Option (CTy Tm LT × Tm)
  | .array U n, _ => some (U, K.lenOf n)
  | .slice U, t => some (U, K.count (.slice U) t)
  | _, _ => none

end Logic

/-- The declarations the rules consult (`core.syntax.decls`). For the body of
a generic function, `D` is the program's declarations with the bounds of
that function's type parameters: `implements`, `copy` and `plain` answer for
a type parameter by its bounds, and `sig` selects a trait member by the
receiver's bound or by its one implementation (`core.check.trait`). A name
an `open` in the body binds is answered for in the same way, by its
binder's bounds (`core.any.open`, `Stmt.openedScope`). -/
structure Decls (Tm LT : Type) where
  /-- Both images of each argument fit its parameter (core.level.check). -/
  levelsOk : List (String × LT) → List (TyParam Tm LT) → List (CTy Tm LT) → Prop
  /-- A trait member call's evidence proves its receiver's trait, and what
  the member's default asks beyond it (`core.check.trait`). -/
  memberBounds : List (String × LT) → Target Tm LT → Prop
  /-- The signature of a function, a primitive operation or a trait member;
  a member's has Self and the trait's arguments replaced. -/
  sig : Callee Tm LT → List (Ev Tm LT) → Option (FnSig Tm LT)
  /-- The type implements the trait at the bound's arguments. -/
  implements : CTy Tm LT → Bound Tm LT → Prop
  /-- The evidence proves that the type meets the bound
  (`core.check.evidence`). The types in it are read in the logical context
  of the use (`core.level.check`). -/
  proves : List (String × LT) → Ev Tm LT → CTy Tm LT → Bound Tm LT → Prop
  copy : CTy Tm LT → Prop
  /-- A place of the type is only ever borrowed (`core.ctx.unsized`): a slice,
  text, a record with one of these as its final field
  (`layout.repr.transparent`), or an object that foreign code made
  (`foreign.object.foreign`). Only the slice or text itself has a length. -/
  unsized : CTy Tm LT → Bool := CTy.unsized
  /-- `core.ctx.own.cell`: discarded with no action. -/
  plain : CTy Tm LT → Prop
  /-- The trait value type is well formed (`core.any.type`): each binder
  names a trait at most once, its bounds in trait declaration order, and a
  run-time body holds no type binder inline (`gen.any.layout`). -/
  anyType : CTy Tm LT → Prop := fun _ => True
  /-- `drop` exists for the type (`core.ctx.drop`). -/
  droppable : CTy Tm LT → Prop
  /-- The fields of a struct type. A field's type mentions a sibling `f` as
  `fieldName f`. -/
  fields : CTy Tm LT → Option (List (String × CTy Tm LT))
  /-- The field is mentioned by the type of a sibling
  (`values.open.dependent`). -/
  dependedOn : CTy Tm LT → String → Prop
  /-- The fields may be taken apart here (`core.check.destruct`). -/
  destructible : CTy Tm LT → Option String → Prop
  /-- Declared `!Discard`: an open place of it keeps an enclosing obligation
  until `destruct` consumes it (`core.ctx.own`, `core.check.destruct`). -/
  linear : CTy Tm LT → Bool := fun _ => false
  /-- Implements `Drop` by itself: its `drop` takes the whole value, so an
  open place of it does not end (`values.open.owned`). -/
  dropImpl : CTy Tm LT → Bool := fun _ => false
  /-- Every part of a value may be discarded, whatever the type's own `drop`
  does (`core.check.drop-def`). -/
  partsDiscard : CTy Tm LT → Bool := fun _ => true
  /-- The variants of an enum type with their payloads; `true` and `false`
  for `bool`. -/
  variants : CTy Tm LT → Option (List (String × List (CTy Tm LT)))
  /-- The variants of a union type. -/
  union : CTy Tm LT → Option (List (String × List (CTy Tm LT)))
  /-- A static: its type and the term of its initializer
  (`core.check.static`). -/
  statics : String → Option (CTy Tm LT × Tm)
  /-- Whether a static is a `static mut`, whose storage the program writes. -/
  staticMut : String → Bool := fun _ => false
  /-- The callee is the `enter` of a scope trait: `Scope`, `ScopeMut`,
  `During` or `DuringMut`, each a language item. It is the trait's member, or
  the function an implementation of it names for `enter`
  (`core.check.enter`, `core.check.enter.key`). -/
  scopeEnter : Callee Tm LT → Bool := fun _ => false
  /-- The callee is the `exit` of a scope trait, likewise (`core.check.enter.pinned`). -/
  scopeExit : Callee Tm LT → Bool := fun _ => false
  /-- For a target of a scope trait's `enter` and the logical results it
  gave, the target of the `exit` the same implementation names, at the
  logical arguments of `enter` and then those results
  (`core.check.enter.pinned`). -/
  exitOf : Target Tm LT → List Tm → Option (Target Tm LT)
  /-- The width of `usize` on the target (`core.syntax.types`). -/
  usize : Nat
  /-- A plain value of the C ABI, which crosses by value
  (`core.check.foreign`, `foreign.value`). -/
  complete : CTy Tm LT → Prop
  /-- A right that foreign code may lend (`core.check.foreign`,
  `foreign.roots`): a sealed permission that claims nothing beyond itself. -/
  lendable : CTy Tm LT → Prop := fun _ => False
  /-- A Proverb object (`foreign.object`): a declared struct or enum that is
  not `Phantom` and has no parameters. Foreign code holds a pointer to one
  and never looks inside. -/
  object : CTy Tm LT → Prop := fun _ => False
  /-- What crosses by value as the one pointer it holds (`foreign.own.cross`):
  the right to use one object that foreign code made, with the duty to end it,
  or a box of an object of Proverb. -/
  owner : CTy Tm LT → Prop := fun _ => False
  /-- What foreign code gets as a struct of a tag and a union
  (`foreign.result`): an enum such as `Option` or `Result` over what may be a
  result itself. -/
  tagged : CTy Tm LT → Prop := fun _ => False
  /-- A value of the type exists only in checking: a Phantom type
  (`fn.erase.body`, `types.class.phantom`). -/
  erasable : CTy Tm LT → Prop
  /-- The struct type is sealed against code in the module
  (`perm.struct`, RFC 0080): it has a private field,
  and the module is neither the one that declares it nor a descendant of
  that one. Such code neither builds the struct nor opens its fields. -/
  sealedFrom : CTy Tm LT → Option String → Prop := fun _ _ => False
  /-- A Phantom type (`types.class.phantom`): its
  values have no runtime representation (`erase.phantom`). -/
  phantom : CTy Tm LT → Prop := fun _ => False
  /-- The register a value of the type is in, in asm code (`asm.reg`). -/
  register : CTy Tm LT → Option Register := fun _ => none
  /-- For the type of an instruction's operand in memory (`core.asm.mem`): the
  type of what it holds, and the variant that says so. -/
  memory : CTy Tm LT → Option (CTy Tm LT × String) := fun _ => none
  /-- `Address`, which stands for an address as a number (`core.asm.addr`):
  the name of its one field, a `u64`. -/
  address : CTy Tm LT → Option String := fun _ => none
  /-- The type `Merged<A, B>`, if the program declares one
  (`core.check.merged`). -/
  merged : CTy Tm LT → CTy Tm LT → Option (CTy Tm LT) := fun _ _ => none
  /-- The sides of a `Merged`. -/
  sides : CTy Tm LT → Option (CTy Tm LT × CTy Tm LT) := fun _ => none
  /-- The type may hold a `Merged`: it is one, or an associated type that an
  implementation may define as one, or has such a part. A place of the type
  is lent and nothing else: its two sides may be one place, so a value would
  hold that place twice (`core.check.merged`). -/
  lentOnly : CTy Tm LT → Prop := fun _ => False
  /-- The type has the classes a parameter with these marks asks for
  (`core.check.instance`): `Copy` where it is bounded so, `Discard` unless
  it is marked `?Discard`, and `Send` unless it is marked `?Send`. -/
  classes : TyParam Tm LT → CTy Tm LT → Prop := fun _ _ => True
  /-- What a struct, enum or union type gives to the parameters its
  declaration bounds `Closed`: types, and logical indices. -/
  markedArgs : CTy Tm LT → List (CTy Tm LT) × List Tm := fun _ => ([], [])
  /-- What evidence gives to the parameters that the implementations it
  names bound `Closed`, the implementations under it included. -/
  markedEvidence : Ev Tm LT → List (CTy Tm LT) × List Tm := fun _ => ([], [])
  /-- A type argument, given the logical context, has an exact type
  (`core.type.exact`). -/
  exact : List (String × LT) → CTy Tm LT → Prop := fun _ _ => True
  /-- A runtime type with its associated types replaced where they are
  known (`core.check.trait`): what `logic.transport` reads indices from. -/
  norm : CTy Tm LT → CTy Tm LT := id

/-- The fields of a struct type, or the components of a tuple by position. -/
def Decls.fieldsOf (D : Decls Tm LT) (T : CTy Tm LT) : Option (List (String × CTy Tm LT)) :=
  -- the declarations open a dependent tuple's components to their
  -- siblings' names (`types.tuple.dependent`); a tuple they do not know is
  -- one whose components mention none of the others
  (D.fields T).orElse fun _ => match T with
    | .tuple Us .. => some (Us.mapIdx fun i U => (toString i, U))
    | _ => none

/-- An unsized argument or result is passed by a borrow. -/
def Decls.sizedSignature (D : Decls Tm LT) (sig : FnSig Tm LT) : Bool :=
  sig.params.all (fun (_, m, t) => m != .val || !D.unsized t) &&
    match sig.ret with
    | .owned t => !D.unsized t
    | _ => true

/-! ## Contexts (`core.ctx`) -/

/-- `core.ctx.content`. An open place records each field's type, which for a
permission field is the type of what was put there (`core.check.put`), and
whether its enclosing obligation is outstanding (`core.ctx.own`,
`core.check.destruct`). -/
inductive Content (Tm LT : Type) where
  | whole (t : Tm)
  | opened (fields : List (String × CTy Tm LT × Content Tm LT)) (obligation : Bool)
  | moved
  /-- An open trait value place (`core.any.open`): the access `m` recorded
  at the `open`, the content `t` it had there, and its one component, the
  payload `p@any`, of type `ty` with content `payload`. -/
  | anyOpen (m : Mode) (t : Tm) (ty : CTy Tm LT) (payload : Content Tm LT)

/-- The path goes into the payload of a trait value place opened with read
access, which `p@any` keeps (`core.any.open`): nothing there is changed. -/
def Content.sharedOpenOn : Content Tm LT → List (RProj Tm) → Bool
  | .opened fs _, .field f :: π =>
    match fs.lookup f with
    | some (_, c) => c.sharedOpenOn π
    | none => false
  | .anyOpen m _ _ c, .any :: π => m == .shr || c.sharedOpenOn π
  | _, _ => false

/-- An open trait value place is somewhere in the content
(`core.any.exit`). -/
def Content.hasAnyOpen (c : Content Tm LT) : Bool :=
  match c with
  | .opened fs _ => fs.attach.any fun e =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      e.1.2.2.hasAnyOpen
  -- with owned access, an open trait value whose payload is moved out is
  -- moved-out (`core.any.exit`)
  | .anyOpen .val _ _ .moved => false
  | .anyOpen _ _ _ _ => true
  | _ => false
termination_by sizeOf c

/-- A listed field of an open product can change its value, but cannot
become available or disappear at a join (`core.check.join`). -/
def Content.wholePair : Content Tm LT → Content Tm LT → Bool
  | .whole _, .whole _ => true
  | _, _ => false

/-- Two contents have one shape: the same fields opened, with the same
obligation, moved-out in the same places and whole in the same
places, whatever the whole contents are (`core.check.join`). -/
def Content.sameShape (c d : Content Tm LT) : Bool :=
  match c, d with
  | .moved, .moved => true
  | .whole _, .whole _ => true
  | .opened fs ob, .opened gs ob' =>
    ob == ob' && fs.length == gs.length &&
      (fs.attach.zip gs).all fun eg =>
        have : sizeOf eg.1.1.2.2 < 1 + sizeOf fs + 1 := by
          have h := List.sizeOf_lt_of_mem eg.1.2
          have h2 : sizeOf eg.1.1.2.2 < sizeOf eg.1.1 := by
            rcases eg with ⟨⟨⟨a, b, c⟩, _⟩, _⟩
            simp
            omega
          omega
        eg.1.1.1 == eg.2.1 && eg.1.1.2.2.sameShape eg.2.2.2
  | _, _ => false
termination_by sizeOf c

/-- A partly moved content: opened, with every component moved-out, whole
or again partly moved, and at least one moved-out (`core.check.join`). -/
def Content.partlyMoved (c : Content Tm LT) : Bool :=
  match c with
  | .opened fs _ => fs.attach.all (fun e =>
        have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
          have h := List.sizeOf_lt_of_mem e.2
          have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
            rcases e with ⟨⟨a, b, c⟩, _⟩
            simp
            omega
          omega
        match e.1.2.2 with
        | .moved => true
        | .whole _ => true
        | .opened .. => e.1.2.2.partlyMoved
        | .anyOpen .. => false) &&
      fs.any fun e => match e.2.2 with | .moved => true | .opened .. => true | _ => false
  | _ => false
termination_by sizeOf c

/-- The whole components of a content, each with its type, the content of
a place of type `T` (`core.check.join`). -/
def Content.wholeLeaves (T : CTy Tm LT) (c : Content Tm LT) : List (Tm × CTy Tm LT) :=
  match c with
  | .whole t => [(t, T)]
  | .opened fs _ => fs.attach.flatMap fun (e : {x // x ∈ fs}) =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      e.1.2.2.wholeLeaves e.1.2.1
  | _ => []
termination_by sizeOf c

/-- The content with each whole component replaced by `name p`, where `p`
is the component's path of field names from the place (`core.check.join`). -/
def Content.renameLeaves (name : List String → Tm) (path : List String) (c : Content Tm LT) :
    Content Tm LT :=
  match c with
  | .whole _ => .whole (name path.reverse)
  | .opened fs ob => .opened (fs.attach.map fun (e : {x // x ∈ fs}) =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      (e.1.1, e.1.2.1, e.1.2.2.renameLeaves name (e.1.1 :: path))) ob
  | c => c
termination_by sizeOf c

/-- The whole components of a content, each with its path of field names
from the place, in the order of `wholeLeaves` (`core.check.join`). -/
def Content.wholePaths (T : CTy Tm LT) (path : List String) (c : Content Tm LT) :
    List (List String × CTy Tm LT) :=
  match c with
  | .whole _ => [(path.reverse, T)]
  | .opened fs _ => fs.attach.flatMap fun (e : {x // x ∈ fs}) =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      e.1.2.2.wholePaths e.1.2.1 (e.1.1 :: path)
  | _ => []
termination_by sizeOf c

/-- How a name of `G` is held: an owned local; a parameter held by `&` or
`&mut` or a name bound by a hold, which is `lent(M)` of
`core.ctx.content`; or the name of a tuple of places an accessor yields,
with each component's mode (`core.check.accessor`). -/
inductive Access where
  | owned
  | lent (exclusive : Bool)
  | yielded (exclusive : List Bool)
  deriving DecidableEq, Repr

/-- An entry of `G`. -/
structure Local (Tm LT : Type) where
  ty : CTy Tm LT
  access : Access := .owned
  content : Content Tm LT

/-- What a hold needs at its release. A hold of a path gives its content
back (`core.check.release`). A hold of an accessor call keeps the
substitution of the call, the `gives` entries that mention `final`, and the
final-content variable of each argument passed by `&mut`
(`core.check.accessor`). -/
inductive HoldKind (Tm LT : Type) where
  | path
  | accessor (σ : Inst Tm LT) (finals : List (String × LT)) (writes : List (RPlace Tm × Tm))
      (result : String)

/-- A hold in force (`core.check.hold`): the places it keeps held, each
with its mode, and what `enter` recorded on it
(`core.check.enter`, `core.check.enter.pinned`). -/
structure Hold (Tm LT : Type) where
  name : String
  held : List (RPlace Tm × Mode)
  kind : HoldKind Tm LT := .path
  entered : Bool := false
  /-- The hold's own place while a scope is entered through it by `&mut`:
  held by `&mut` until `exit`, so nothing reads or writes it past what the
  scope lent (`core.check.enter.exclusive`). -/
  own : Option (RPlace Tm) := none
  /-- The implementation's `exit` at the key `enter` returned: the only
  function that ends this entry (`core.check.enter.pinned`). -/
  exitFn : Option (Target Tm LT) := none
  exited : Bool := false

/-- The value of a whole content. -/
def Content.asWhole : Content Tm LT → Option Tm
  | .whole t => some t
  | _ => none

/-- `G` with its holds, and `L`: the pure logical variables, and the
permission variables, each there until it is used. `known` lists the places
whose variant a `case` arm or a `select` has fixed (`core.check.case`,
`core.check.select`). `payloads` holds, for a place a `case` on it has not
changed, the arm's value of it `V(y..)` over the payload's names: the place
keeps its content, and its payload `p@V` reads as `y..`
(`G[p@V -> payload]`). The first write through the payload sets the place
to that value. -/
structure State (Tm LT : Type) where
  locals : List (String × Local Tm LT) := []
  holds : List (Hold Tm LT) := []
  logic : List (String × LT) := []
  known : List (RPlace Tm × String) := []
  payloads : List (RPlace Tm × String × Tm) := []
  /-- The pointers named for places, in the order in which they were named
  (`core.place.ptr`), each place through no hold of a path (`State.home`). -/
  ptrs : List (RPlace Tm × String) := []
  /-- Those of the pointers whose place was written with run-time indices
  alone, so that it has an address at run time (`core.rval.addr`). -/
  located : List String := []
  /-- The names bound by the enclosing `open`s, type and logical, each with
  the trait value type of the place it was opened from (`core.any.open`). -/
  opened : List (String × CTy Tm LT) := []
  /-- The function's type and const parameters not bounded `Closed`, and
  the logical variables declared `Closed` (`core.any.witness`). -/
  openParams : List String := []
  closedVars : List String := []
  /-- The module of the function being checked (`FnSig.module`), against
  which sealed structs are closed (`perm.struct`). -/
  module : Option String := none

/-- The listed place, which evaluates no index. -/
def _root_.Proverb.CoreSpec.Listed.resolved (xv : Listed Tm) : RPlace Tm :=
  ⟨.loc xv.place, xv.fields.map .field⟩

/-- A join point's or loop's signature, with the state at its statement and
the plain locals that merge as unavailable (`core.check.join`,
`core.check.loop`). -/
structure JoinSig (Tm LT : Type) where
  listed : List (Listed Tm)
  params : List (String × LT)
  base : State Tm LT
  unavailable : List String := []
  /-- Unavailable locals that every jump has moved-out, which need not be
  plain (`values.open.join`). -/
  moved : List String := []
  /-- Locals that every jump leaves partly moved in one shape, each with
  that shape, whole components at the join's fresh variables
  (`core.check.join`, `values.open.join`). -/
  shaped : List (String × Content Tm LT) := []

/-- `J`. A loop contributes its head under its name and its exit under the
name with `.exit` appended. -/
abbrev Joins (Tm LT : Type) := List (String × JoinSig Tm LT)

namespace State

def lookup (S : State Tm LT) (x : String) : Option (Local Tm LT) := S.locals.lookup x

def setContent (S : State Tm LT) (x : String) (c : Content Tm LT) : State Tm LT :=
  { S with locals := S.locals.map fun e => if e.1 = x then (e.1, { e.2 with content := c }) else e }

def names (S : State Tm LT) : List String :=
  S.locals.map Prod.fst ++ S.holds.map Hold.name ++ S.logic.map Prod.fst

/-- Choose a name for a whole component at a partial join. An earlier
join can still bind the preferred path, even if its label is out of scope.
Each collision consumes one of at most `names.length` distinct candidates.
`Enters` also checks for collisions among the new binders. -/
def leafName (S : State Tm LT) (x : String) (fields : List String) : String :=
  let live := S.names
  let rec choose (name : String) : Nat → String
    | 0 => name
    | n+1 => if name ∈ live then choose (name ++ "'") n else name
  choose (x ++ "." ++ ".".intercalate fields) live.length

def fresh (S : State Tm LT) (x : String) : Prop := x ∉ S.names

def addLogic (S : State Tm LT) (xs : List (String × LT)) : State Tm LT :=
  { S with logic := S.logic ++ xs }

/-- Keep a named guarantee available as its original proof, including
for later entries of the same dependent telescope. Equations from
replay have their own name. Never shadow a caller's existing name. -/
def givesScope (S : State Tm LT) (K : Logic Tm LT) (σ : Inst Tm LT) (x : String) (A : LT) :
    State Tm LT :=
  let S' := S.addLogic [(x,A)]
  match K.partsResult S.module S.logic σ A with
  | none => S'
  | some elim =>
    let label := "#parts.result." ++ x
    if S'.names.contains label then S' else S'.addLogic [(label,elim)]

def imageScope (S : State Tm LT) (K : Logic Tm LT) (σ : Inst Tm LT) (A : LT)
    (intro : Option LT) : State Tm LT :=
  match intro.orElse (fun _ => K.imageIntro S.module S.logic σ A) with
  | some fact =>
    if S.logic.any (·.1 == "#image.intro") then S
    else S.addLogic [("#image.intro", fact)]
  | none => S

def addLocal (S : State Tm LT) (x : String) (l : Local Tm LT) : State Tm LT :=
  { S with locals := S.locals ++ [(x, l)] }

/-- The held place `x`, of type `T`, after a function that takes it by
`&mut` may have written it: its content is the new variable `w`
(`core.check.enter.exclusive`). -/
def rewritten (S : State Tm LT) (snap : CTy Tm LT → LT) (var : String → Tm) (x : String)
    (T : CTy Tm LT) (w : String) : State Tm LT :=
  (S.addLogic [(w, snap T)]).setContent x (.whole (var w))

def removeLocal (S : State Tm LT) (x : String) : State Tm LT :=
  { S with
    locals := S.locals.filter (·.1 ≠ x)
    ptrs := S.ptrs.filter fun e => e.1.root ≠ .loc x }

/-- The place that `p` is, past the names that holds of a path gave
(`core.place.ptr`): a hold's name stands for the place it holds. Holds are
newest last, and each holds a place of what was there before it. -/
def home (S : State Tm LT) (p : RPlace Tm) : RPlace Tm :=
  S.holds.reverse.foldl (fun p h =>
    match h.kind, h.held with
    | .path, [(rp, _)] => if p.root = .loc h.name then { rp with path := rp.path ++ p.path } else p
    | _, _ => p) p

/-- Every place a hold in force keeps held, with its mode; an exclusive
scope's own place is held by `&mut` (`core.check.enter.exclusive`). -/
def held (S : State Tm LT) : List (RPlace Tm × Mode) :=
  S.holds.flatMap fun h => h.held ++ (h.own.map fun p => (p, Mode.mut)).toList

/-- The place may be changed through its root: an owned local, a parameter
or hold name of mode `&mut`, or an exclusive component of a yielded tuple.
A static never (`core.check.static`). -/
def exclusive (S : State Tm LT) (p : RPlace Tm) : Prop :=
  match p.root with
  | .stat _ => False
  | .loc x =>
    match S.lookup x with
    | none => False
    | some l =>
      l.content.sharedOpenOn p.path = false ∧
      match l.access with
      | .owned => True
      | .lent e => e = true
      | .yielded es => ∃ i : Nat, p.path.head? = some (.field (toString i)) ∧ es[i]? = some true

/-- The place is in an owned local (`core.check.destruct`). -/
def owned (S : State Tm LT) (p : RPlace Tm) : Prop :=
  ∃ x l, p.root = .loc x ∧ S.lookup x = some l ∧ l.access = .owned

/-- `x` is an open name (`core.any.witness`): a type or const parameter
not bounded `Closed`, a name bound by an enclosing `open`, or a logical
variable not declared `Closed`. -/
def openName (S : State Tm LT) (x : String) : Prop :=
  x ∈ S.openParams ∨ x ∈ S.opened.map Prod.fst ∨
    (x ∈ S.logic.map Prod.fst ∧ x ∉ S.closedVars)

/-- The logical variables `xs` are closed from here on: bound as `Closed`
results of a call (`core.any.witness`). -/
def close (S : State Tm LT) (xs : List String) : State Tm LT :=
  { S with closedVars := S.closedVars ++ xs }

@[simp] theorem close_nil (S : State Tm LT) : S.close [] = S := by
  simp [close]

/-- The variant facts that survive a change of the place `p`: those about
places `p` is no part of at any positions its indices may name. -/
def forget [DecidableEq Tm] (S : State Tm LT) (p : RPlace Tm) : State Tm LT :=
  { S with
    known := S.known.filter fun e => !p.mayLead e.1
    payloads := S.payloads.filter fun e => !p.mayLead e.1 }

/-- The content of `p@V`, for `p` of content `t`: the arm's payload names
while a `case` on `p` has not changed it (`core.check.case`). -/
def payloadTerm [DecidableEq Tm] (K : Logic Tm LT) (S : State Tm LT) (p : RPlace Tm) (V : String)
    (t : Tm) : Tm :=
  match S.payloads.find? (fun e => e.1 = p && e.2.1 = V) with
  | some e => K.part e.2.2 (.payload V)
  | none => K.part t (.payload V)

/-- The payload entry a write of `p` goes through, if any. -/
def payloadUnder [DecidableEq Tm] (S : State Tm LT) (p : RPlace Tm) :
    Option (RPlace Tm × String × Tm) :=
  S.payloads.find? fun e => (e.1.push (.payload e.2.1)).prefixOf p

end State

/-! ## Places apart (`core.check.apart`) -/

/-- How two places stand: they do not overlap, they overlap, or they overlap
unless the proposition holds. -/
inductive Sep (LT : Type) where
  | disjoint
  | overlap
  | given (P : LT)

variable (K : Logic Tm LT) (D : Decls Tm LT)

/-- `core.check.apart` on two paths from one root. They overlap when one is
a prefix of the other. Where they first differ at two fields they do not
overlap. Where they first differ at an element or range of one array or
slice, they are apart given the proposition the rule names. -/
inductive PathSep : List (RProj Tm) → List (RProj Tm) → Sep LT → Prop
  /-- The sides of a `Merged` may be one place (`core.check.merged`). -/
  | sides {f g p q} : otherSide f = some g → PathSep (.field f :: p) (.field g :: q) .overlap
  | left {q} : PathSep [] q .overlap
  | right {p} : PathSep p [] .overlap
  | same {a p q s} : PathSep p q s → PathSep (a :: p) (a :: q) s
  | fields {f g p q} : f ≠ g → otherSide f ≠ some g → PathSep (.field f :: p) (.field g :: q) .disjoint
  | elems {i j p q} : i ≠ j → PathSep (.elem i :: p) (.elem j :: q) (.given (K.ne i j))
  | elemRange {i lo hi p q} :
      PathSep (.elem i :: p) (.range lo hi :: q) (.given (K.outside i lo hi))
  | rangeElem {i lo hi p q} :
      PathSep (.range lo hi :: p) (.elem i :: q) (.given (K.outside i lo hi))
  | ranges {lo1 hi1 lo2 hi2 p q} : (lo1, hi1) ≠ (lo2, hi2) →
      PathSep (.range lo1 hi1 :: p) (.range lo2 hi2 :: q)
        (.given (K.rangesApart lo1 hi1 lo2 hi2))

inductive PlaceSep : RPlace Tm → RPlace Tm → Sep LT → Prop
  | roots {a b} : a.root ≠ b.root → PlaceSep a b .disjoint
  | paths {a b s} : a.root = b.root → PathSep K a.path b.path s → PlaceSep a b s

/-- Two places overlap unless the rule shows they do not. -/
def Overlaps (a b : RPlace Tm) : Prop := ¬ PlaceSep K a b .disjoint

/-- A place that a call uses, how, and where it stands in the call's
arguments: for a part of an argument lent by `&mut`, the parameter and the
components and sides that lead to the part. -/
structure Use (Tm : Type) where
  place : RPlace Tm
  mode : Mode
  way : List String := []

def Use.plain (u : RPlace Tm × Mode) : Use Tm := ⟨u.1, u.2, []⟩

/-- The ways first part at the two sides of a `Merged`: the callee uses one
of the places at a time (`core.check.merged`). -/
def waysMerged : List String → List String → Bool
  | f :: p, g :: q => if f = g then waysMerged p q else otherSide f = some g
  | _, _ => false

/-- One use against the uses after it. A pair that overlaps and is not both
`&` takes the next proof of `apart` (`core.check.apart`). -/
inductive ApartFrom (L : List (String × LT)) :
    Use Tm → List (Use Tm) → List Tm → List Tm → Prop
  | nil {a us} : ApartFrom L a [] us us
  | shared {a b rest us us'} : a.mode = .shr → b.mode = .shr →
      ApartFrom L a rest us us' → ApartFrom L a (b :: rest) us us'
  | merged {a b rest us us'} : waysMerged a.way b.way = true →
      ApartFrom L a rest us us' → ApartFrom L a (b :: rest) us us'
  | disjoint {a b rest us us'} : PlaceSep K a.place b.place .disjoint →
      ApartFrom L a rest us us' → ApartFrom L a (b :: rest) us us'
  | proved {a b rest P u us us'} : ¬ (a.mode = .shr ∧ b.mode = .shr) →
      PlaceSep K a.place b.place (.given P) → K.hasType L u P →
      ApartFrom L a rest us us' → ApartFrom L a (b :: rest) (u :: us) us'

/-- The uses of one call are apart, by the proofs `us` in the order of the
pairs. -/
inductive ApartAll (L : List (String × LT)) : List (Use Tm) → List Tm → Prop
  | nil : ApartAll L [] []
  | cons {a rest us us'} : ApartFrom K L a rest us us' → ApartAll L rest us' →
      ApartAll L (a :: rest) us

namespace State

/-- A read of `p` is not a use against a hold in force: every hold of a
place that overlaps it is of mode `&` (`core.check.hold`). -/
def canRead (S : State Tm LT) (p : RPlace Tm) : Prop :=
  ∀ e ∈ S.held, Overlaps K e.1 p → e.2 = .shr

/-- Any other use of `p` is not a use against a hold in force: no hold is
of a place that overlaps it, and its root allows the change. -/
def canWrite (S : State Tm LT) (p : RPlace Tm) : Prop :=
  (∀ e ∈ S.held, ¬ Overlaps K e.1 p) ∧ S.exclusive p

end State

/-- `core.check.clear`: a local or a field of one, so no static, element or
range place, nor a payload. Writability is `canWrite`. -/
def RPlace.clearable (p : RPlace Tm) : Bool :=
  (p.root matches .loc _) && p.path.all fun j => j matches .field _

/-! ## Reading and writing a place -/

/-- The path stays inside one whole value, and at no level goes through a
field that a sibling's type mentions (`core.check.call.part`). -/
inductive Through : CTy Tm LT → List (RProj Tm) → Prop
  | nil {T} : Through T []
  | field {T fs f U π} : D.fieldsOf T = some fs → fs.lookup f = some U → ¬ D.dependedOn T f →
      Through U π → Through T (.field f :: π)
  | elem {T t U n i π} : K.elems T t = some (U, n) → Through U π → Through T (.elem i :: π)
  | fixed {U n pr π} : Through (.array U n) π → Through (.slice U) (.fixed n pr :: π)
  | range {T t U n lo hi π} : K.elems T t = some (U, n) → Through (.slice U) π →
      Through T (.range lo hi :: π)
  | payload {T vs V Us π} : (D.variants T = some vs ∨ D.union T = some vs) →
      vs.lookup V = some Us → Through (.tuple Us) π → Through T (.payload V :: π)

/-- The type of the part of a value of type `T` at one step of a path that
`Through` allows. -/
def stepTy (T : CTy Tm LT) : RProj Tm → CTy Tm LT
  | .field f => ((D.fieldsOf T).bind (·.lookup f)).getD T
  | .elem _ =>
    match T with
    | .array U _ | .slice U => U
    | _ => T
  | .fixed n _ => match T with
    | .slice U => .array U n
    | _ => T
  | .range _ _ =>
    match T with
    | .array U _ | .slice U => .slice U
    | _ => T
  | .payload V => (((D.variants T).orElse fun _ => D.union T).bind (·.lookup V)).elim T .tuple
  | .any => T

/-- The type at a path of fields from a place of type `T`, each step to a field
that there is. -/
def fieldTypeAt (T : CTy Tm LT) : List (RProj Tm) → Option (CTy Tm LT)
  | [] => some T
  | .field f :: π => do fieldTypeAt (← (← D.fieldsOf T).lookup f) π
  | _ => none

/-- `t`, of type `T`, with the part at a path replaced by `v`, composed
along the path (`core.check.call.part`). -/
def withPath (T : CTy Tm LT) (t : Tm) : List (RProj Tm) → Tm → Tm
  | [], v => v
  | j :: π, v => K.withPart T t j fun x => withPath (stepTy D T j) x π v

/-- `Replace T c π c' c1`: `c1` is the content `c` of a place of type `T`
with the content at the path `π` replaced by `c'`. The path goes down
through open places field by field. Inside a whole value only a whole part
is replaced, and the value becomes its old content with the part replaced
(`core.check.call.part`). -/
inductive Replace : CTy Tm LT → Content Tm LT → List (RProj Tm) → Content Tm LT →
    Content Tm LT → Prop
  | here {T c c'} : Replace T c [] c' c'
  | opened {T fs ob f U c π c' c1} : fs.lookup f = some (U, c) → Replace U c π c' c1 →
      Replace T (.opened fs ob) (.field f :: π) c'
        (.opened (fs.map fun e => if e.1 = f then (f, U, c1) else e) ob)
  | part {T t j π v} : Through K D T (j :: π) →
      Replace T (.whole t) (j :: π) (.whole v) (.whole (withPath K D T t (j :: π) v))
  /-- Through the payload of an open trait value place (`core.any.open`). -/
  | any {T m t U c π c' c1} : Replace U c π c' c1 →
      Replace T (.anyOpen m t U c) (.any :: π) c' (.anyOpen m t U c1)

variable [DecidableEq Tm]

/-- `G[p -> c]`. Only a place rooted in a local is written
(`core.check.static`). -/
def WritesHere (S : State Tm LT) (p : RPlace Tm) (c : Content Tm LT) (S' : State Tm LT) : Prop :=
  ∃ x l c1, p.root = .loc x ∧ S.lookup x = some l ∧ Replace K D l.ty l.content p.path c c1 ∧
    S' = (S.setContent x c1).forget p

/-- The type at a path of fields and elements in a type. -/
def tyAt (T : CTy Tm LT) : List (RProj Tm) → Option (CTy Tm LT)
  | [] => some T
  | .any :: _ => none
  | .field f :: π => do tyAt (← (← D.fieldsOf T).lookup f) π
  | j :: π => tyAt (stepTy D T j) π

/-- The sides of `Merged` places that may be the place at a path in a type
`T`, or a part of it, or hold it, though they are no part of the path, each
with its type (`core.check.merged`). -/
def twins (T : CTy Tm LT) : List (RProj Tm) → List (RProj Tm) → Option (List (List (RProj Tm) × CTy Tm LT))
  | _, [] => some []
  | before, j :: π => do
    let rest ← twins T (before ++ [j]) π
    let .field f := j | return rest
    let some g := otherSide f | return rest
    let q := before ++ [.field g]
    return (q, ← tyAt D T q) :: rest

/-- Each place in `qs`, a side of a `Merged` in the local `x`, gets a
content of which nothing is known (`core.check.merged`). -/
inductive Unknown (x : String) : State Tm LT → List (List (RProj Tm) × CTy Tm LT) → State Tm LT → Prop
  | nil {S} : Unknown x S [] S
  | cons {S S1 S2 q T w rest} : S.fresh w →
      WritesHere K D (S.addLogic [(w, K.snap T)]) ⟨.loc x, q⟩ (.whole (K.var w)) S1 →
      Unknown x S1 rest S2 → Unknown x S ((q, T) :: rest) S2

/-- `core.check.case`: a write through a payload a `case` fixed first sets
the place to the arm's value of it. `core.check.merged`: a write in one side
of a `Merged` leaves nothing known of the other. -/
def Writes (S : State Tm LT) (p : RPlace Tm) (c : Content Tm LT) (S' : State Tm LT) : Prop :=
  ∃ S1 x l qs, p.root = .loc x ∧ S.lookup x = some l ∧ twins D l.ty [] p.path = some qs ∧
    (match S.payloadUnder p with
    | none => WritesHere K D S p c S1
    | some e => ∃ S0, WritesHere K D S e.1 (.whole e.2.2) S0 ∧ WritesHere K D S0 p c S1) ∧
    Unknown K D x S1 qs S'

inductive WritesAll : State Tm LT → List (RPlace Tm × Tm) → State Tm LT → Prop
  | nil {S} : WritesAll S [] S
  | cons {S S1 S2 p t rest} : Writes K D S p (.whole t) S1 → WritesAll S1 rest S2 →
      WritesAll S ((p, t) :: rest) S2

/-- `core.check.literal`: a constant has its type, and an integer is in its
type's range. -/
inductive ConstOk : Const → CTy Tm LT → Prop
  | unsigned {n w z} : 0 ≤ n → n < 2 ^ w → ConstOk (.int n w false z) (.int w false z)
  | signed {n w z} : 0 < w → -(2 ^ (w - 1)) ≤ n → n < 2 ^ (w - 1) →
      ConstOk (.int n w true z) (.int w true z)
  | bool {b} : ConstOk (.bool b) .bool
  | char {c} : (c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000)) → ConstOk (.char c) .char
  | unit : ConstOk .unit (.tuple [])

/-- The names a call binds to the results its callee declares `Closed`
(`core.any.witness`). -/
def closedBinds (closed : List String) (binds : List String) (gives : List (String × LT)) : List String :=
  ((binds.zip gives).filter fun e => closed.contains e.2.1).map (·.1)

@[simp] theorem closedBinds_no_binds (closed : List String) (gives : List (String × LT)) :
    closedBinds closed [] gives = [] := by
  simp [closedBinds]

@[simp] theorem closedBinds_nil (binds : List String) (gives : List (String × LT)) :
    closedBinds [] binds gives = [] := by
  simp [closedBinds]

/-- A type mentions the name `x`, as a type parameter or opened type, or as
a logical variable (`core.any.witness`). -/
def tyMentions (T : CTy Tm LT) (x : String) : Prop :=
  T.mentions x (K.occursTm x) (K.occurs x) = true

/-- A type is closed (`core.any.witness`): it mentions no open name. -/
def TyClosed (S : State Tm LT) (T : CTy Tm LT) : Prop := ∀ x, S.openName x → ¬ tyMentions K T x

/-- A term is closed (`core.any.witness`): it mentions no open name. -/
def TmClosed (S : State Tm LT) (t : Tm) : Prop := ∀ x, S.openName x → K.occursTm x t = false

/-- At a `return`, the term given for a result declared `Closed` is closed
(`core.any.witness`). -/
def ClosedGives (S : State Tm LT) (closed : List String) (args : List (LArg Tm LT))
    (gives : List (String × LT)) : Prop :=
  ∀ e ∈ args.zip gives, e.2.1 ∈ closed → ∀ t, e.1 = .term t → TmClosed K S t

/-- The types and terms given for `Closed` parameters are closed. -/
def MarkedClosed (S : State Tm LT) (m : List (CTy Tm LT) × List Tm) : Prop :=
  (∀ T ∈ m.1, TyClosed K S T) ∧ (∀ t ∈ m.2, TmClosed K S t)

/-- `Closed` is a bound, checked where a bound is (`core.any.witness`): the
type argument and the logical index given for a parameter the signature
bounds `Closed` are closed, and so are those that the call's evidence gives
to the implementations it names. -/
def ClosedArgs (D : Decls Tm LT) (S : State Tm LT) (fs : FnSig Tm LT) (f : Target Tm LT) : Prop :=
  (∀ e ∈ fs.typeParams.zip f.types, e.1.name ∈ fs.closed → TyClosed K S e.2) ∧
  (∀ e ∈ fs.generic.zip f.indices, e.1.1 ∈ fs.closed → TmClosed K S e.2) ∧
  (∀ e ∈ f.evidence, MarkedClosed K S (D.markedEvidence e))

/-- The generic arguments of a target against a signature's parameters
(`core.check.call`, `core.check.trait`): each type argument meets its
bounds, and each logical index is checked by the kernel against its
declared type with the earlier arguments replaced. -/
inductive IndicesOk (L : List (String × LT)) : Inst Tm LT → List Tm → List (String × LT) →
    Inst Tm LT → Prop
  | nil {σ} : IndicesOk L σ [] [] σ
  | cons {σ σ' t ts y A ps} : K.hasType L t (K.subst σ A) →
      IndicesOk L (σ.bind y t) ts ps σ' → IndicesOk L σ (t :: ts) ((y, A) :: ps) σ'

/-- The evidence a call gives each type parameter's bounds, in order: the
bounds of the parameters in declaration order take `es` in turn. -/
def evidenceFor (typeParams : List (TyParam Tm LT)) (es : List (Ev Tm LT)) :
    List (String × List (Ev Tm LT)) :=
  (typeParams.foldl (fun (acc : List (String × List (Ev Tm LT)) × List (Ev Tm LT)) q =>
    (acc.1 ++ [(q.name, acc.2.take q.bounds.length)], acc.2.drop q.bounds.length)) ([], es)).1

/-- The evidence for the bounds of the callee's own type parameters. A
trait member call's evidence starts with that for the enclosing parameters:
its receiver's, which proves the full trait application, then what the
member's default asks beyond it (`Decls.memberBounds`, `core.check.trait`). -/
def Target.ownEvidence (f : Target Tm LT) (typeParams : List (TyParam Tm LT)) : List (Ev Tm LT) :=
  match f.callee with
  | .member .. => f.evidence.drop (f.evidence.length - (typeParams.map (·.bounds.length)).sum)
  | .fn _ => f.evidence

/-- The receiver and arguments of the trait whose member is called. -/
def Callee.args : Callee Tm LT → List (CTy Tm LT)
  | .member _ args _ _ => args
  | .fn _ => []

def Instantiates (L : List (String × LT)) (typeParams : List (TyParam Tm LT)) (generic : List (String × LT))
    (f : Target Tm LT) (σ : Inst Tm LT) : Prop :=
  D.memberBounds L f ∧
  f.types.length = typeParams.length ∧
  -- a generic body may move a value of its type parameter (`core.check.merged`)
  (∀ T ∈ f.callee.args ++ f.types, ¬ D.lentOnly T) ∧
  -- a const argument for a const parameter, and a type for any other
  kindsMatch typeParams f.types = true ∧
  D.levelsOk L typeParams f.types ∧
  -- one piece of evidence for each bound, in declaration order
  (f.ownEvidence typeParams).length = (typeParams.map (·.bounds.length)).sum ∧
  IndicesOk K L
    { types := (typeParams.map TyParam.name).zip f.types, params := typeParams
      evidence := evidenceFor typeParams (f.ownEvidence typeParams) }
    f.indices generic σ ∧
  -- a bound's indices may name the logical parameters, so it is read under
  -- the whole instantiation; each bound holds by its evidence
  (∀ e ∈ ((typeParams.zip f.types).flatMap fun e => e.1.bounds.map fun b => (e.2, b)).zip (f.ownEvidence typeParams),
    D.proves L e.2 e.1.1 (K.substBound σ e.1.2)) ∧
  -- a parameter bounded `Phantom` takes a Phantom type (`types.class.phantom`)
  (∀ e ∈ typeParams.zip f.types, e.1.phantom = true → D.phantom e.2) ∧
  -- and any parameter a type with the classes it asks for
  (∀ e ∈ typeParams.zip f.types, D.classes e.1 e.2) ∧
  -- a type parameter brings the exact type of its argument
  -- (`core.type.exact`)
  (∀ T ∈ f.types, D.exact L T)

mutual
/-- `p` names the resolved place `rp`, of type `T` with content `c`
(`core.syntax.places`, `core.check.element`, `core.check.static`,
`core.check.select`). A field of a whole struct is read at the struct's
content; its type has each sibling replaced by the sibling's value. -/
inductive PlaceOk : State Tm LT → Place Tm LT → RPlace Tm → CTy Tm LT → Content Tm LT → Prop
  | loc {S x T a c} : S.lookup x = some { ty := T, access := a, content := c } →
      PlaceOk S (.loc x) ⟨.loc x, []⟩ T c
  | stat {S x T t} : D.statics x = some (T, t) → PlaceOk S (.stat x) ⟨.stat x, []⟩ T (.whole t)
  | openField {S p rp T fs ob f U c} :
      PlaceOk S p rp T (.opened fs ob) → fs.lookup f = some (U, c) →
      PlaceOk S (.field p f) (rp.push (.field f)) U c
  | wholeField {S p rp T t fs f U} :
      PlaceOk S p rp T (.whole t) → D.fieldsOf T = some fs → fs.lookup f = some U →
      PlaceOk S (.field p f) (rp.push (.field f)) (K.substTy (K.siblings t fs) U)
        (.whole (K.part t (.field f)))
  /-- `core.check.element`. -/
  | elem {S p rp T t U n o w z i pr} :
      PlaceOk S p rp T (.whole t) → K.elems T t = some (U, n) →
      OperandOk S o (.int w false z) i S →
      K.hasType S.logic pr (K.inBounds (K.indexModel w i) n) →
      PlaceOk S (.elem p o pr) (rp.push (.elem (K.indexModel w i))) U
        (.whole (K.elem T t (K.indexModel w i) pr))
  /-- `core.check.array-loan`: the width fits this target and is the current
  length, even when the element has no representation. -/
  | fixed {S p rp U t n pr} :
      PlaceOk S p rp (.slice U) (.whole t) →
      (match n with
       | .lit k => k < 2 ^ D.usize
       | .param a => K.hasType S.logic (K.constParam a) (K.snap (.int D.usize false true))) →
      K.hasType S.logic pr (K.widthEq (K.count (.slice U) t) n) →
      PlaceOk S (.fixed p n pr) (rp.push (.fixed n pr)) (.array U n) (.whole (K.fixed U t n pr))
  | range {S p rp T t U n o1 o2 w z lo hi pr} :
      PlaceOk S p rp T (.whole t) → K.elems T t = some (U, n) →
      OperandOk S o1 (.int w false z) lo S → OperandOk S o2 (.int w false z) hi S →
      K.hasType S.logic pr (K.rangeIn (K.indexModel w lo) (K.indexModel w hi) n) →
      PlaceOk S (.range p o1 o2 pr) (rp.push (.range (K.indexModel w lo) (K.indexModel w hi))) (.slice U)
        (.whole (K.range T t (K.indexModel w lo) (K.indexModel w hi) (K.indexFits w hi)))
  /-- `p@V`, valid where the variant is known. -/
  | payload {S p rp T t vs V Us} :
      PlaceOk S p rp T (.whole t) → (rp, V) ∈ S.known →
      (D.variants T = some vs ∨ D.union T = some vs) → vs.lookup V = some Us →
      PlaceOk S (.payload p V) (rp.push (.payload V)) (.tuple Us)
        (.whole (S.payloadTerm K rp V t))
  /-- `p@any`, of an open trait value place (`core.any.open`). -/
  | anyPayload {S p rp T m t U c} :
      PlaceOk S p rp T (.anyOpen m t U c) →
      PlaceOk S (.anyPayload p) (rp.push .any) U c

/-- `core.check.move`, `core.check.copy`, `core.check.literal`,
`core.check.fn-address`: `o` has type `T` and value `t`, and leaves `S'`. A
C-ABI function that takes a right has no address, since foreign code passes
none. A
place whose type is a permission type is never moved, and a place inside a
whole value is not either: `Writes` moves out only a local or a field of an
open place. -/
inductive OperandOk : State Tm LT → Operand Tm LT → CTy Tm LT → Tm → State Tm LT → Prop
  | copy {S p rp T t} :
      PlaceOk S p rp T (.whole t) → D.copy T → D.unsized T = false → ¬ D.lentOnly T → S.canRead K rp →
      OperandOk S (.copy p) T t S
  | move {S S' p rp T t} :
      PlaceOk S p rp T (.whole t) → ¬ D.copy T → D.unsized T = false → ¬ D.lentOnly T → T.isLogical = false →
      S.canWrite K rp → Writes K D S rp .moved S' →
      OperandOk S (.move p) T t S'
  | const {S c T} : ConstOk c T → OperandOk S (.const c) T (K.const c) S
  /-- `core.check.const`: the kernel types the content where the parameter is
  in scope. -/
  | param {S n} : K.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true)) →
      OperandOk S (.param n) (.int D.usize false true) (K.constParam n) S
  | offsetOf {S record field v} : K.offsetOf record field = some v →
      K.hasType S.logic v (K.snap (.int D.usize false true)) →
      OperandOk S (.offsetOf record field) (.int D.usize false true) v S
  /-- `core.check.static-addr`: the place is in a static that is not a
  `static mut`, so it is never written and never freed. -/
  | staticAddr {S p x rp T t} :
      PlaceOk S p rp T (.whole t) → rp.root = .stat x → D.staticMut x = false → T.isLogical = false →
      OperandOk S (.staticAddr p) (.static T) t S
  | fnAddr {S g types indices es sig R σ} :
      D.sig (.fn g) es = some sig → sig.erased = false → sig.instruction = none → sig.needs = [] → sig.gives = [] →
      sig.ret = .owned R → (sig.cAbi = true → ∀ q ∈ sig.params, ¬ D.lendable q.2.2) →
      Instantiates K D S.logic sig.typeParams sig.generic ⟨.fn g, types, indices, es⟩ σ →
      ClosedArgs K D S sig ⟨.fn g, types, indices, es⟩ →
      OperandOk S (.fnAddr g types indices es)
        (if sig.cAbi then
          .externFn (sig.params.map fun q => q.2.1) (sig.params.map fun q => K.substTy σ q.2.2)
            (K.substTy σ R)
        else
          .fnPtr (sig.params.map fun q => q.2.1) (sig.params.map fun q => K.substTy σ q.2.2)
            (K.substTy σ R))
        (K.fnAddr g) S
end

end Proverb.CoreSpec
