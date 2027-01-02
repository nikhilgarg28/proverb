import Proverb.CoreSpec.Asm

/-!
# Chapter 13 core, as specified: the checking rules as relations

`Checks` is the judgement `D; J; G; L |- s : R` of `spec/13-core.md`
("Checking statements"), written as an inductive relation with one
constructor per rule. Rule ids are cited on each constructor. The relation
is the reference: the executable checker is to be shown to imply it, and
the compiler's core is to agree with it on the litmus corpus
(`issues/core-conformance.md`, step 1).

Two things are left abstract, as the chapter leaves them:

- logical terms and their types, with the kernel judgement `L |- t : A`
  (`core.syntax.terms`); see `Logic`;
- the global declarations `D` (`core.syntax.decls`); see `Decls`.

Where the chapter's text leaves a choice, the relation takes the reading
recorded in `lean/LOG.md` under "The chapter 13 relations".
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm]
variable (K : Logic Tm LT) (D : Decls Tm LT)

def modeOf (exclusive : Bool) : Mode := if exclusive then .mut else .shr

/-- The result of an accessor as one term: the content of its one place, or
the tuple of its components' contents (`core.check.accessor`). -/
def resultTerm : CTy Tm LT → List Tm → Tm
  | _, [t] => t
  | T, ts => K.tuple T ts

/-! ## Operands and arguments -/

inductive OperandsOk : State Tm LT → List (Operand Tm LT) → List (CTy Tm LT) → List Tm →
    State Tm LT → Prop
  | nil {S} : OperandsOk S [] [] [] S
  | cons {S S1 S2 o os T Ts t ts} : OperandOk K D S o T t S1 → OperandsOk S1 os Ts ts S2 →
      OperandsOk S (o :: os) (T :: Ts) (t :: ts) S2

/-- The place an operand uses, with the mode the overlap check treats it as
(`core.check.call`). -/
inductive OperandUses : State Tm LT → Operand Tm LT → List (RPlace Tm × Mode) → Prop
  | copy {S p rp T c} : PlaceOk K D S p rp T c → OperandUses S (.copy p) [(rp, .shr)]
  | move {S p rp T c} : PlaceOk K D S p rp T c → OperandUses S (.move p) [(rp, .val)]
  | const {S c} : OperandUses S (.const c) []
  | param {S n} : OperandUses S (.param n) []
  | offsetOf {S record field} : OperandUses S (.offsetOf record field) []
  | fnAddr {S g Ts is es} : OperandUses S (.fnAddr g Ts is es) []
  | staticAddr {S p} : OperandUses S (.staticAddr p) []

/-- The parts of a tuple of places (`core.check.place-tuple`): each is a whole
place that can be read (`&`) or written (`&mut`), with its type and content. -/
inductive PartsOk (excl : Bool) : State Tm LT → List (Place Tm LT) → List (RPlace Tm) →
    List (CTy Tm LT) → List Tm → Prop
  | nil {S} : PartsOk excl S [] [] [] []
  | cons {S q rp T t qs rps Ts ts} :
      PlaceOk K D S q rp T (.whole t) →
      (if excl then S.canWrite K rp else S.canRead K rp) →
      PartsOk excl S qs rps Ts ts →
      PartsOk excl S (q :: qs) (rp :: rps) (T :: Ts) (t :: ts)

/-- How a place passed by `&mut` is written after the call
(`core.check.call.part`): the place that gets the fresh content, its type,
and what the argument then holds, given that content. -/
structure Lent (Tm LT : Type) where
  place : RPlace Tm
  ty : CTy Tm LT
  final : Tm → Tm
  /-- The place is an array that the argument, a range, covers. -/
  whole : Bool := false

/-- `p` is a range that covers the array at `rp`, of type `T`, and `f v` is
its content where the array's is `v` (`core.check.element`). -/
inductive Covers : State Tm LT → Place Tm LT → RPlace Tm → CTy Tm LT → (Tm → Tm) → Prop
  | intro {S p rp U U' l t n o1 o2 w z lo hi pr} :
      PlaceOk K D S p rp (.array U l) (.whole t) → K.elems (.array U l) t = some (U', n) →
      OperandOk K D S o1 (.int w false z) lo S → OperandOk K D S o2 (.int w false z) hi S →
      K.covers (K.indexModel w lo) (K.indexModel w hi) n = true →
      Covers S (.range p o1 o2 pr) rp (.array U l)
        (fun v => K.range (.array U l) v (K.indexModel w lo) (K.indexModel w hi) (K.indexFits w hi))

/-- The write of a place `p`, resolved to `rp` of type `T`, passed by
`&mut` (`core.check.call.part`): a range that covers an array gives the
array a fresh content, and any other place gets one of its own type. -/
inductive LentOk (S : State Tm LT) (p : Place Tm LT) (rp : RPlace Tm) (T : CTy Tm LT) :
    Lent Tm LT → Prop
  | whole {ra A f} : Covers K D S p ra A f →
      LentOk S p rp T { place := ra, ty := A, final := f, whole := true }
  | part : (∀ ra A f, ¬ Covers K D S p ra A f) →
      LentOk S p rp T { place := rp, ty := T, final := id }

/-- The writes of the parts of a tuple of places passed by `&mut`. -/
inductive LentsOk (S : State Tm LT) : List (Place Tm LT) → List (RPlace Tm) → List (CTy Tm LT) →
    List (Lent Tm LT) → Prop
  | nil : LentsOk S [] [] [] []
  | cons {p rp T l ps rps Ts ls} : LentOk K D S p rp T l → LentsOk S ps rps Ts ls →
      LentsOk S (p :: ps) (rp :: rps) (T :: Ts) (l :: ls)

/-- The fresh content of a part of a tuple of places: what the components
`path` lead to in the tuple's `v`. -/
def lentPart (v : Tm) (path : List String) : Tm :=
  path.foldl (fun t f => K.part t (.field f)) v

/-- The type of what a step of the shape of an argument lent by `&mut`
joins, given the types of its parts. -/
def lentTy : Join → List (CTy Tm LT) → Option (CTy Tm LT)
  | .place, _ => none
  | .tuple _, Ts => some (.tuple Ts)
  | .merged, [A, B] => D.merged A B
  | .merged, _ => none

/-- The type and the content of a tuple or a `Merged` of places of the shape
`shape`, given those of its parts. -/
def lentTuple (shape : List Join) (parts : List (CTy Tm LT × Tm)) : Option (CTy Tm LT × Tm) :=
  groupFold (fun j ps => do
    let T ← lentTy D j (ps.map (·.1))
    let ts := ps.map (·.2)
    return (T, if j = .merged then K.struct T (j.names.zip ts) else K.tuple T ts))
    shape parts

/-- The final content of a tuple of places of types `Ts` whose parts'
fresh contents `news` are in `v`: `v`, unless a part covers an array, when
it is the tuple of what the parts hold. -/
def lentFinal (shape : List Join) (Ts : List (CTy Tm LT)) (ls : List (Lent Tm LT))
    (news : List Tm) (v : Tm) : Option Tm :=
  if ls.any (·.whole) then
    (lentTuple K D shape (Ts.zip (ls.zipWith (·.final ·) news))).map (·.2)
  else some v

mutual
/-- A shared tuple of places against the type `U` that the parameter has
there, with its value (`core.check.place-tuple`,
`core.check.place-tuple.proofs`). A tuple gives a place or a tuple of places
for each component but a proof, and a term for each proof. A type with a
logical component that is not a proof (`ps`) takes one place. -/
inductive GroupOk (S : State Tm LT) : Grouped Tm (CTy Tm LT × Tm) → CTy Tm LT → Tm → Prop
  | leaf {T U t} : K.convTy S.logic [] T U → GroupOk S (.leaf (T, t)) U t
  | node {parts es U Us ps fs vs} :
      D.norm U = .tuple Us ps → ps.length = (Us.filter (·.isLogical)).length →
      D.fieldsOf (.tuple Us ps) = some fs →
      GroupComps S {} fs parts es vs → GroupOk S (.node parts es) U (K.tuple (.tuple Us ps) vs)
  /-- `core.check.merged`: shared, a `Merged` is lent as the pair of its
  sides. -/
  | merged {g h U A B a b} :
      D.sides U = some (A, B) → GroupOk S g A a → GroupOk S h B b →
      GroupOk S (.node [g, h] []) U (K.struct U [(leftSide, a), (rightSide, b)])

/-- The components `fs` of a shared tuple of places, in order, each at its
type with the values before it in place of their names, as those of a tuple
built by value are (`TupleComps`). -/
inductive GroupComps (S : State Tm LT) : Inst Tm LT → List (String × CTy Tm LT) →
    List (Grouped Tm (CTy Tm LT × Tm)) → List Tm → List Tm → Prop
  | nil {σ} : GroupComps S σ [] [] [] []
  | proof {σ f U fs parts e es vs A F} :
      K.substTy σ U = .logical A F → K.hasType S.logic e A →
      GroupComps S (σ.bind (fieldName f) e) fs parts es vs →
      GroupComps S σ ((f, U) :: fs) parts (e :: es) (e :: vs)
  | part {σ f U fs g parts v es vs} :
      (K.substTy σ U).isLogical = false → GroupOk S g (K.substTy σ U) v →
      GroupComps S (σ.bind (fieldName f) v) fs parts es vs →
      GroupComps S σ ((f, U) :: fs) (g :: parts) es (v :: vs)
end

/-- The argument is one that only an instruction takes: a place in memory
(`core.asm.mem`), a part of a register (`core.asm.part`) or an address
(`core.asm.addr`). -/
def Arg.instructionOnly : Arg Tm LT → Bool
  | .mem .. | .memAt .. | .part .. | .addr .. => true
  | _ => false

/-- The rule that keeps the argument for instructions. -/
def Arg.instructionRule : Arg Tm LT → String
  | .part .. => "core.asm.part"
  | .addr .. => "core.asm.addr"
  | _ => "core.asm.mem"

/-- `p` names a place whose address may be spoken of (`core.place.ptr`): any
place, with a value or without, and, past an index that is a term, any of
its elements and fields. -/
inductive PlaceAt : State Tm LT → Place Tm LT → RPlace Tm → CTy Tm LT → Content Tm LT → Prop
  | place {S p rp T c} : PlaceOk K D S p rp T c → PlaceAt S p rp T c
  | elemAt {S p rp T t U n i h} :
      PlaceAt S p rp T (.whole t) → K.elems T t = some (U, n) →
      K.hasType S.logic h (K.inBounds i n) →
      PlaceAt S (.elemAt p i h) (rp.push (.elem i)) U (.whole (K.elem T t i h))
  | field {S p rp T t fs f U} :
      PlaceAt S p rp T (.whole t) → D.fieldsOf T = some fs → fs.lookup f = some U →
      PlaceAt S (.field p f) (rp.push (.field f)) (K.substTy (K.siblings t fs) U)
        (.whole (K.part t (.field f)))

/-- Two steps are one, their indices equal by definition. -/
def SameStep (S : State Tm LT) : RProj Tm → RProj Tm → Prop
  | .elem i, .elem j => K.same S.logic i j
  | .range a b, .range c d => K.same S.logic a c ∧ K.same S.logic b d
  | a, b => a = b

/-- `r` is named for the place `rp` or for one around it: the steps from there
to `rp` (`core.place.ptr`). -/
def NamedAround (S : State Tm LT) (e : RPlace Tm × String) (rp : RPlace Tm) (rest : List (RProj Tm)) : Prop :=
  e ∈ S.ptrs ∧ e.1.root = rp.root ∧ ∃ front, rp.path = front ++ rest ∧ Forall₂ (SameStep K S) e.1.path front

/-- A place that has an address (`core.place.ptr`): no register, no payload,
and no tuple that may be a tuple of places. `lent`
says that the root is a parameter or a name that an accessor gave. -/
def hasAddress (root : CTy Tm LT) (rp : RPlace Tm) (T : CTy Tm LT) (lent : Bool) : Bool :=
  (D.register root).isNone && (D.register T).isNone && !T.isLogical &&
  rp.path.all (fun j => !(j matches .payload _ | .any)) &&
  !(lent && T matches .tuple _ && inTuples root rp.path)
where
  inTuples : CTy Tm LT → List (RProj Tm) → Bool
    | .tuple _, [] => true
    | .tuple Ts, .field f :: π => inTuples (stepTy D (.tuple Ts) (.field f)) π
    | _, _ => false

/-- The type of the root of a place, and whether it is a parameter by `&` or
`&mut` or a name that an accessor gave. -/
def rootOf (S : State Tm LT) (rp : RPlace Tm) : Option (CTy Tm LT × Bool) :=
  match rp.root with
  | .loc x => (S.lookup x).map fun l => (l.ty, !(l.access matches .owned))
  | .stat x => (D.statics x).map fun s => (s.1, false)

/-- The types of the places on a path, each before its step. -/
def alongPath (T : CTy Tm LT) : List (RProj Tm) → List (CTy Tm LT × RProj Tm)
  | [] => []
  | j :: π => (T, j) :: alongPath (stepTy D T j) π

/-- For each of the pointers `ptrs` named for `rp` or for a place around it,
in order: the pointer, with `none`, or with the ways of the steps from there. -/
inductive WaysOk (S : State Tm LT) (rp : RPlace Tm) (R : CTy Tm LT) :
    List (RPlace Tm × String) → List (Tm × Option (List (Tm × List LT))) → Prop
  | nil : WaysOk S rp R [] []
  | same {e es out} : NamedAround K S e rp [] → WaysOk S rp R es out →
      WaysOk S rp R (e :: es) ((K.var e.2, none) :: out)
  | around {e es out rest ways} : rest ≠ [] → NamedAround K S e rp rest →
      Forall₂ (fun j w => K.stepWay j.1 j.2 = some w)
        ((alongPath D R rp.path).drop e.1.path.length) ways →
      WaysOk S rp R es out → WaysOk S rp R (e :: es) ((K.var e.2, some ways) :: out)
  | other {e es out} : (∀ rest, ¬ NamedAround K S e rp rest) → WaysOk S rp R es out →
      WaysOk S rp R (e :: es) out

/-- The number of the operand `o`, a `u64` that a register holds. -/
def NumberOk (S : State Tm LT) (o : Operand Tm LT) (n : Tm) : Prop :=
  ∃ p t, o = .copy p ∧ OperandOk K D S o (.int 64 false false) t S ∧ n = K.indexModel 64 t

/-- The numbers `b` and `i` that the registers of a sum hold, in range
(`core.asm.mem.at`). -/
def SumOk (S : State Tm LT) (a : AddrSum Tm LT) (b : Tm) (i : Option (Tm × Nat)) : Prop :=
  NumberOk K D S a.base b ∧
    (match a.index, i with
      | none, none => True
      | some (o, k), some (n, k') => NumberOk K D S o n ∧ k' = k ∧ k ∈ [1, 2, 4, 8, 16]
      | _, _ => False) ∧
    -2147483648 ≤ a.disp ∧ a.disp ≤ 2147483647

/-- `core.asm.mem.at`: the address is that of the place `rp`. -/
def AddressOk (S : State Tm LT) (rp : RPlace Tm) (a : MemAddr Tm LT) : Prop :=
  ∃ e b i A, NamedAround K S e (S.home rp) [] ∧ SumOk K D S a.toAddrSum b i ∧
    K.addressIs b i a.disp (K.var e.2) = some A ∧ K.hasType S.logic a.proof A

/-- The place is one of the function's own, or a part of one, so the compiler
knows where it is (`core.asm.mem`). -/
def OnFrame (S : State Tm LT) (rp : RPlace Tm) : Prop :=
  ∃ x l, rp.root = .loc x ∧ S.lookup x = some l ∧ l.access = .owned

/-- A place of type `T` at an address may be the operand for a `U`: they are
one type, or unsigned integers of one width, whose numbers are the same
(`core.asm.mem.at`). -/
inductive MemType (S : State Tm LT) (T U : CTy Tm LT) : Prop
  | same : K.convTy S.logic [] T U → MemType S T U
  | width {b s s'} : T = .int b false s → U = .int b false s' → MemType S T U

/-- A place that holds a pointer, for an instruction that reads a `u64`,
which gets the pointer's address `u` (`core.asm.mem.ptr`). -/
def PointerRead (T U : CTy Tm LT) (t u : Tm) : Prop :=
  D.usize = 64 ∧ U = .int 64 false false ∧ K.pointerAddress T t = some u

/-- What an operand in memory of type `M` holds before an instruction writes
it, `d`, for a place with the content `c`: the variant `V` of the place's
value, or, where it has none, a fresh `M` (`core.asm.mem`). `L` is the
logical variable that takes. -/
inductive MemBefore (S : State Tm LT) (M : CTy Tm LT) (V : String) :
    Content Tm LT → Tm → List (String × LT) → Prop
  | whole {t} : MemBefore S M V (.whole t) (K.variant M V [t]) []
  | moved {u} : S.fresh u → MemBefore S M V .moved (K.var u) [(u, K.snap M)]

/-- The runtime arguments of a call against its parameters
(`core.check.call`). Each parameter is bound to its argument's value. A
place passed by `&mut` gets a fresh variable for its content after the
call, bound to `final x`, or, where the place covers an array, for the
array's (`LentOk`); the write of that variable to the place is returned, to be done when the call returns or the hold of an accessor call
is released. Every place used is returned for the overlap check, and,
apart, the places passed by `&` or `&mut`: those an accessor call keeps
held until its release. An operand passed by value is read or moved at the
call and is not held (`core.check.accessor`). -/
inductive ArgsOk : State Tm LT → List (Arg Tm LT) → List (String × Mode × CTy Tm LT) →
    Inst Tm LT → State Tm LT → Inst Tm LT → List (RPlace Tm × Tm) →
    List (Use Tm) → List (RPlace Tm × Mode) → Prop
  | nil {S σ} : ArgsOk S [] [] σ S σ [] [] []
  | val {S S1 S2 o x T P t as ps σ σ2 ws u used held} :
      OperandOk K D S o T t S1 → OperandUses K D S o u → K.convTy S.logic [] T (K.substTy σ P) →
      ArgsOk S1 as ps (σ.bind x t) S2 σ2 ws used held →
      ArgsOk S (.val o :: as) ((x, .val, P) :: ps) σ S2 σ2 ws (u.map .plain ++ used) held
  | shr {S S2 p rp x T P t as ps σ σ2 ws used held} :
      PlaceOk K D S p rp T (.whole t) → S.canRead K rp → K.convTy S.logic [] T (K.substTy σ P) →
      ArgsOk S as ps (σ.bind x t) S2 σ2 ws used held →
      ArgsOk S (.shr p :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws (.plain (rp, .shr) :: used)
        ((rp, .shr) :: held)
  | mut {S S2 p rp x T P t v l as ps σ σ2 ws used held} :
      PlaceOk K D S p rp T (.whole t) → S.canWrite K rp → K.convTy S.logic [] T (K.substTy σ P) →
      LentOk K D S p rp T l → S.fresh v →
      ArgsOk (S.addLogic [(v, K.snap l.ty)]) as ps
        ((σ.bind x t).bind (finalName x) (l.final (K.var v))) S2 σ2 ws used held →
      ArgsOk S (.mut p :: as) ((x, .mut, P) :: ps) σ S2 σ2 ((l.place, K.var v) :: ws)
        (.plain (rp, .mut) :: used) ((rp, .mut) :: held)
  /-- `core.check.place-tuple`: each part is read as a `&` argument; the
  tuple's type and content are its parts'. -/
  | shrs {S S2 qs rps Ts ts x P as ps σ σ2 ws used held} :
      PartsOk K D false S qs rps Ts ts →
      K.convTy S.logic [] (.tuple Ts) (K.substTy σ P) →
      ArgsOk S as ps (σ.bind x (K.tuple (.tuple Ts) ts)) S2 σ2 ws used held →
      ArgsOk S (.shrs qs :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws (rps.map (fun rp => .plain (rp, .shr)) ++ used)
        (rps.map (·, .shr) ++ held)
  | group {S S2 qs shape proofs rps Ts ts x P as ps σ σ2 ws used held g t} :
      PartsOk K D false S qs rps Ts ts →
      groupPlaces shape proofs (Ts.zip ts) = some g →
      GroupOk K D S g (K.substTy σ P) t →
      ArgsOk S as ps (σ.bind x t) S2 σ2 ws used held →
      ArgsOk S (.group qs shape proofs :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws
        (rps.map (fun rp => .plain (rp, .shr)) ++ used) (rps.map (·, .shr) ++ held)
  /-- Each part is written as a `&mut` argument; after the call it holds
  what its place in the tuple has in the tuple's fresh content, or, where it
  covers an array, the array does. The tuple's type is a plain one, so no
  part's type names the content of another. Places of the two sides of a
  `Merged` need not be apart (`core.check.merged`), so each use carries the
  way to its place. -/
  | muts {S S2 qs shape rps Ts ts ls T T' t f paths x P v as ps σ σ2 ws used held} :
      PartsOk K D true S qs rps Ts ts →
      lentTuple K D (mutShape qs.length shape) (Ts.zip ts) = some (T, t) →
      K.convTy S.logic [] T (K.substTy σ P) → LentsOk K D S qs rps Ts ls → S.fresh v →
      groupFold (lentTy D) (mutShape qs.length shape) (ls.map (·.ty)) = some T' →
      groupPaths qs.length (mutShape qs.length shape) = some paths →
      lentFinal K D (mutShape qs.length shape) Ts ls (paths.map (lentPart K (K.var v))) (K.var v)
        = some f →
      ArgsOk (S.addLogic [(v, K.snap T')]) as ps ((σ.bind x t).bind (finalName x) f)
        S2 σ2 ws used held →
      ArgsOk S (.muts qs shape :: as) ((x, .mut, P) :: ps) σ S2 σ2
        (ls.zipWith (fun l path => (l.place, lentPart K (K.var v) path)) paths ++ ws)
        (rps.zipWith (fun rp path => ⟨rp, .mut, x :: path⟩) paths ++ used)
        (rps.map (·, .mut) ++ held)
  /-- `core.asm.mem`: the instruction reads the place, which is no use of it
  that outlasts the read. -/
  | memRead {S S2 p rp x T P t u as ps σ σ2 ws used held} :
      PlaceOk K D S p rp T (.whole t) → OnFrame S rp → D.copy T → T.unsized = false →
      D.register T = none →
      S.canRead K rp →
      (K.convTy S.logic [] T (K.substTy σ P) ∧ u = t ∨ PointerRead K D T (K.substTy σ P) t u) →
      ArgsOk S as ps (σ.bind x u) S2 σ2 ws used held →
      ArgsOk S (.mem .val p :: as) ((x, .val, P) :: ps) σ S2 σ2 ws used held
  /-- A place lent to an instruction as a value of a memory operand's type,
  which holds the place's content. -/
  | memShr {S S2 p rp x T P U V t u as ps σ σ2 ws used held} :
      PlaceOk K D S p rp T (.whole t) → OnFrame S rp → D.copy T → T.unsized = false →
      D.register T = none →
      S.canRead K rp → D.memory (K.substTy σ P) = some (U, V) →
      (K.convTy S.logic [] T U ∧ u = t ∨ PointerRead K D T U t u) →
      ArgsOk S as ps (σ.bind x (K.variant (K.substTy σ P) V [u])) S2 σ2 ws used held →
      ArgsOk S (.mem .shr p :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws (.plain (rp, .shr) :: used)
        ((rp, .shr) :: held)
  /-- A place that an instruction writes. It needs no value: then nothing is
  known of what the operand holds before. After the call the place has a
  value, and the operand holds it. -/
  | memMut {S S2 p rp x T P U V c d L v as ps σ σ2 ws used held} :
      PlaceOk K D S p rp T c → OnFrame S rp → D.copy T → T.unsized = false →
      D.register T = none →
      S.canWrite K rp → D.memory (K.substTy σ P) = some (U, V) → K.convTy S.logic [] T U →
      MemBefore K S (K.substTy σ P) V c d L → (S.addLogic L).fresh v →
      ArgsOk ((S.addLogic L).addLogic [(v, K.snap T)]) as ps
        ((σ.bind x d).bind (finalName x) (K.variant (K.substTy σ P) V [K.var v])) S2 σ2 ws used held →
      ArgsOk S (.mem .mut p :: as) ((x, .mut, P) :: ps) σ S2 σ2 ((rp, K.var v) :: ws)
        (.plain (rp, .mut) :: used) ((rp, .mut) :: held)
  /-- `core.asm.mem.at`: as the three rules above, for a place whose address the
  registers are shown to hold, wherever it is. -/
  | memAtRead {S S2 p a rp x T P t u as ps σ σ2 ws used held} :
      PlaceAt K D S p rp T (.whole t) → AddressOk K D S rp a → D.copy T → T.unsized = false →
      D.register T = none →
      S.canRead K rp →
      (MemType K S T (K.substTy σ P) ∧ u = t ∨ PointerRead K D T (K.substTy σ P) t u) →
      ArgsOk S as ps (σ.bind x u) S2 σ2 ws used held →
      ArgsOk S (.memAt .val p a :: as) ((x, .val, P) :: ps) σ S2 σ2 ws used held
  | memAtShr {S S2 p a rp x T P U V t u as ps σ σ2 ws used held} :
      PlaceAt K D S p rp T (.whole t) → AddressOk K D S rp a → D.copy T → T.unsized = false →
      D.register T = none →
      S.canRead K rp → D.memory (K.substTy σ P) = some (U, V) →
      (MemType K S T U ∧ u = t ∨ PointerRead K D T U t u) →
      ArgsOk S as ps (σ.bind x (K.variant (K.substTy σ P) V [u])) S2 σ2 ws used held →
      ArgsOk S (.memAt .shr p a :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws (.plain (rp, .shr) :: used)
        ((rp, .shr) :: held)
  | memAtMut {S S2 p a rp x T P U V c d L v as ps σ σ2 ws used held} :
      PlaceAt K D S p rp T c → AddressOk K D S rp a → D.copy T → T.unsized = false →
      D.register T = none →
      S.canWrite K rp → D.memory (K.substTy σ P) = some (U, V) → MemType K S T U →
      MemBefore K S (K.substTy σ P) V c d L → (S.addLogic L).fresh v →
      ArgsOk ((S.addLogic L).addLogic [(v, K.snap T)]) as ps
        ((σ.bind x d).bind (finalName x) (K.variant (K.substTy σ P) V [K.var v])) S2 σ2 ws used held →
      ArgsOk S (.memAt .mut p a :: as) ((x, .mut, P) :: ps) σ S2 σ2 ((rp, K.var v) :: ws)
        (.plain (rp, .mut) :: used) ((rp, .mut) :: held)
  /-- `core.asm.part`. The register is read before anything is written, so it
  is not among the places used. -/
  | part {S S2 U b size p h t A v x P as ps σ σ2 ws used held} :
      U = .int b false size → b ∈ [8, 16, 32, 64] →
      OperandOk K D S (.copy p) (.int 64 false false) t S →
      (b = 64 → h = none) →
      (∀ e, h = some e → K.fitsPart b t = some A ∧ K.hasType S.logic e A) →
      K.partOf b t h = some v → K.convTy S.logic [] U (K.substTy σ P) →
      ArgsOk S as ps (σ.bind x v) S2 σ2 ws used held →
      ArgsOk S (.part U p h :: as) ((x, .val, P) :: ps) σ S2 σ2 ws used held
  /-- `core.asm.addr`. -/
  | addr {S S2 a b i f t x P as ps σ σ2 ws used held} :
      SumOk K D S a b i → D.address (K.substTy σ P) = some f → K.addressSum b i a.disp = some t →
      ArgsOk S as ps (σ.bind x (K.struct (K.substTy σ P) [(f, t)])) S2 σ2 ws used held →
      ArgsOk S (.addr a :: as) ((x, .val, P) :: ps) σ S2 σ2 ws used held

/-- Only an actual borrowed source supplies a bound on the number of
bytes. The bound belongs to its incoming snapshot. It does not apply to
a different snapshot in a contract or under a binder. -/
def partsLoan (fs : FnSig Tm LT) : Option (String × String × String) :=
  match fs.params, fs.ret with
  | [(x,.shr,.param a)], .places [(false,.param b)]
  | [(x,.mut,.param a)], .places [(true,.param b)] => some (x,a,b)
  | _, _ => none

/-- The logical arguments of a call against its `needs` block
(`core.check.call`): each a term checked by the kernel against the declared
type with earlier parameters replaced. -/
inductive LArgsOk (loan : Option (String × String × String)) : State Tm LT → Inst Tm LT → List (LArg Tm LT) →
    List (NeedsParam LT) → Inst Tm LT → Prop
  | nil {S σ} : LArgsOk loan S σ [] [] σ
  | term {S σ σ2 t q as qs} :
      (let goal := K.subst σ q.ty
       let bound := loan.any fun (x,a,b) => K.takesLoan x a b σ goal
       let condition := K.partsEntry bound S.module S.logic σ goal
       let (A, intro) := K.partsNeed σ goal condition
       K.hasType (S.imageScope K σ A intro).logic t A ∨ K.hasType S.logic t goal) →
      LArgsOk loan S (σ.bind q.name t) as qs σ2 →
      LArgsOk loan S σ (.term t :: as) (q :: qs) σ2

/-- The place that the arguments of a call lend for the parameter `x`. -/
def lentFor (x : String) : List (Arg Tm LT) → List (String × Mode × CTy Tm LT) → Option (Place Tm LT)
  | a :: as, (y, _) :: ps =>
    if x = y then match a with
      | .shr p | .mut p => some p
      | _ => none
    else lentFor x as ps
  | _, _ => none

/-- `core.place.ptr.param`: an entry `ptr x.w` gets a pointer that is named for
the field `w` of the place lent for `x`. -/
def PointersOk (S : State Tm LT) (args : List (Arg Tm LT)) (params : List (String × Mode × CTy Tm LT))
    (largs : List (LArg Tm LT)) (needs : List (NeedsParam LT)) : Prop :=
  ∀ e ∈ needs.zip largs, ∀ x w, e.1.place = some (x, w) →
    ∃ p rp T c t r, lentFor x args params = some p ∧ PlaceAt K D S (w.foldl .field p) rp T c ∧
      e.2 = .term t ∧ NamedAround K S r (S.home rp) [] ∧ K.same S.logic t (K.var r.2)

/-- The argument for the parameter `x`. -/
def argFor (x : String) : List (Arg Tm LT) → List (String × Mode × CTy Tm LT) → Option (Arg Tm LT)
  | a :: as, (y, _) :: ps => if x = y then some a else argFor x as ps
  | _, _ => none

/-- The number of the register that the local `x` is. -/
def RegisterIs (S : State Tm LT) (x : String) (n : Nat) : Prop :=
  ∃ l r, S.lookup x = some l ∧ D.register l.ty = some r ∧ r.number = some n

/-- The form of an instruction's argument (`core.asm.form`). -/
inductive FormOf (S : State Tm LT) : Arg Tm LT → OperandForm Tm → Prop
  | changed {x n} : RegisterIs D S x n → FormOf S (.mut (.loc x)) (.register n)
  | held {p x n} : p.registerRoot = some x → RegisterIs D S x n → FormOf S (.val (.copy p)) (.register n)
  | part {U p h x n} : p.registerRoot = some x → RegisterIs D S x n → FormOf S (.part U p h) (.register n)
  | memory {m p rp T c e a} :
      PlaceAt K D S p rp T c → NamedAround K S e (S.home rp) [] → K.virtual (K.var e.2) = some a →
      FormOf S (.mem m p) (.memory (K.indexModel 64 a))
  | memoryAt {m p a b i t} :
      SumOk K D S a.toAddrSum b i → K.addressSum b i a.disp = some t →
      FormOf S (.memAt m p a) (.memory (K.indexModel 64 t))
  | constant {c n} : c.bits = some n → FormOf S (.val (.const c)) (.constant n)

/-- `core.asm.form`: an entry `form x` gets the form of what is passed for `x`.
Only an instruction has such entries. -/
def FormsOk (S : State Tm LT) (fs : FnSig Tm LT) (args : List (Arg Tm LT)) (largs : List (LArg Tm LT)) : Prop :=
  ∀ e ∈ fs.needs.zip largs, ∀ x, e.1.form = some x →
    fs.instruction.isSome ∧
    ∃ a t f u, argFor x args fs.params = some a ∧ e.2 = .term t ∧ FormOf K D S a f ∧
      K.form e.1.ty f = some u ∧ K.same S.logic t u

/-- The names `xs` are bound to the entries of a `gives` block, each fresh,
with parameters replaced (`core.check.call`). A
permission enters `L` as a permission whose snapshot is a fresh variable of
its own name; a logical value enters as a variable. A later entry may
mention an earlier one. -/
inductive GivesOk : State Tm LT → Inst Tm LT → List String → List (String × LT) →
    State Tm LT → Inst Tm LT → Prop
  | nil {S σ} : GivesOk S σ [] [] S σ
  | cons {S S' σ σ' x xs w A gs} :
      S.fresh x →
      GivesOk (S.givesScope K σ x (K.subst σ A)) (σ.bind w (K.var x)) xs gs S' σ' →
      GivesOk S σ (x :: xs) ((w, A) :: gs) S' σ'

/-- The arguments of a call of `f` against its signature
(`core.check.call`, `core.check.trait`, `core.check.apart`): the generic
arguments, the runtime arguments, the `needs` arguments, and the proofs that
the places used are apart. It gives the signature, the substitution, the
writes to do when the call returns, and the places and permissions it
borrows, which an accessor call keeps held. An instruction reads its inputs
before it writes, so what it copies may overlap what it changes
(`asm.operand.order`). -/
inductive Passes : State Tm LT → Target Tm LT → List (Arg Tm LT) → List (LArg Tm LT) →
    List Tm → FnSig Tm LT → Inst Tm LT → State Tm LT → List (RPlace Tm × Tm) →
    List (RPlace Tm × Mode) → Prop
  | intro {S S1 f args largs us fs σ0 σ1 σ2 ws used held} :
      D.sig f.callee f.evidence = some fs →
      Instantiates K D S.logic fs.typeParams fs.generic f σ0 →
      ClosedArgs K D S fs f →
      (∀ e ∈ fs.needs.zip largs, e.1.name ∈ fs.closed → ∀ t, e.2 = .term t → TmClosed K S t) →
      (fs.intrinsic = some .drop → ∀ T ∈ f.types, D.droppable T) →
      (fs.instruction = none → ∀ a ∈ args, a.instructionOnly = false) →
      ArgsOk K D S args fs.params σ0 S1 σ1 ws used held →
      LArgsOk K (partsLoan fs) S1 σ1 largs fs.needs σ2 →
      PointersOk K D S args fs.params largs fs.needs →
      FormsOk K D S fs args largs →
      ApartAll K S.logic (if fs.instruction.isSome then held.map .plain else used) us →
      Passes S f args largs us fs σ2 S1 ws held

/-- The arguments of a `jump`, `continue`, `break` or `return` against
logical parameters: terms checked by the kernel (`core.check.join`,
`core.check.return`). -/
inductive JumpArgsOk : State Tm LT → Inst Tm LT → List (LArg Tm LT) → List (String × LT) → Prop
  | nil {S σ} : JumpArgsOk S σ [] []
  | term {S σ t y A as ps} :
      K.hasType S.logic t (K.subst σ A) →
      JumpArgsOk S (σ.bind y t) as ps →
      JumpArgsOk S σ (.term t :: as) ((y, A) :: ps)

/-- A listed place's content `t` agrees with what its variable is
defined as, if it is defined: the kernel converts one to the other
(`core.check.join`). -/
def Defines (L : List (String × LT)) : Option Tm → Tm → Prop
  | none, _ => True
  | some u, t => K.same L t u

/-- Each listed place is whole, with the content its variable is defined
as, if any; its content variable is bound to its content. -/
inductive ListedWhole : State Tm LT → List (Listed Tm) → Inst Tm LT → Inst Tm LT → Prop
  | nil {S σ} : ListedWhole S [] σ σ
  | cons {S xv rp T t rest σ σ'} :
      PlaceOk K D S xv.at rp T (.whole t) → Defines K S.logic xv.value t →
      ListedWhole S rest (σ.bind xv.var t) σ' →
      ListedWhole S (xv :: rest) σ σ'

/-- What listed fields, each a path from a local, leave below its field
`f`. -/
def below (f : String) (listed : List (List String)) : List (List String) :=
  listed.filterMap fun
    | g :: rest => if g == f then some rest else none
    | [] => none

/-- `AgreeBut listed T c d`: a place of type `T` holds in `d` what it holds
in `c`, but for its `listed` fields. -/
inductive AgreeBut (L : List (String × LT)) :
    List (List String) → CTy Tm LT → Content Tm LT → Content Tm LT → Prop
  | listed {ps T c d} : [] ∈ ps → AgreeBut L ps T c d
  | eq {ps T c} : AgreeBut L ps T c c
  | same {ps T t u} : K.same L t u → AgreeBut L ps T (.whole t) (.whole u)
  | fields {ps T t u fs} : D.fieldsOf T = some fs →
      (∀ e ∈ fs, AgreeBut L (below e.1 ps) e.2
        (.whole (K.part t (.field e.1))) (.whole (K.part u (.field e.1)))) →
      AgreeBut L ps T (.whole t) (.whole u)

  | opened {ps T} {fs gs : List (String × CTy Tm LT × Content Tm LT)} {ob} : fs.length = gs.length →
      (∀ e ∈ fs.zip gs, e.1.1 = e.2.1 ∧ e.1.2.1 = e.2.2.1 ∧
        ([] ∈ below e.1.1 ps → Content.wholePair e.1.2.2 e.2.2.2 = true)) →
      (∀ e ∈ fs.zip gs, AgreeBut L (below e.1.1 ps) e.1.2.1 e.1.2.2 e.2.2.2) →
      AgreeBut L ps T (.opened fs ob) (.opened gs ob)

/-- Each listed local has the type and access it has in `base`, and every
part of it that is not listed holds what it holds there. -/
def ListedAgree (S : State Tm LT) (listed : List (Listed Tm)) (base : State Tm LT) : Prop :=
  ∀ xv ∈ listed, ∃ l b, S.lookup xv.place = some l ∧ base.lookup xv.place = some b ∧
    l.ty = b.ty ∧ l.access = b.access ∧
    AgreeBut K D S.logic (Listed.fieldsOf xv.place listed) l.ty b.content l.content

/-- The locals a join point does not list, with each one that merges as
unavailable taken as moved-out. -/
def unlisted (listed : List (Listed Tm)) (unavailable : List String) (S : State Tm LT) :
    List (String × Local Tm LT) :=
  (S.locals.filter fun e => e.1 ∉ listed.map (·.place)).map fun e =>
    if e.1 ∈ unavailable then (e.1, { e.2 with content := .moved }) else e

/-- The declared field type at the values currently in the open record.
An absent sibling must never resolve to an unrelated ambient variable. -/
def initFieldType (fs : List (String × CTy Tm LT × Content Tm LT)) (U : CTy Tm LT) :
    Option (CTy Tm LT) := do
  let mut terms := []
  for (x, _, c) in fs do
    match c with
    | .whole t => terms := (x, t) :: terms
    | _ =>
      let x := fieldName x
      if U.mentions x (K.occursTm x) (K.occurs x) then return ← none
  return K.substTy (.fields terms.reverse) U

/-- A type kept literally may not name a variable introduced on the way
to the jump, even if it was marked Closed. -/
def jumpNames (S : State Tm LT) : List String :=
  S.openParams ++ S.opened.map Prod.fst ++ S.logic.map Prod.fst

/-- No type of a logical parameter mentions a name of `out`, other than as
an earlier parameter. -/
def paramsAvoid : List String → List (String × LT) → Bool
  | _, [] => true
  | out, (y, A) :: ps =>
    out.all (fun x => !K.occurs x A) && paramsAvoid (out.filter (· != y)) ps

/-- A name bound on the way to the jump means nothing at the join point,
where the same name may be bound to something else: a fresh variable of
a partly moved local, or a binding of the body. So no type that the jump is
compared with may mention one, be it a parameter's (a listed variable and
an earlier parameter are the join point's own) or a local's. -/
def jumpScoped (S : State Tm LT) (sig : JoinSig Tm LT) : Bool :=
  let out := (jumpNames S).filter fun x => !(jumpNames sig.base).contains x
  paramsAvoid K (out.filter fun x => !(sig.listed.map (·.var)).contains x) sig.params &&
    sig.base.locals.all fun e => out.all fun x => !e.2.ty.mentions x (K.occursTm x) (K.occurs x)

mutual
/-- Each jump justifies the types used by the continuation. Only a
logical value may be forgotten when the shapes differ. -/
inductive JoinContent (S base : State Tm LT) :
    CTy Tm LT → Content Tm LT → Content Tm LT → Prop
  | retained {T t} : JoinContent S base T (.whole t) (.whole t)
  | fresh {T t x} : base.fresh x → JoinContent S base T (.whole t) (.whole (K.var x))
  | opened {T fs gs ob ds} :
      D.fieldsOf T = some ds → JoinFields S base fs gs ds fs gs →
      JoinContent S base T (.opened fs ob) (.opened gs ob)

/-- Walk the declaration and both records in lockstep. A declared
type is instantiated once at the incoming siblings and once at the
fresh leaves bound by Enters. A common stale type must be in scope. -/
inductive JoinFields (S base : State Tm LT) :
    List (String × CTy Tm LT × Content Tm LT) → List (String × CTy Tm LT × Content Tm LT) →
    List (String × CTy Tm LT) → List (String × CTy Tm LT × Content Tm LT) →
    List (String × CTy Tm LT × Content Tm LT) → Prop
  | nil {fs gs} : JoinFields S base fs gs [] [] []
  | moved {fs gs f U A B ds xs ys} :
      (initFieldType K gs U = some B ∨ (initFieldType K gs U = none ∧
        (B = U ∨ (A = B ∧ ∀ x ∈ jumpNames S, x ∉ jumpNames base → ¬ tyMentions K A x)))) →
      JoinFields S base fs gs ds xs ys →
      JoinFields S base fs gs ((f,U)::ds) ((f,A,.moved)::xs) ((f,B,.moved)::ys)
  | forget {fs gs f U P F t ds xs ys} :
      JoinFields S base fs gs ds xs ys →
      JoinFields S base fs gs ((f,U)::ds) ((f,.logical P F,.whole t)::xs) ((f,U,.moved)::ys)
  | keep {fs gs f U A B c d ds xs ys} :
      ((initFieldType K fs U = some A ∧ initFieldType K gs U = some B) ∨
        (A = B ∧ ∀ x ∈ jumpNames S, x ∉ jumpNames base → ¬ tyMentions K A x)) →
      JoinContent S base B c d → JoinFields S base fs gs ds xs ys →
      JoinFields S base fs gs ((f,U)::ds) ((f,A,c)::xs) ((f,B,d)::ys)
end

/-- Leaving to a join point: the listed places are whole, each shaped
local has its shape, the arguments check, and every other place and every
hold are as at the join statement (`core.check.join`,
`core.check.hold.exit`). The types they are compared with name nothing that
only this way to the join point binds. -/
def Arrives (S : State Tm LT) (sig : JoinSig Tm LT) (args : List (LArg Tm LT)) : Prop :=
  ∃ σ, ListedWhole K D S sig.listed {} σ ∧ JumpArgsOk K S σ args sig.params ∧
    ListedAgree K D S sig.listed sig.base ∧
    unlisted sig.listed (sig.unavailable ++ sig.shaped.map Prod.fst) S =
      unlisted sig.listed (sig.unavailable ++ sig.shaped.map Prod.fst) sig.base ∧
    (∀ x ∈ sig.moved, ∃ l, S.lookup x = some l ∧ l.content = .moved) ∧
    (∀ e ∈ sig.shaped, ∃ l, S.lookup e.1 = some l ∧ JoinContent K D S sig.base l.ty l.content e.2) ∧
    S.holds = sig.base.holds ∧ jumpScoped K S sig = true ∧
    -- a pointer named at the join point is still named, so its variable did not end on the way
    ∀ e ∈ sig.base.ptrs, e ∈ S.ptrs

/-- A local that may merge as unavailable: owned, plain and unborrowed
(`core.check.join`, `values.open.join`). -/
def Mergeable (S : State Tm LT) (x : String) : Prop :=
  ∃ l, S.lookup x = some l ∧ l.access = .owned ∧ D.plain l.ty ∧ ∀ e ∈ S.held, e.1.root ≠ .loc x

/-- RFC 0240. Follow a field in the original state. An unopened
record supplies projections, an opened one its stored types and terms. -/
def originalField (T : CTy Tm LT) (c : Content Tm LT) (f : String) :
    Option (CTy Tm LT × Content Tm LT) := do
  match c with
  | .opened fs _ => fs.lookup f
  | .whole t =>
    let fs ← D.fieldsOf T
    let U ← fs.lookup f
    return (K.substTy (K.siblings t fs) U, .whole (K.part t (.field f)))
  | _ => none

def fieldAt (s : State Tm LT) (x : String) (path : List String) := do
  let l ← s.lookup x
  path.foldlM (fun (T,d) f => originalField K D T d f) (l.ty,l.content)

def shapeLeaves (base : State Tm LT) (shaped : List (String × Content Tm LT)) :=
  shaped.flatMap fun (x,c) =>
    ((c.wholePaths .bool []).zip (c.wholeLeaves .bool)).map fun ((path,_),leaf) =>
      (fieldAt K D base x path,leaf)

/-- A retained term needs no new binder. Its original type must be
identical to the chosen type. Arrives checks it at each incoming edge. -/
inductive ShapeBindings :
    List (Option (CTy Tm LT × Content Tm LT) × Tm × CTy Tm LT) → List (String × LT) → Prop
  | nil : ShapeBindings [] []
  | keep {T t rest vars} : ShapeBindings rest vars →
      ShapeBindings ((some (T,.whole t),t,T)::rest) vars
  | fresh {orig T x rest vars} : ShapeBindings rest vars →
      ShapeBindings ((orig,K.var x,T)::rest) ((x,K.snap T)::vars)

/-- `entered` is the state at the start of a join point's body or after a
loop: each listed place written with a fresh variable, the unavailable locals
moved-out, each shaped local with the types justified by Arrives and its whole components at
their original terms or variables fresh even for earlier shapes in scope, and `L` what was known at the statement with the
variables and the parameters. -/
def Enters (base : State Tm LT) (listed : List (Listed Tm)) (params : List (String × LT))
    (unavailable moved : List String) (shaped : List (String × Content Tm LT))
    (entered : State Tm LT) : Prop :=
  ∃ (typed shapeVars : List (String × LT)) (at_ : State Tm LT),
    (listed.map (·.var) ++ shapeVars.map Prod.fst ++ params.map Prod.fst).Nodup ∧
    (∀ v ∈ listed.map (·.var) ++ shapeVars.map Prod.fst ++ params.map Prod.fst, base.fresh v) ∧
    Forall₂ (fun (xv : Listed Tm) (vA : String × LT) =>
      vA.1 = xv.var ∧ ∃ rp T c, PlaceOk K D base xv.at rp T c ∧
        match xv.value with
        | none => vA.2 = K.snap T
        | some t => K.hasType base.logic t (K.snap T) ∧ vA.2 = K.defined (K.snap T) t)
      listed typed ∧
    WritesAll K D base (listed.map fun xv => (xv.resolved, K.var xv.var)) at_ ∧
    -- no side of a `Merged` is listed apart from the other (`core.check.merged`)
    at_.logic = base.logic ∧
    (∀ x ∈ unavailable, (Mergeable D base x ∨ x ∈ moved) ∧ x ∉ listed.map (·.place)) ∧
    (∀ e ∈ shaped, e.2.partlyMoved = true ∧ e.1 ∉ listed.map (·.place) ∧ e.1 ∉ unavailable ∧
      (base.lookup e.1).isSome) ∧
    ShapeBindings K (shapeLeaves K D base shaped) shapeVars ∧
    entered =
      { locals := at_.locals.map (fun e =>
          match shaped.lookup e.1 with
          | some c => (e.1, { e.2 with content := c })
          | none => if e.1 ∈ unavailable then (e.1, { e.2 with content := .moved }) else e)
        holds := base.holds
        logic := base.logic ++ typed ++ shapeVars ++ params
        ptrs := base.ptrs
        located := base.located
        known := at_.known.filter fun e =>
          match e.1.root with
          | .loc x => x ∉ shaped.map Prod.fst
          | .stat _ => true
        payloads := at_.payloads.filter fun e =>
          match e.1.root with
          | .loc x => x ∉ shaped.map Prod.fst
          | .stat _ => true
        opened := base.opened
        openParams := base.openParams
        closedVars := base.closedVars
        module := base.module }

/-! ## Trait values (chapter 25) -/

/-- A trait value type's body at the witnesses given
(`core.any.construct`): type binder `i` replaced by `Cs[i]`, logical binder
`j` by `ts[j]`, at every level of nesting. -/
def anyAt (Cs : List (CTy Tm LT)) (ts : List Tm) (body : CTy Tm LT) : CTy Tm LT :=
  let σ : Nat → Inst Tm LT := fun d => { terms := ts.mapIdx fun j t => (anyLogical d j, t) }
  body.instAny 0 Cs (fun d => K.substTm (σ d)) (fun d => K.subst (σ d))

/-- The bounds of a binder at the witnesses given. -/
def boundsAt (Cs : List (CTy Tm LT)) (ts : List Tm) (bs : List (String × List (CTy Tm LT) × List (String × CTy Tm LT))) :
    List (Bound Tm LT) :=
  bs.map fun b => { trait := b.1, args := b.2.1.map (anyAt K Cs ts), bindings := b.2.2.map fun (n,t) => (n, anyAt K Cs ts t) }

/-- `core.any.witness` for a type witness `C` of a construction of type
`T`: exactly a name bound by an enclosing `open`, whose open names (those
of the type it was opened from) `T` mentions; or a type mentioning no open
type or const parameter and no opened name, every open logical name of
which `T` mentions. -/
def TypeWitnessOk (S : State Tm LT) (T C : CTy Tm LT) : Prop :=
  (∃ a U, C = .param a ∧ S.opened.lookup a = some U ∧
    ∀ x, S.openName x → x ∉ S.opened.map Prod.fst → tyMentions K U x → tyMentions K T x) ∨
  ((∀ a, (a ∈ S.openParams ∨ a ∈ S.opened.map Prod.fst) → ¬ tyMentions K C a) ∧
    ∀ x, S.openName x → tyMentions K C x → tyMentions K T x)

/-- `core.any.witness` for a logical witness: exactly a logical name bound
by an enclosing `open`, or a closed term. -/
def LogicWitnessOk (S : State Tm LT) (t : Tm) : Prop :=
  (∃ a, t = K.var a ∧ a ∈ S.opened.map Prod.fst) ∨ ∀ x, S.openName x → K.occursTm x t = false

/-- The state in the body of `open p as <names.., lnames..>`
(`core.any.open`): the payload `p@any` at a fresh content `e`, of the body
type with the binders named; each opened type in `L` as a type parameter
with its binder's bounds; each opened logical name in `L` at its binder's
type; every opened name recorded with the place's type. -/
def openedState (S1 : State Tm LT) (T : CTy Tm LT)
    (binders : List (List (String × List (CTy Tm LT) × List (String × (CTy Tm LT))) × BinderMarks)) (ls : List LT)
    (names lnames : List String) : State Tm LT :=
  let Cs := names.map CTy.param
  let ts := lnames.map K.var
  { S1 with
    logic := S1.logic ++
      ((names.zip binders).flatMap fun e => K.typeVarContext e.1 (boundsAt K Cs ts e.2.1)) ++
      (lnames.zip ls).map (fun e => (e.1, K.subst { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) } e.2))
    opened := S1.opened ++ (names ++ lnames).map (·, T) }

/-! ## Right-hand sides -/

/-- The parameters of a function pointer type, named by position. -/
def pointerParams (modes : List Mode) (types : List (CTy Tm LT)) :
    List (String × Mode × CTy Tm LT) :=
  (modes.zip types).mapIdx fun i e => (toString i, e.1, e.2)

/-- The steps of a transport (`logic.transport`): each index that changes,
in order, with its proof of `@(a === b)`. With `cast`, the snapshot's type
moves with the indices, so the value is cast along each proof and kept as
a defined variable; otherwise it is unchanged. -/
inductive TransportSteps (from_ : CTy Tm LT) (dst : List Tm) (cast : Bool) :
    List (Nat × Tm) → List Tm → Tm → State Tm LT → Tm → State Tm LT → Prop
  | nil {now w S} : TransportSteps from_ dst cast [] now w S w S
  | keep {i p rest now a b want w S w' S'} :
      now[i]? = some a → dst[i]? = some b → K.eqAt S.logic a b = some want →
      K.hasType S.logic p want → cast = false →
      TransportSteps from_ dst cast rest (now.set i b) w S w' S' →
      TransportSteps from_ dst cast ((i, p) :: rest) now w S w' S'
  | cast {i p rest now a b want w v x S w' S'} :
      now[i]? = some a → dst[i]? = some b → K.eqAt S.logic a b = some want →
      K.hasType S.logic p want → cast = true →
      K.cast S.logic a b p (fun z => K.snap (from_.withIndices (now.set i z))) w = some v →
      K.hasType S.logic v (K.snap (from_.withIndices (now.set i b))) → S.fresh x →
      TransportSteps from_ dst cast rest (now.set i b) (K.var x)
        (S.addLogic [(x, K.defined (K.snap (from_.withIndices (now.set i b))) v)]) w' S' →
      TransportSteps from_ dst cast ((i, p) :: rest) now w S w' S'

/-- `types.tuple.dependent`: the components `fs` of a dependent tuple, in
order, each at its type with the values before it in place of their
names, as a struct's fields: a logical component's term has its type
where the operands have been read (`S1`), a runtime component's operand
(its type and value in `rt`) converts to it. `vs` are the values in order. -/
inductive TupleComps (S S1 : State Tm LT) : Inst Tm LT → List (String × CTy Tm LT) →
    List (CTy Tm LT × Tm) → List Tm → List Tm → Prop
  | nil {σ} : TupleComps S S1 σ [] [] [] []
  | logical {σ f U fs rt e ls vs A F} :
      K.substTy σ U = .logical A F → K.hasType S1.logic e A →
      TupleComps S S1 (σ.bind (fieldName f) e) fs rt ls vs →
      TupleComps S S1 σ ((f, U) :: fs) rt (e :: ls) (e :: vs)
  | runtime {σ f U fs V e rt ls vs} :
      (K.substTy σ U).isLogical = false → K.convTy S.logic [] V (K.substTy σ U) →
      TupleComps S S1 (σ.bind (fieldName f) e) fs rt ls vs →
      TupleComps S S1 σ ((f, U) :: fs) ((V, e) :: rt) ls (e :: vs)

/-- The right-hand side of `p := r`: its type, its value, and the state it
leaves (`core.check.assign`). -/
inductive RValOk : State Tm LT → RVal Tm LT → CTy Tm LT → Tm → State Tm LT → Prop
  | use {S S1 o T t} : OperandOk K D S o T t S1 → RValOk S (.use o) T t S1
  /-- `logic.transport`: `o`'s type and `ty` are one type but for their
  logical indices, and each index that differs takes the next proof. -/
  | transport {S S1 S2 o T ty ps w v} {cast : Bool} :
      OperandOk K D S o T w S1 →
      (D.norm T).indicesOf.length = (D.norm ty).indicesOf.length →
      (D.norm T).withIndices (D.norm ty).indicesOf = D.norm ty →
      (changedIndices (D.norm T).indicesOf (D.norm ty).indicesOf).length = ps.length →
      (cast = false ↔ K.conv S1.logic [] (K.snap (D.norm T)) (K.snap (D.norm ty))) →
      TransportSteps K (D.norm T) (D.norm ty).indicesOf cast
        ((changedIndices (D.norm T).indicesOf (D.norm ty).indicesOf).zip ps) (D.norm T).indicesOf w S1 v S2 →
      RValOk S (.transport o ty ps) ty v S2
  /-- `core.check.call`, and `core.check.prim` for a primitive operation. A
  function implementing `Scope::enter` is called only by `enter`, and one
  implementing `Scope::exit` only by `exitCall`. Each place passed by
  `&mut` is a fresh variable, and so is the result's content, which for a
  primitive operation is defined as the value the logic states for it
  (`Logic.resultTy`). The function's logical results are bound first, and
  the result's type may name them (`core.check.call`). -/
  | call {S S2 S3 S3' S4 f args largs binds us fs σ σ1 σ' ws used R r} :
      Passes K D S f args largs us fs σ S2 ws used →
      D.scopeEnter f.callee = false → D.scopeExit f.callee = false → fs.ret = .owned R →
      WritesAll K D S2 ws S3 →
      GivesOk K S3 σ (binds.take fs.results) (fs.gives.take fs.results) S3' σ1 →
      S3'.fresh r →
      GivesOk K (S3'.addLogic [(r, K.resultTy fs σ1 R)]) (σ1.bind fs.result (K.var r))
        (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ' →
      RValOk S (.call f args largs binds us) (K.substTy σ1 R) (K.var r)
        (S4.close (closedBinds fs.closed binds fs.gives))
  /-- `core.check.enter.pinned`: `exit` is passed `&x` for a hold a scope
  was entered through, or `&mut x` for an exclusive one, and is the function
  the same implementation names, at the key of the entry. Its other
  arguments, such as a permission by value or a proof, are those of any
  call. An exclusive exit
  is passed a new value, since the scope may have written the place, and
  writes back another. -/
  | exitCall {exclusive : Bool} {arg : Arg Tm LT} {S Sx S2 S3 S3' S4 f args largs fs x h l R r w binds us σ σ1 σ' ws used} :
      D.sig f.callee f.evidence = some fs → D.scopeExit f.callee = true →
      h ∈ S.holds → h.name = x → h.entered = true → h.exited = false →
      h.exitFn = some f →
      h.own.isSome = exclusive → S.lookup x = some l → S.fresh w →
      Sx = (if exclusive then S.rewritten K.snap K.var x l.ty w else S) →
      arg = (if exclusive then .mut (.loc x) else .shr (.loc x)) →
      Passes K D
        { Sx with holds := Sx.holds.map fun h' =>
            if h'.name = x then { h' with own := none, exited := true } else h' }
        f (arg :: args) largs us fs σ S2 ws used →
      D.scopeEnter f.callee = false → fs.ret = .owned R →
      WritesAll K D S2 ws S3 →
      GivesOk K S3 σ (binds.take fs.results) (fs.gives.take fs.results) S3' σ1 →
      S3'.fresh r →
      GivesOk K (S3'.addLogic [(r, K.resultTy fs σ1 R)]) (σ1.bind fs.result (K.var r))
        (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ' →
      RValOk S (.call f (arg :: args) largs binds us) (K.substTy σ1 R) (K.var r)
        (S4.close (closedBinds fs.closed binds fs.gives))
  /-- `core.check.call-pointer`: nothing is passed in a `needs` block and
  nothing is given; no two arguments overlap unless both are `&`. A pointer to
  a function of the C ABI is called as any other. -/
  | callPtr {S S1 S2 S3 o args T ms Ts R c σ ws used held r} :
      (T = .fnPtr ms Ts R ∨ T = .externFn ms Ts R) →
      OperandOk K D S o T c S1 → ms.length = Ts.length →
      (∀ a ∈ args, a.instructionOnly = false) →
      ArgsOk K D S1 args (pointerParams ms Ts) {} S2 σ ws used held →
      ApartAll K S1.logic used [] → WritesAll K D S2 ws S3 → S3.fresh r →
      RValOk S (.callPtr o args) R (K.var r) (S3.addLogic [(r, K.snap R)])
  /-- A struct value; its logical fields are terms of their declared types
  (`core.check.construct`). -/
  | struct {S S1 ty fs rf lf Ts ts σ} :
      D.fieldsOf ty = some fs → ¬ D.sealedFrom ty S.module → ¬ D.lentOnly ty →
      MarkedClosed K S (D.markedArgs ty) →
      (fs.filter fun e => !e.2.isLogical).map Prod.fst = rf.map Prod.fst →
      (fs.filter fun e => e.2.isLogical).map Prod.fst = lf.map Prod.fst →
      OperandsOk K D S (rf.map Prod.snd) Ts ts S1 →
      σ = (Inst.fields ((rf.map Prod.fst).zip ts ++ lf) : Inst Tm LT) →
      (∀ e ∈ (rf.map Prod.fst).zip Ts, ∀ U, fs.lookup e.1 = some U →
        K.convTy S.logic [] e.2 (K.substTy σ U)) →
      (∀ e ∈ lf, ∀ A F, fs.lookup e.1 = some (.logical A F) →
        K.hasType S.logic e.2 (K.subst σ A)) →
      RValOk S (.struct ty rf lf) ty (K.struct ty ((rf.map Prod.fst).zip ts ++ lf)) S1
  | variant {S S1 ty vs v Us os lts Ts ts} :
      (D.variants ty = some vs ∨ D.union ty = some vs) → ty ≠ .bool → vs.lookup v = some Us →
      MarkedClosed K S (D.markedArgs ty) →
      OperandsOk K D S os Ts ts S1 →
      Forall₂ (fun T U => K.convTy S.logic [] T U) Ts (Us.filter fun U => !U.isLogical) →
      Forall₂ (fun t U => ∃ A F, U = .logical A F ∧ K.hasType S.logic t A)
        lts (Us.filter fun U => U.isLogical) →
      RValOk S (.variant ty v os lts) ty (K.variant ty v (mergePayload Us ts lts)) S1
  | tuple {S S1 os Ts ts} :
      OperandsOk K D S os Ts ts S1 → RValOk S (.tuple os none []) (.tuple Ts) (K.tuple (.tuple Ts) ts) S1
  /-- `types.tuple.dependent`: a tuple literal that gives its type, each
  component checked at its type with the values before it substituted. -/
  | tupleDep {S S1 os Ts ts Us ps ls fs vs} :
      OperandsOk K D S os Ts ts S1 →
      Ts.length = (Us.filter fun U => !U.isLogical).length → ls.length + Ts.length = Us.length →
      D.fieldsOf (.tuple Us ps) = some fs →
      TupleComps K S S1 {} fs (Ts.zip ts) ls vs →
      RValOk S (.tuple os (some (.tuple Us ps)) ls) (.tuple Us ps) (K.tuple (.tuple Us ps) vs) S1
  | array {S S1 U os Ts ts} :
      OperandsOk K D S os Ts ts S1 → (∀ T ∈ Ts, K.convTy S.logic [] T U) →
      RValOk S (.array U os) (.array U (.lit os.length)) (K.array U ts) S1
  /-- `[o; n]`: more than one copy needs a `Copy` operand, and no copy at
  all would lose a value that is not. -/
  | repeated {S S1 o T t n} :
      OperandOk K D S o T t S1 → (D.copy T ∨ n = .lit 1) →
      RValOk S (.repeated o n) (.array T n) (K.repeated T t n) S1
  /-- `core.check.len`. -/
  | len {S p rp T t} :
      PlaceOk K D S p rp T (.whole t) → T.unsized = true → S.canRead K rp →
      RValOk S (.len p) (.int D.usize false true) (K.len T t) S
  /-- `core.rval.addr`: no use of the place. -/
  | addr {S q rp t} :
      (rp, q) ∈ S.ptrs → q ∈ S.located → K.virtual (K.var q) = some t →
      RValOk S (.addr q) (.int 64 false false) t S
  /-- `core.rval.addr`, of a pointer that is a value. -/
  | addrOf {S p T t a} :
      OperandOk K D S (.copy p) T t S → K.pointerAddress T t = some a →
      RValOk S (.addrOf p) (.int 64 false false) a S
  /-- `core.rval.ptr`: the pointer is the one named, and `h` shows that the
  register holds its address. -/
  | ptr {S T p q h t a A} :
      OperandOk K D S (.copy p) (.int 64 false false) t S →
      K.hasType S.logic q (K.snap T) → K.pointerAddress T q = some a →
      K.sameAddress t a = some A → K.hasType S.logic h A →
      RValOk S (.ptr T p q h) T q S
  /-- `core.check.replace`: `o` first, then the whole place it replaces;
  the old content is the value, and nothing is dropped. -/
  | replace {S S1 S2 p rp o T U t t0} :
      OperandOk K D S o U t S1 → PlaceOk K D S1 p rp T (.whole t0) →
      D.unsized T = false → T.isLogical = false → S1.canWrite K rp →
      K.convTy S1.logic [] U T → Writes K D S1 rp (.whole t) S2 →
      RValOk S (.replace p o) T t0 S2
  /-- `core.any.construct`, `core.any.witness`: the operand has the body's
  type at the witnesses; each type witness meets its binder's bounds (an
  opened name only by the traits of the bound it was opened with and their
  supertraits, which is what `D` answers for it) and is `Discard` unless
  the binder is `?Discard`; each logical witness has its binder's type; the
  witnesses hide no open name the type does not mention. The result has a
  fresh content. -/
  | anyMk {S S1 T binders ls body Cs ts evs o U u x} :
      T = .any binders ls body → D.anyType T → Cs.length = binders.length → ts.length = ls.length →
      D.levelsOk S.logic (Cs.map fun _ => { name := "" }) Cs →
      OperandOk K D S o U u S1 → K.convTy S.logic [] U (anyAt K Cs ts body) →
      -- one piece of evidence for each bound of each binder, proving it
      evs.length = ((binders.zip Cs).flatMap fun e => (boundsAt K Cs ts e.1.1).map (e.2, ·)).length →
      (∀ p ∈ ((binders.zip Cs).flatMap fun e => (boundsAt K Cs ts e.1.1).map (e.2, ·)).zip evs,
        D.proves S.logic p.2 p.1.1 p.1.2 ∧ (p.1.2.bindings = [] ∨ D.implements p.1.1 p.1.2)) →
      (∀ e ∈ evs, MarkedClosed K S (D.markedEvidence e)) →
      (∀ e ∈ binders.zip Cs, D.classes e.1.2.param e.2) →
      (∀ e ∈ ls.zip ts,
        K.hasType S.logic e.2 (K.subst { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) } e.1)) →
      (∀ C ∈ Cs, TypeWitnessOk K S T C) → (∀ t ∈ ts, LogicWitnessOk K S t) →
      S1.fresh x →
      RValOk S (.anyMk T Cs ts evs o) T (K.var x) (S1.addLogic [(x, K.snap T)])

/-! ## Holds -/

/-- The contents of the places a hold's name yields, all whole
(`core.check.release`). -/
inductive YieldedWhole : Content Tm LT → List Tm → Prop
  | one {t} : YieldedWhole (.whole t) [t]
  | many {fs ob ts} : Forall₂ (fun (e : String × CTy Tm LT × Content Tm LT) t =>
      e.2.2 = .whole t) fs ts → YieldedWhole (.opened fs ob) ts

/-- The hold `x` may end: no hold derived from it is in force, and a
scope entered through it has been exited (`core.check.release`). -/
def Free (S : State Tm LT) (x : String) (h : Hold Tm LT) : Prop :=
  (∀ e ∈ S.held, e.1.root ≠ .loc x) ∧ (h.entered = true → h.exited = true)

def State.dropHold (S : State Tm LT) (x : String) : State Tm LT :=
  { S.removeLocal x with holds := S.holds.filter (·.name ≠ x) }

/-- A single place must be reassembled. Only a tuple of places
yielded separately is allowed to close by components. -/
def AccessorValues (l : Local Tm LT) (ts : List Tm) : Prop :=
  match l.access with
  | .yielded _ => YieldedWhole l.content ts
  | _ => ∃ t, l.content = .whole t ∧ ts = [t]

/-- `core.check.release`: `release x -> (zs)` ends the hold `x` and leaves
the state given. A hold of a path by `&mut` gives the held content back to
the path. A hold of an accessor call gives each argument passed by `&mut`
its final-content variable and binds the `gives` entries that mention
`final`. -/
inductive Releases : State Tm LT → String → List String → State Tm LT → Prop
  | shared {S x h rp} :
      h ∈ S.holds → h.name = x → h.kind = .path → h.held = [(rp, .shr)] → Free S x h →
      Releases S x [] (S.dropHold x)
  | exclusive {S S1 x h rp l t} :
      h ∈ S.holds → h.name = x → h.kind = .path → h.held = [(rp, .mut)] → Free S x h →
      S.lookup x = some l → l.content = .whole t →
      Writes K D (S.dropHold x) rp (.whole t) S1 →
      Releases S x [] S1
  | accessor {S S1 S2 x h l σ σ' finals ws res ts zs} :
      h ∈ S.holds → h.name = x → h.kind = .accessor σ finals ws res → Free S x h →
      S.lookup x = some l → AccessorValues l ts →
      WritesAll K D (S.dropHold x) ws S1 →
      GivesOk K S1 (σ.bind (finalName res) (resultTerm K l.ty ts)) zs finals S2 σ' →
      Releases S x zs S2

/-- Every hold in force is released, innermost first. A trait value place
left open under a returned borrow is closed, as `pack` closes it, once its
payload is whole and no hold is on it (`core.any.exit`). Owned access does
not occur there. -/
inductive Unwinds : State Tm LT → State Tm LT → Prop
  | done {S} : S.holds = [] → Unwinds S S
  | step {S S1 S2 x zs} : Releases K D S x zs S1 → Unwinds S1 S2 → Unwinds S S2
  | close {S S1 S2 p rp T m t U u t' x} :
      PlaceOk K D S p rp T (.anyOpen m t U (.whole u)) → m ≠ .val →
      (∀ h ∈ S.held, ¬ (rp.push .any).prefixOf h.1) →
      t' = (if m = .shr then t else K.var x) → S.fresh x →
      Writes K D S rp (.whole t') S1 →
      Unwinds (S1.addLogic [(x, K.snap T)]) S2 → Unwinds S S2

/-- The name a hold of an accessor call binds: the one place it yields, or
a tuple place whose components have the signature's modes, each with a
fresh content (`core.check.accessor`). -/
def yieldedLocal (σ : Inst Tm LT) (components : List (Bool × CTy Tm LT)) (contents : List String) :
    Local Tm LT :=
  match components, contents with
  | [(ex, T)], [e] => { ty := K.substTy σ T, access := .lent ex, content := .whole (K.var e) }
  | cs, es =>
    { ty := .tuple (cs.map fun c => K.substTy σ c.2)
      access := .yielded (cs.map Prod.fst)
      content := .opened
        ((cs.zip es).mapIdx fun i ce => (toString i, K.substTy σ ce.1.2, .whole (K.var ce.2)))
        false }

/-! ## Erased functions (`core.check.erase`, RFC 0023) -/

mutual
/-- The place names no static (`fn.erase.body`). -/
def Place.noStatic : Place Tm LT → Bool
  | .loc _ => true
  | .stat _ => false
  | .field p _ => p.noStatic
  | .elemAt p _ _ => p.noStatic
  | .elem p o _ => p.noStatic && o.noStatic
  | .fixed p _ _ => p.noStatic
  | .range p lo hi _ => p.noStatic && lo.noStatic && hi.noStatic
  | .payload p _ => p.noStatic
  | .anyPayload p => p.noStatic
/-- The operand names no static and takes no function's address. -/
def Operand.noStatic : Operand Tm LT → Bool
  | .copy p | .move p => p.noStatic
  | .const _ | .param _ | .offsetOf .. => true
  | .fnAddr .. | .staticAddr _ => false
end

def Arg.noStatic : Arg Tm LT → Bool
  | .val o => o.noStatic
  | .shr p | .mut p | .mem _ p | .memAt _ p _ | .part _ p _ => p.noStatic
  | .addr a => a.base.noStatic && a.index.all (·.1.noStatic)
  | .group ps .. | .shrs ps | .muts ps _ => ps.all (·.noStatic)

def LArg.noStatic : LArg Tm LT → Bool
  | .term _ => true

/-- A right-hand side an erased body may have: no static, no function
address, no call through a pointer, and a call only of an erased function
(`fn.erase.body`). -/
inductive ErasedRVal : RVal Tm LT → Prop
  | use {o} : o.noStatic = true → ErasedRVal (.use o)
  | call {f args largs xs us fs} :
      D.sig f.callee f.evidence = some fs → fs.erased = true →
      (∀ a ∈ args, a.noStatic = true) → (∀ a ∈ largs, a.noStatic = true) →
      ErasedRVal (.call f args largs xs us)
  | struct {T fs ts} : (∀ e ∈ fs, e.2.noStatic = true) → ErasedRVal (.struct T fs ts)
  | variant {T v os ts} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.variant T v os ts)
  | tuple {os} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.tuple os none [])
  | array {T os} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.array T os)
  | repeated {o n} : o.noStatic = true → ErasedRVal (.repeated o n)
  | addr {q} : ErasedRVal (.addr q)
  | addrOf {p} : p.noStatic = true → ErasedRVal (.addrOf p)
  | ptr {T p q h} : p.noStatic = true → ErasedRVal (.ptr T p q h)
  | len {p} : p.noStatic = true → ErasedRVal (.len p)
  | replace {p o} : p.noStatic = true → o.noStatic = true → ErasedRVal (.replace p o)
  | transport {o T ps} : o.noStatic = true → ErasedRVal (.transport o T ps)

/-- The body of an erased function (`fn.erase.body`, `core.check.erase`):
every local erasable; no loop, `abort`, `enter`, accessor call, static or
function address; calls only of erased functions. The core has no implicit
drop (`core.syntax.none`), so a body of erasable locals runs no drop glue.
That the erased functions call each other with no cycle is a property of
the program, `ErasedAcyclic`. -/
inductive ErasedBody : Stmt Tm LT → Prop
  | var {x T s} : D.erasable T → ErasedBody s → ErasedBody (.var x T s)
  | assign {p r s} : p.noStatic = true → ErasedRVal D r → ErasedBody s →
      ErasedBody (.assign p r s)
  | letE {x A t s} : ErasedBody s → ErasedBody (.letE x A t s)
  | bind {x p s} : p.noStatic = true → ErasedBody s → ErasedBody (.bind x p s)
  | unpack {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.unpack p s)
  | destruct {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.destruct p s)
  | pack {p ts s} : p.noStatic = true → ErasedBody s → ErasedBody (.pack p ts s)
  | case {o h arms} : o.noStatic = true → (∀ a ∈ arms, ErasedBody a.2.2) →
      ErasedBody (.case o h arms)
  | casePlace {e p h arms} : p.noStatic = true → (∀ a ∈ arms, ErasedBody a.2) →
      ErasedBody (.casePlace e p h arms)
  | select {p v t h s} : p.noStatic = true → ErasedBody s → ErasedBody (.select p v t h s)
  | address {q h p s} : p.noStatic = true → ErasedBody s → ErasedBody (.address q h p s)
  | selectVal {o v t h xs s} : o.noStatic = true → ErasedBody s →
      ErasedBody (.selectVal o v t h xs s)
  | join {j l ps b s} : ErasedBody b → ErasedBody s → ErasedBody (.join j l ps b s)
  | jump {j as} : (∀ a ∈ as, a.noStatic = true) → ErasedBody (.jump j as)
  | ret {o gs} : o.noStatic = true → (∀ a ∈ gs, a.noStatic = true) → ErasedBody (.ret o gs)
  | endE {x s} : ErasedBody s → ErasedBody (.endE x s)
  | clear {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.clear p s)
  | hold {x e p us s} : p.noStatic = true → ErasedBody s → ErasedBody (.hold x e p us s)
  | release {x zs s} : ErasedBody s → ErasedBody (.release x zs s)

/-- The signature of an erased function (`fn.erase.signature`): runtime
parameters erasable, the result `()` or erasable and never `!`, a root
only by `&`. -/
def ErasedSig (fs : FnSig Tm LT) : Prop :=
  (∀ q ∈ fs.params, D.erasable q.2.2) ∧
  (∃ R, fs.ret = .owned R ∧ D.erasable R) ∧
  fs.cAbi = false ∧ fs.dropDef = false

/-- The function an rvalue calls by name. -/
def RVal.callees : RVal Tm LT → List (Callee Tm LT)
  | .call f .. => [f.callee]
  | _ => []

/-- The functions a body calls by name. -/
partial def Stmt.callees : Stmt Tm LT → List (Callee Tm LT)
  | .var _ _ s | .letE _ _ _ s | .bind _ _ s  | .unpack _ s | .destruct _ s
  | .pack _ _ s | .address _ _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s
  | .hold _ _ _ _ s | .release _ _ s =>
    s.callees
  | .asm _ _ _ s | .endAsm _ s => s.callees
  | .labels ls s => (ls.flatMap fun l => l.2.callees) ++ s.callees
  | .branch r _ a s => r.callees ++ a.callees ++ s.callees
  | .goto r a => r.callees ++ a.callees
  | .assign _ (.call f ..) s => f.callee :: s.callees
  | .assign _ _ s => s.callees
  | .holdCall _ f _ _ _ _ s => f.callee :: s.callees
  | .enter _ f _ _ _ s => f.callee :: s.callees
  | .case _ _ arms => arms.flatMap fun a => a.2.2.callees
  | .casePlace _ _ _ arms => arms.flatMap fun a => a.2.callees
  | .join _ _ _ b s => b.callees ++ s.callees
  | .loop _ _ _ _ _ _ b s => b.callees ++ s.callees
  | .openAny _ _ _ _ b => b.callees
  | _ => []

/-- The names a body's `open`s bind, as type parameters with the bounds of
their binders and `?Discard` as their binders have it: what a function's
declarations answer for as for its own type parameters (`Decls`,
`core.any.open`). -/
partial def Stmt.openedScope : Stmt Tm LT → List (TyParam Tm LT)
  | .var _ _ s | .letE _ _ _ s | .bind _ _ s  | .unpack _ s | .destruct _ s
  | .pack _ _ s | .address _ _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s
  | .asm _ _ _ s | .endAsm _ s
  | .hold _ _ _ _ s | .release _ _ s | .assign _ _ s | .holdCall _ _ _ _ _ _ s | .enter _ _ _ _ _ s => s.openedScope
  | .case _ _ arms => arms.flatMap fun a => a.2.2.openedScope
  | .casePlace _ _ _ arms => arms.flatMap fun a => a.2.openedScope
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s | .branch _ _ b s => b.openedScope ++ s.openedScope
  | .labels ls s => (ls.flatMap fun l => l.2.openedScope) ++ s.openedScope
  | .goto _ s => s.openedScope
  | .openAny _ (.any bs _ _) names lnames b =>
    (names.zip bs).map (fun e =>
      { name := e.1
        bounds := boundsAt K (names.map CTy.param) (lnames.map K.var) e.2.1
        maybeLinear := e.2.2.maybeLinear, maybeLocal := e.2.2.maybeLocal }) ++ b.openedScope
  | .openAny _ _ _ _ b => b.openedScope
  | _ => []

/-- The erased functions of a program, by name with their bodies, call
each other with no cycle (`fn.erase.body`, `core.check.erase`): some order
of them has every call go to an earlier one. `expand` gives the functions a
callee stands for: itself, or each implementation of a trait member. -/
def ErasedAcyclic (fns : List (String × Stmt Tm LT))
    (expand : Callee Tm LT → List String) : Prop :=
  ∃ order : List String, order.Nodup ∧ (∀ e ∈ fns, e.1 ∈ order) ∧
    ∀ e ∈ fns, ∀ c ∈ e.2.callees, ∀ g ∈ expand c, g ∈ order →
      order.idxOf g < order.idxOf e.1

variable (sig : FnSig Tm LT)

mutual
/-- `core.check.accessor-def`, `fn.accessor.origin`: the place is rooted in
a parameter held by `&` or `&mut`, in a static, in a name bound by a hold so
rooted, or in storage reached through a permission the `needs` block lends.
A `&mut` result needs a `&mut` root. A local is not a root. It gives the
holds the root goes through, which pass to the caller
(`core.check.accessor.pass`). -/
inductive Rooted : State Tm LT → RPlace Tm → Bool → List String → Prop
  | param {S rp x m T ex} :
      rp.root = .loc x → (x, m, T) ∈ sig.params → m ≠ .val → (ex = true → m = .mut) →
      Rooted S rp ex []
  | static {S rp X} : rp.root = .stat X → Rooted S rp false []
  | hold {S rp x h ex hs} :
      rp.root = .loc x → h ∈ S.holds → h.name = x → (ex = true → S.exclusive rp) →
      RootedAll S h.held hs →
      Rooted S rp ex (x :: hs)
inductive RootedAll : State Tm LT → List (RPlace Tm × Mode) → List String → Prop
  | nil {S} : RootedAll S [] []
  | cons {S e rest hs1 hs2} : Rooted S e.1 (decide (e.2 = .mut)) hs1 → RootedAll S rest hs2 →
      RootedAll S (e :: rest) (hs1 ++ hs2)
end

/-- Accessor results have no explicit apart argument. For two ranges of
the same parent, an identical evaluated endpoint witnesses one side of
`hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁` by reflexivity. Both ranges must already be in
bounds. Compare the entire parent path, including any earlier ranges. -/
def RPlace.adjacentRanges (a b : RPlace Tm) : Bool :=
  match a.path.reverse, b.path.reverse with
  | .range l h :: p, .range l' h' :: q =>
    decide (a.root = b.root ∧ p = q ∧ (h = l' ∨ h' = l))
  | _, _ => false

/-- An element and a half-open range of exactly the same parent.
Either endpoint can witness that these checked loans are apart. -/
def RPlace.elementRange (a b : RPlace Tm) : Option (Tm × Tm × Tm) :=
  match a.path.reverse, b.path.reverse with
  | .elem i :: p, .range lo hi :: q | .range lo hi :: q, .elem i :: p =>
    if a.root = b.root ∧ p = q then some (i, lo, hi) else none
  | _, _ => none

/-- The places `return places` yields against the declared components: each
is whole, of the declared type, and rooted for its mode. A place in the
payload of an open trait value has a type that mentions no opened name, and
is yielded by `&mut` only when the open has `&mut` access
(`core.any.exit`). Yielding a place by `&mut` is a use of it, and by `&` a
read, so neither is against a hold in force (`core.check.hold`): a place an
alias holds is yielded only through the alias. Two yielded places of which
one is exclusive are apart (`core.check.accessor-def`). -/
inductive Yields : State Tm LT → List (Place Tm LT) → List (Bool × CTy Tm LT) → List Tm →
    List (RPlace Tm × Bool) → List String → Prop
  | nil {S} : Yields S [] [] [] [] []
  | cons {S p rp T U t ex ps cs ts rps hs1 hs} :
      PlaceOk K D S p rp T (.whole t) → K.convTy S.logic [] T U → Rooted sig S rp ex hs1 →
      (∀ a ∈ S.opened, ¬ tyMentions K T a.1) →
      (ex = true → ∀ x l, rp.root = .loc x → S.lookup x = some l →
        l.content.sharedOpenOn rp.path = false) →
      (if ex then S.canWrite K rp else S.canRead K rp) →
      Yields S ps cs ts rps hs →
      (∀ q ∈ rps, ex = true ∨ q.2 = true →
        PlaceSep K rp q.1 .disjoint ∨ rp.adjacentRanges q.1 = true ∨
        (∃ P x, x ∈ S.logic ∧ K.hasType S.logic (K.var x.1) P ∧
          (PlaceSep K rp q.1 (.given P) ∨ PlaceSep K q.1 rp (.given P))) ∨
        (∃ i lo hi, rp.elementRange q.1 = some (i, lo, hi) ∧
          (K.same S.logic i hi ∨ ∃ j, K.nextIndex i = some j ∧ K.same S.logic j lo))) →
      Yields S (p :: ps) ((ex, U) :: cs) (t :: ts) ((rp, ex) :: rps) (hs1 ++ hs)

/-! ## Statements -/

/-- `core.check.end`, `core.check.return`, `core.check.drop-def`: the
content may be discarded with no action. It is moved-out, or of a plain
type, or open with its enclosing obligation consumed and every field so. A
place whose type implements `Drop` does not end open: its `drop` takes the
whole value (`values.open.owned`). -/
inductive Discardable : CTy Tm LT → Content Tm LT → Prop
  | plain {T c} : D.plain T → Discardable T c
  | moved {T} : Discardable T .moved
  /-- `core.any.exit`: with owned access, an open trait value whose payload
  is moved out is moved-out. -/
  | anyGone {T t U} : Discardable T (.anyOpen .val t U .moved)
  | opened {T fs} : D.dropImpl T = false → (∀ e ∈ fs, Discardable e.2.1 e.2.2) →
      Discardable T (.opened fs false)

/-- The parameters that must be whole at a return, each with the name of
its final content. The `self` of a `Drop` implementation's `drop` is not
one of them (`core.check.drop-def`). -/
def mutParams : List (Listed Tm) :=
  (if sig.dropDef then sig.params.drop 1 else sig.params).filterMap fun q =>
    if q.2.1 = .mut then some { place := q.1, var := finalName q.1 } else none

/-- `core.check.drop-def`: at a return of `drop`, `self` is moved-out, whole
or open, and a field still whole is one that ends with no permission. What
needs one has ended by a call before. An enum's payload is moved out by a
`case` that takes `self`. -/
def DropSelf (S : State Tm LT) : Prop :=
  sig.dropDef = true → ∃ x m T l, sig.params.head? = some (x, m, T) ∧ S.lookup x = some l ∧
    (l.content = .moved ∨ (D.partsDiscard T = true ∧ ∃ t, l.content = .whole t) ∨
      ∃ fs ob, l.content = .opened fs ob ∧
        ∀ e ∈ fs, Discardable D e.2.1 e.2.2 ∨ ((∃ t, e.2.2 = .whole t) ∧ D.droppable e.2.1))

/-- `core.check.case`: whether a `case` may take the operand `o` of the type
`T` apart. The `drop` of a type that has one of its own takes the whole value
(`values.open.owned`), and only that `drop` takes its `self` apart. -/
def MayTakeApart (o : Operand Tm LT) (T : CTy Tm LT) : Prop :=
  D.dropImpl T = false ∨
    sig.dropDef = true ∧ ∃ x q ps, sig.params = (x, q) :: ps ∧ o = .move (.loc x)

/-- The names an arm gives the components of its variant's payload: `h.0`,
`h.1`, .. after the arm's fact `h`. -/
def payloadNames (h : String) (n : Nat) : List String :=
  (List.range n).map fun i => h ++ "." ++ toString i

/-- What an arm of a `case` knows (`core.check.case`; reading of the owner,
2026-12-09): each component of the payload as a new logical variable, and
`h : @(t === V(y..))`. -/
def armFacts (T : CTy Tm LT) (t : Tm) (h v : String) (Us : List (CTy Tm LT)) :
    List (String × LT) :=
  let ys := payloadNames h Us.length
  (ys.zip Us).map (fun e => (e.1, K.snap e.2)) ++ [(h, K.variantEq T t v (ys.map K.var))]

/-- The state an arm of a `case` by value starts in (`core.check.case`). The
operand is moved only in an arm written with a binder list, even an empty
one (RFC 0034); the runtime fields are new locals whose contents are the
payload's names. -/
def armState (S S1 : State Tm LT) (T : CTy Tm LT) (t : Tm) (h v : String)
    (binds : Option (List String)) (Us : List (CTy Tm LT)) : State Tm LT :=
  match binds with
  | none => S.addLogic (armFacts K T t h v Us)
  | some binds =>
    let runtime := ((payloadNames h Us.length).zip Us).filter fun e => !e.2.isLogical
    { S1 with
      locals := S1.locals ++ (binds.zip runtime).map fun e =>
        (e.1, { ty := e.2.2, content := .whole (K.var e.2.1) })
      logic := S1.logic ++ armFacts K T t h v Us }

/-- The state where the enum or union at the place `rp` is known to be its
variant `v`: the payload `p@V` is the payload's names (`core.check.case`,
`core.check.select`). -/
def inVariant (S : State Tm LT) (rp : RPlace Tm) (T : CTy Tm LT) (t : Tm) (h v : String)
    (Us : List (CTy Tm LT)) : State Tm LT :=
  let S2 := S.addLogic (armFacts K T t h v Us)
  { S2 with
    known := (rp, v) :: S2.known
    payloads := (rp, v, K.variant T v ((payloadNames h Us.length).map K.var)) :: S2.payloads }

/-- The labels of a group as join points at the state `S`. -/
def labelSigs (S : State Tm LT) (mv : String → List String)
    (ls : List (LabelHead Tm LT × Stmt Tm LT)) : Joins Tm LT :=
  ls.map fun l => (l.1.name, { listed := l.1.listed, params := l.1.params, base := S
                               unavailable := l.1.gone, moved := mv l.1.name })

/-- Outgoing transfers, with their actual states. A nested join consumes
only its own jumps. Transfers to an enclosing label pass through. -/
abbrev Transfers (Tm LT : Type) := List (String × State Tm LT)

/-- RFC 0240, `core.check.join`. Arrives checks each edge separately.
Here all edges are known, so a fresh name cannot discard a common
original term at its original type. Compare the type chosen at the
join, not the type on any particular incoming path. -/
def Retains (base : State Tm LT) (j : String) (edges : Transfers Tm LT)
    (shaped : List (String × Content Tm LT)) : Prop :=
  ∀ e ∈ shaped, ∀ leaf ∈ (e.2.wholePaths .bool []).zip (e.2.wholeLeaves .bool),
    match fieldAt K D base e.1 leaf.1.1 with
    | some (A, .whole t) =>
      A = leaf.2.2 →
      (∀ edge ∈ edges, edge.1 = j →
        ((fieldAt K D edge.2 e.1 leaf.1.1).map Prod.snd) = some (.whole t)) →
      leaf.2.1 = t
    | _ => True

/-- The judgement `D; J; G; L |- s : R` (chapter 13, "Checking
statements"); `R` is the current function's signature. -/
inductive Checks : Joins Tm LT → State Tm LT → Stmt Tm LT → optParam (Transfers Tm LT) [] → Prop
  /-- `var x: T; s`; never of an unsized type (`core.ctx.unsized`). -/
  | var {out J S x T s} :
      S.fresh x → D.unsized T = false → ¬ D.lentOnly T →
      Checks J (S.addLocal x { ty := T, content := .moved }) s out →
      Checks J S (.var x T s) out
  /-- `core.check.assign`: the place is moved-out, and assignment never
  drops. A logical place is never the target. -/
  | assign {out J S S1 S2 p rp r T T' t s} :
      PlaceOk K D S p rp T .moved → S.canWrite K rp → T.isLogical = false →
      RValOk K D S r T' t S1 → K.convTy S1.logic [] T' T →
      Writes K D S1 rp (.whole t) S2 →
      Checks J S2 s out →
      Checks J S (.assign p r s) out
  /-- `core.check.construct`: only a pure term of the field's type can
  initialize a logical field. -/
  | assignTerm {out J S S1 p f rp T fs ob V decls U A F t s} :
      PlaceOk K D S p rp T (.opened fs ob) → fs.lookup f = some (V, .moved) →
      V.isLogical = true → S.canWrite K rp →
      D.fieldsOf T = some decls → decls.lookup f = some U →
      initFieldType K fs U = some (.logical A F) →
      K.hasType S.logic t A →
      Writes K D S rp
        (.opened (fs.map fun e => if e.1 = f then (f, .logical A F, .whole t) else e) ob) S1 →
      Checks J S1 s out →
      Checks J S (.assign (.field p f) (.term t) s) out
  /-- `let x := t`: a pure term, checked by the kernel
  (`core.syntax.terms`). -/
  | letE {out J S x A t s} :
      S.fresh x → K.hasType S.logic t A →
      Checks J (S.addLogic [(x, K.defined A t)]) s out →
      Checks J S (.letE x A t s) out
  /-- `core.check.bind`: `x` names the logical value at a readable place,
  which a logical value shares, so the place is unchanged. -/
  | bind {out J S x p rp A F t s} :
      S.fresh x → PlaceOk K D S p rp (.logical A F) (.whole t) →
      S.canRead K rp →
      Checks J (S.addLogic [(x, K.defined A t)]) s out →
      Checks J S (.bind x p s) out
  /-- `core.check.unpack`: each field is whole at the struct's value, and its
  type has each sibling replaced by the sibling's value at the opening. The
  enclosing `!Discard` obligation, if the type is declared so, stays. -/
  | unpack {out J S S1 p rp T t fs s} :
      PlaceOk K D S p rp T (.whole t) → D.fieldsOf T = some fs → ¬ D.sealedFrom T S.module → ¬ D.lentOnly T →
      S.canWrite K rp →
      Writes K D S rp
        (.opened (fs.map fun e =>
          (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) (D.linear T)) S1 →
      Checks J S1 s out →
      Checks J S (.unpack p s) out
  /-- `core.check.unpack`, `core.check.construct`: an uninitialized struct
  destination is opened with every field moved-out. It has no enclosing
  value to consume. -/
  | unpackNew {out J S S1 p rp T fs s} :
      PlaceOk K D S p rp T .moved → D.fieldsOf T = some fs → ¬ D.sealedFrom T S.module → ¬ D.lentOnly T →
      S.canWrite K rp →
      Writes K D S rp (.opened (fs.map fun e => (e.1, e.2, .moved)) false) S1 →
      Checks J S1 s out →
      Checks J S (.unpack p s) out
  /-- `core.check.destruct`: a whole owned struct is opened and its
  enclosing obligation consumed. -/
  | destruct {out J S S1 p rp T t fs s} :
      PlaceOk K D S p rp T (.whole t) → D.fieldsOf T = some fs → D.destructible T S.module →
      S.owned rp → S.canWrite K rp →
      Writes K D S rp
        (.opened (fs.map fun e =>
          (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) false) S1 →
      Checks J S1 s out →
      Checks J S (.destruct p s) out
  /-- `core.check.pack`: no field is moved-out, and each field's type equals
  its declared type at the fields' values, given the proofs. -/
  | pack {out J S S1 p rp T cs ob fs ts proofs s} :
      PlaceOk K D S p rp T (.opened cs ob) → D.fieldsOf T = some fs →
      MarkedClosed K S (D.markedArgs T) →
      cs.map Prod.fst = fs.map Prod.fst →
      Forall₂ (fun (c : String × CTy Tm LT × Content Tm LT) t => c.2.2 = .whole t) cs ts →
      (∀ c ∈ cs, ∀ U, fs.lookup c.1 = some U →
        let expected := K.substTy (.fields ((cs.map Prod.fst).zip ts)) U
        K.convTy S.logic proofs c.2.1 expected) →
      S.canWrite K rp →
      Writes K D S rp (.whole (K.struct T ((cs.map Prod.fst).zip ts))) S1 →
      Checks J S1 s out →
      Checks J S (.pack p proofs s) out
  /-- `core.any.open`: a whole place with its own entry (a local, or a
  component of an open place, as `Writes` requires of a content that is
  not whole) is opened with the access its path gives it now, recorded:
  `&` where it may be read, `&mut` where written, owned where it is also an
  owned local's. The names are fresh, and each opened type meets the
  bounds of its binder (`D` answers for it as for a type parameter). The
  body has no continuation. -/
  | openAny {out J S S1 p rp T T' binders ls body t m names lnames e s} :
      PlaceOk K D S p rp T' (.whole t) → K.convTy S.logic [] T' T → T = .any binders ls body →
      (∀ j ∈ rp.path, j = .any ∨ ∃ f, j = .field f) → (∃ x, rp.root = .loc x) →
      names.length = binders.length → lnames.length = ls.length →
      (e :: names ++ lnames).Nodup → (∀ y ∈ e :: names ++ lnames, S.fresh y) →
      (∀ y ∈ names ++ lnames, y ∉ S.openParams ∧ y ∉ S.opened.map Prod.fst) →
      (match m with
        | .shr => S.canRead K rp
        | .mut => S.canWrite K rp
        | .val => S.canWrite K rp ∧ S.owned rp) →
      (∀ q ∈ names.zip binders, ∀ b ∈ boundsAt K (names.map CTy.param) (lnames.map K.var) q.2.1,
        D.implements (.param q.1) b) →
      Writes K D S rp
        (.anyOpen m t (anyAt K (names.map CTy.param) (lnames.map K.var) body) (.whole (K.var e)))
        S1 →
      Checks J ((openedState K S1 T binders ls names lnames).addLogic
        [(e, K.snap (anyAt K (names.map CTy.param) (lnames.map K.var) body))]) s out →
      Checks J S (.openAny p T names lnames s) out
  /-- `core.any.close`: the payload is whole and no hold is on it; the place
  is whole again, at its content at the `open` after read access and at a
  fresh content otherwise. -/
  | packAny {out J S S1 p rp T m t U u t' x s} :
      PlaceOk K D S p rp T (.anyOpen m t U (.whole u)) →
      (∀ h ∈ S.held, ¬ (rp.push .any).prefixOf h.1) →
      t' = (if m = .shr then t else K.var x) → S.fresh x →
      Writes K D S rp (.whole t') S1 →
      Checks J (S1.addLogic [(x, K.snap T)]) s out →
      Checks J S (.pack p [] s) out
  /-- `core.check.case`, by value. -/
  | case {out} {rows : List (Transfers Tm LT)} {J S S1 o T t h arms vs} :
      OperandOk K D S o T t S1 → D.variants T = some vs →
      arms.map Prod.fst = vs.map Prod.fst → S.fresh h →
      (∀ a ∈ arms, a.2.1.isSome → MayTakeApart D sig o T) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us → ∀ xs, a.2.1 = some xs →
        xs.length = (Us.filter fun U => !U.isLogical).length ∧ xs.Nodup ∧
          h ∉ xs ∧ ∀ x ∈ xs, S1.fresh x) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us →
        ∀ y ∈ payloadNames h Us.length, S.fresh y ∧ y ∉ a.2.1.getD []) →
      rows.length = arms.length →
      (∀ a ∈ arms.zip rows, ∀ Us, vs.lookup a.1.1 = some Us →
        Checks J (armState K S S1 T t h a.1.1 a.1.2.1 Us) a.1.2.2 a.2) →
      out = rows.flatten →
      Checks J S (.case o h arms) out
  /-- `core.check.case`, on the tag of a place: the place keeps its content,
  and its payload `p@V` is the arm's payload names in each arm
  (`G[p@V -> payload]`). -/
  | casePlace {out} {rows : List (Transfers Tm LT)} {J S ex p rp T t h arms vs} :
      PlaceOk K D S p rp T (.whole t) → D.variants T = some vs →
      arms.map Prod.fst = vs.map Prod.fst → S.fresh h →
      (if ex then S.canWrite K rp else S.canRead K rp) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us → ∀ y ∈ payloadNames h Us.length, S.fresh y) →
      rows.length = arms.length →
      (∀ a ∈ arms.zip rows, ∀ Us, vs.lookup a.1.1 = some Us →
        Checks J (inVariant K S rp T t h a.1.1 Us) a.1.2 a.2) →
      out = rows.flatten →
      Checks J S (.casePlace ex p h arms) out
  /-- `core.check.select`: there is no `case` on a union. What follows knows
  what the arm of a `case` on the tag of a place does. -/
  | select {out J S p rp T t vs v Us pr h s} :
      PlaceOk K D S p rp T (.whole t) → D.union T = some vs → vs.lookup v = some Us →
      K.hasType S.logic pr (K.isVariant T t v) → S.fresh h →
      (∀ y ∈ payloadNames h Us.length, S.fresh y) →
      Checks J (inVariant K S rp T t h v Us) s out →
      Checks J S (.select p v pr h s) out
  /-- `core.place.ptr`: the fact lists each pointer named for the place or for
  one around it, in the order in which they were named. It is no use of the
  place, which may be held or without a value. -/
  | address {out J S p rp T c R lent q h A Q s named} :
      PlaceAt K D S p rp T c → rootOf D S (S.home rp) = some (R, lent) →
      hasAddress D R (S.home rp) T lent = true →
      K.ptrTy = some Q → S.fresh q → S.fresh h → q ≠ h →
      WaysOk K D S (S.home rp) R S.ptrs named →
      K.addressFacts T c.asWhole (K.var q) (named.map fun e => (e.1, e.2.map (·.map Prod.fst)))
        (named.flatMap fun e => (e.2.getD []).flatMap Prod.snd) = some A →
      Checks J { S.addLogic [(q, Q), (h, A)] with
        ptrs := S.ptrs ++ [(S.home rp, q)]
        located := if p.located then q :: S.located else S.located } s out →
      Checks J S (.address q h p s) out
  /-- `core.check.select`, by value: the union is moved whole, as by a
  `case` arm with a binder list, and its runtime payload is the new locals;
  `h` names the payload as in that arm. -/
  | selectVal {out J S S1 o T t vs v Us pr h xs s} :
      OperandOk K D S o T t S1 → D.union T = some vs → vs.lookup v = some Us →
      K.hasType S.logic pr (K.isVariant T t v) → S.fresh h →
      xs.length = (Us.filter fun U => !U.isLogical).length → xs.Nodup → h ∉ xs →
      (∀ x ∈ xs, S1.fresh x) →
      (∀ y ∈ payloadNames h Us.length, S.fresh y ∧ y ∉ xs) →
      Checks J (armState K S S1 T t h v (some xs) Us) s out →
      Checks J S (.selectVal o v pr h xs s) out
  /-- `core.check.join`. -/
  | join {out first later J S j listed params body rest U Mv Sh Sb} :
      Enters K D S listed params U Mv Sh Sb →
      Checks J Sb body later →
      Checks ((j, { listed, params, base := S, unavailable := U, moved := Mv, shaped := Sh }) :: J) S rest first →
      Retains K D S j first Sh →
      out = first.filter (·.1 != j) ++ later →
      Checks J S (.join j listed params body rest) out
  | jump {J S j js args} :
      J.lookup j = some js → Arrives K D S js args →
      Checks J S (.jump j args) [(j, S)]
  /-- `core.check.loop`: entering is arriving at the head; the body knows the
  head's parameters. Breaks agree on the exit shape as at a join. -/
  | loop {out first later J S l listed params inits exitListed exitParams body rest U Ue Me Sh Sb Sa} :
      Arrives K D S { listed, params, base := S, unavailable := U } inits →
      Enters K D S listed params U [] [] Sb →
      Enters K D S exitListed exitParams Ue Me Sh Sa →
      Checks ((l, { listed, params, base := S, unavailable := U }) ::
          (l ++ ".exit", { listed := exitListed, params := exitParams, base := S,
                           unavailable := Ue, moved := Me, shaped := Sh }) :: J) Sb body first →
      Checks J Sa rest later →
      Retains K D S (l ++ ".exit") first Sh →
      out = first.filter (fun e => e.1 != l && e.1 != l ++ ".exit") ++ later →
      Checks J S (.loop l listed params inits exitListed exitParams body rest) out
  | continue {J S l js args} :
      J.lookup l = some js → Arrives K D S js args →
      Checks J S (.continue l args) [(l, S)]
  | break {J S l js args} :
      J.lookup (l ++ ".exit") = some js → Arrives K D S js args →
      Checks J S (.break l args) [(l ++ ".exit", S)]
  /-- `core.check.return`: the result checks; every `&mut` parameter is
  whole; every owned local is discardable; no hold is in force; the `gives`
  arguments check with `final x` the current content of `x`. -/
  | ret {J S S1 o T R t gives σ} :
      sig.ret = .owned R →
      -- `core.check.logical-results`: the first gives are the logical
      -- results' terms, which the result's type names
      sig.results ≤ gives.length → sig.results ≤ sig.gives.length →
      (∀ a ∈ gives.take sig.results, ∃ t, a = .term t) →
      OperandOk K D S o T t S1 →
      K.convTy S1.logic [] T
        (if sig.results = 0 then R else K.substTy (resultsInst (sig.gives.take sig.results) gives) R) →
      ListedWhole K D S1 (mutParams sig) {} σ →
      (∀ e ∈ S1.locals, e.2.access = .owned → sig.dropsSelf e.1 = false →
        Discardable D e.2.ty e.2.content) →
      (∀ e ∈ S1.locals, e.2.content.hasAnyOpen = false) →
      DropSelf D sig S1 → S1.holds = [] →
      JumpArgsOk K S1 (σ.bind sig.result t) gives sig.gives →
      ClosedGives K S1 sig.closed gives sig.gives →
      Checks J S (.ret o gives)
  /-- `core.check.return` for an accessor, `core.check.accessor-def`,
  `core.check.accessor.pass`. Each yielded place is rooted for its mode, and
  the only holds in force are those the roots go through; they pass to the
  caller. A trait value place may be left open under a returned borrow
  (`core.any.exit`): the release closes it, and none is open after it. The `gives` arguments are checked at the final contents: each
  `&mut` component gets a fresh variable, the holds are released as the
  caller will release them, and `final x` is then the content of `x`. -/
  | retPlaces {J S S1 S2 ps cs ts rps hs fvs gives σ} :
      sig.ret = .places cs → Yields K D sig S ps cs ts rps hs →
      (∀ h ∈ S.holds, h.name ∈ hs) →
      (∀ e ∈ S.locals, e.2.access = .owned → Discardable D e.2.ty e.2.content) →
      (∀ e ∈ S.locals, e.2.access = .owned → e.2.content.hasAnyOpen = false) →
      (∀ e ∈ S2.locals, e.2.content.hasAnyOpen = false) →
      fvs.length = cs.length → fvs.Nodup → (∀ v ∈ fvs, S.fresh v) →
      WritesAll K D (S.addLogic ((fvs.zip cs).map fun e => (e.1, K.snap e.2.2)))
        ((rps.zip fvs).filterMap fun e => if e.1.2 then some (e.1.1, K.var e.2) else none) S1 →
      Unwinds K D S1 S2 →
      ListedWhole K D S2 (mutParams sig) {} σ →
      JumpArgsOk K S2
        ((σ.bind sig.result (resultTerm K (.tuple (cs.map (·.2))) ts)).bind (finalName sig.result)
          (resultTerm K (.tuple (cs.map (·.2))) ((rps.zip (ts.zip fvs)).map fun e => if e.1.2 then K.var e.2.2 else e.2.1)))
        gives sig.gives →
      ClosedGives K S2 sig.closed gives sig.gives →
      Checks J S (.retPlaces ps gives)
  /-- `core.check.absurd`: a path that ends in a proof of `False`. -/
  | absurd {J S t} : K.hasType S.logic t K.falseProp → Checks J S (.absurd t)
  /-- `core.check.end`. -/
  | endE {out J S x l s} :
      S.lookup x = some l → l.access = .owned → Discardable D l.ty l.content →
      (∀ e ∈ S.held, e.1.root ≠ .loc x) →
      Checks J (S.removeLocal x) s out →
      Checks J S (.endE x s) out
  /-- `core.check.clear` (RFC 0032): a clearable, writable place whose
  content `end` would accept becomes moved-out. -/
  | clear {out J S p rp T c S1 s} :
      PlaceOk K D S p rp T c → rp.clearable = true → Discardable D T c →
      S.canWrite K rp → Writes K D S rp .moved S1 → Checks J S1 s out →
      Checks J S (.clear p s) out
  /-- `core.check.hold`: `p` is whole, and apart from every hold in force by
  the proofs given. `x` names it, with its content. -/
  | hold {out J S x ex p rp T t us s} :
      PlaceOk K D S p rp T (.whole t) → (ex = true → S.exclusive rp) →
      ApartFrom K S.logic (.plain (rp, modeOf ex)) (S.held.map .plain) us [] → S.fresh x →
      Checks J
        { S with
          locals := S.locals ++ [(x, { ty := T, access := .lent ex, content := .whole t })]
          holds := S.holds ++ [{ name := x, held := [(rp, modeOf ex)] }] } s out →
      Checks J S (.hold x ex p us s) out
  /-- `core.check.accessor`: the accessor is called as a call is, and its
  arguments stay held until the release. The entries of `gives` that do not
  mention `final` are bound now. -/
  | holdCall {out J S S2 S3 x f args largs ys us fs σ σ' ws used cs es s} :
      Passes K D S f args largs us fs σ S2 ws used →
      D.scopeEnter f.callee = false → D.scopeExit f.callee = false → fs.ret = .places cs → cs ≠ [] →
      es.length = cs.length → (x :: es).Nodup → (∀ e ∈ x :: es, S2.fresh e) →
      GivesOk K (S2.addLogic ((es.zip cs).map fun e => (e.1, K.snap (K.substTy σ e.2.2))))
        (σ.bind fs.result (resultTerm K (yieldedLocal K σ cs es).ty (es.map K.var))) ys
        (fs.gives.filter fun g => !K.mentionsFinal g.2) S3 σ' →
      x ∉ ys →
      Checks J
        { S3 with
          locals := S3.locals ++ [(x, yieldedLocal K σ cs es)]
          holds := S3.holds ++
            [{ name := x
               held := used.filter (·.2 ≠ .val)
               kind := .accessor σ' (fs.gives.filter fun g => K.mentionsFinal g.2) ws fs.result }] }
        s out →
      Checks J S (.holdCall x f args largs ys us s) out
  /-- `core.check.release`. -/
  | release {out J S S1 x zs s} :
      Releases K D S x zs S1 → Checks J S1 s out →
      Checks J S (.release x zs s) out
  /-- `core.check.enter`: `x` is bound by a hold not entered before, of the
  mode `enter` takes its receiver by: `&`, or `&mut` for an exclusive scope.
  `enter` is passed `x` and its other arguments, and gives its results, as a
  call does; `v` is its runtime result. So a hold of `x` taken before the
  entry and still in force excludes it, and an `enter` that takes `&mut` may
  write the place, whose content is new after it. The hold records the
  implementation's `exit` at the key: the logical argument that `enter` was
  called at, or the one it gave (`Decls.exitOf`). An exclusive scope's place
  is held by `&mut` until the exit (`core.check.enter.exclusive`). -/
  | enter {exclusive : Bool} {arg : Arg Tm LT} {out J S S1 S2 S3 S4 v f fs x args binds target σ σ1 σ' ws used h l t R s} :
      D.sig f.callee f.evidence = some fs → D.scopeEnter f.callee = true →
      h ∈ S.holds → h.name = x → h.entered = false →
      S.lookup x = some l → l.access = .lent exclusive → l.content = .whole t →
      arg = (if exclusive then .mut (.loc x) else .shr (.loc x)) →
      Passes K D S f (arg :: args) [] [] fs σ S1 ws used → fs.ret = .owned R →
      WritesAll K D S1 ws S2 →
      GivesOk K S2 σ (binds.take fs.results) (fs.gives.take fs.results) S3 σ1 →
      S3.fresh v →
      GivesOk K
        { S3 with
          locals := S3.locals ++ [(v, { ty := K.substTy σ1 R, content := .whole (K.var v) })]
          logic := S3.logic ++ [(v, K.snap (K.substTy σ1 R))] }
        (σ1.bind fs.result (K.var v)) (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ' →
      D.exitOf f ((binds.take fs.results).map K.var) = some target →
      Checks J
        { S4 with
          holds := S4.holds.map fun h' =>
            if h'.name = x then
              { h' with entered := true, exitFn := some target
                        own := if exclusive then some { root := .loc x } else none }
            else h' } s out →
      Checks J S (.enter v f x args binds s) out
  /-- `asm.label.facts`: each point is a join point at the labels' branch
  point, and each body and the statement after may arrive at all of them.
  `mv` says which of its `gone` locals every arrival at a label has
  moved-out. -/
  | labels {out J S ls rest first} {mv : String → List String} {Sb : String → State Tm LT}
      {rows : List (Transfers Tm LT)} :
      (ls.map fun l => l.1.name).Nodup →
      (∀ l ∈ ls, Enters K D S l.1.listed l.1.params l.1.gone (mv l.1.name) [] (Sb l.1.name)) →
      rows.length = ls.length →
      (∀ a ∈ ls.zip rows, Checks (labelSigs S mv ls ++ J) (Sb a.1.1.name) a.1.2 a.2) →
      Checks (labelSigs S mv ls ++ J) S rest first →
      out = (first ++ rows.flatten).filter (fun e => !(ls.map fun l => l.1.name).contains e.1) →
      Checks J S (.labels ls rest) out
  /-- `asm.jump`: what the instruction gives is known on both ways, with what
  its result is on each. -/
  | branch {J S S1 r T t h yes no outYes outNo} :
      RValOk K D S r T t S1 → K.convTy S1.logic [] T .bool → S1.fresh h →
      Checks J (S1.addLogic (armFacts K .bool t h "true" [])) yes outYes →
      Checks J (S1.addLogic (armFacts K .bool t h "false" [])) no outNo →
      Checks J S (.branch r h yes no) (outYes ++ outNo)
  | goto {out J S S1 r T t s} :
      RValOk K D S r T t S1 → K.convTy S1.logic [] T .never →
      Checks J S1 s out → Checks J S (.goto r s) out
  /-- `asm.input`, `asm.reg`: an input has a value, and each other register
  of the block holds something that nothing is known of. What may stand in
  a block is `asmFault`. -/
  | asm {out J S S1 arch xs ys s} {ws : List (String × String)} :
      (∀ x ∈ xs, ∃ l t, S.lookup x = some l ∧ l.content = .whole t) →
      ys.Nodup → (∀ y ∈ ys, ∃ l, S.lookup y = some l ∧ l.access = .owned ∧ l.content = .moved) →
      ws.map Prod.fst = ys → (ws.map Prod.snd).Nodup → (∀ w ∈ ws, S.fresh w.2) →
      WritesAll K D
        (S.addLogic (ws.filterMap fun w => (S.lookup w.1).map fun l => (w.2, K.snap l.ty)))
        (ws.map fun w => ({ root := .loc w.1 }, K.var w.2)) S1 →
      Checks J S1 s out → Checks J S (.asm arch xs ys s) out
  /-- `asm.block`: a register that is gone holds no value. -/
  | endAsmNil {out J S s} : Checks J S s out → Checks J S (.endAsm [] s) out
  | endAsm {out J S S1 x l gone s} :
      S.lookup x = some l → l.access = .owned → Discardable D l.ty l.content →
      S.canWrite K { root := .loc x } → Writes K D S { root := .loc x } .moved S1 →
      Checks J S1 (.endAsm gone s) out → Checks J S (.endAsm (x :: gone) s) out

/-- The pointers that a signature names, each with its place
(`core.place.ptr.param`). -/
def pointersOf (sig : FnSig Tm LT) : List (RPlace Tm × String) :=
  sig.needs.filterMap fun q => q.place.map fun (x, w) => ({ root := .loc x, path := w.map .field }, q.name)

/-- The state a function's body starts from: its parameters whole at their own
names, its `needs` block in `L`, and its named pointers. -/
def bodyStart : State Tm LT :=
    { locals := sig.called.params.map fun q =>
        (q.1, { ty := q.2.2
                access := (match q.2.1 with
                  | .val => .owned
                  | .shr => .lent false
                  | .mut => .lent true)
                content := .whole (K.var q.1) })
      logic := sig.generic ++ sig.params.map (fun q => (q.1, K.snap q.2.2)) ++
        sig.needs.map fun q => (q.name, q.ty)
      openParams := (sig.typeParams.map TyParam.name ++ sig.generic.map Prod.fst).filter
        (· ∉ sig.closed)
      closedVars := sig.closed
      module := sig.module
      ptrs := pointersOf sig
      located := (pointersOf sig).map (·.2) }

/-- Each entry `ptr x.w` of a signature is a pointer, of a place with an address
that a parameter by `&` or `&mut` lends (`core.place.ptr.param`). -/
def PointersNamed (S : State Tm LT) : Prop :=
  ∀ e ∈ pointersOf sig, ∃ l U Q, S.lookup (match e.1.root with | .loc x | .stat x => x) = some l ∧
    l.access ≠ .owned ∧ fieldTypeAt D l.ty e.1.path = some U ∧
    hasAddress D l.ty e.1 U true = true ∧
    K.ptrTy = some Q ∧ K.hasType S.logic (K.var e.2) Q

/-- A function's body checks against its signature, starting from its
parameters whole at their own names and its `needs` block in `L`
(`core.syntax.functions`). `D` carries the bounds of the function's type
parameters. An erased function's signature and body also meet
`core.check.erase`, and every body `asm.code`. -/
def FnChecks (body : Stmt Tm LT) : Prop :=
  (D.sizedSignature sig = true ∧ (sig.erased = true → ErasedSig D sig ∧ ErasedBody D body)) ∧
  asmFault D {} body = none ∧
  PointersNamed K D sig (bodyStart K sig) ∧
  (∀ q ∈ sig.needs, q.form = none) ∧
  Checks K D sig [] (bodyStart K sig) body

/-- What a borrow that crosses may cover, in either direction
(`foreign.borrow`, `foreign.borrow.result`): a plain value, an object, a slice
of plain values, or with `&` a text. -/
def ForeignLoanOk (exclusive : Bool) (T : CTy Tm LT) : Prop :=
  D.complete T ∨ D.object T ∨ (∃ E, T = .slice E ∧ D.complete E) ∨
    (exclusive = false ∧ T = .str)

/-- A right that names something, as a thread's `Current` does, is only lent with
`&`: by value or with `&mut` foreign code could keep it past the call. -/
def ForeignRightOk (mode : Mode) (T : CTy Tm LT) : Prop :=
  D.lendable T ∧ match T with
    | .named _ _ (_ :: _) _ => mode = .shr
    | _ => True

/-- What foreign code may pass for one parameter: a plain value, the right to
one of its own objects or a box (`foreign.own.cross`), a borrow, or a right that the
signature lists: lent with `&`, or a new one for the call (`foreign.roots`). -/
def ForeignParamOk : Mode → CTy Tm LT → Prop
  | .val, T => D.complete T ∨ D.owner T ∨ ForeignRightOk D .val T
  | .mut, T => ForeignLoanOk D true T ∨ ForeignRightOk D .mut T
  | .shr, T => ForeignLoanOk D false T ∨ ForeignRightOk D .shr T

/-- `core.check.foreign`: the entry rules for a defined C-ABI function. It has
no logical or const parameters and no `needs`: foreign code proves nothing. It
may have type parameters, which its caller cannot see (`foreign.callback.generic`). The function
has each right at most once, lent or its own. -/
def ForeignEntryOk : Prop :=
  (∀ q ∈ sig.typeParams, q.const = false) ∧ sig.generic = [] ∧ sig.needs = [] ∧
  (∀ q ∈ sig.params, ForeignParamOk D q.2.1 q.2.2) ∧
  sig.params.Pairwise (fun p q => D.lendable p.2.2 → p.2.2 ≠ q.2.2) ∧
  ((∃ R, sig.ret = .owned R ∧ (R = .tuple [] ∨ D.complete R ∨ D.owner R ∨ D.tagged R)) ∨
    ∃ exclusive T, sig.ret = .places [(exclusive, T)] ∧ ForeignLoanOk D exclusive T)

end Proverb.CoreSpec
