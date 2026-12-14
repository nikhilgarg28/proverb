import Proverb.CoreSpec.Context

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
  | fnAddr {S g Ts is} : OperandUses S (.fnAddr g Ts is) []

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

/-- The runtime arguments of a call against its parameters
(`core.check.call`). Each parameter is bound to its argument's value. A
place passed by `&mut` gets a fresh variable for its content after the
call, bound to `final x`; the write of that variable to the place is
returned, to be done when the call returns or the hold of an accessor call
is released. Every place used is returned for the overlap check. -/
inductive ArgsOk : State Tm LT → List (Arg Tm LT) → List (String × Mode × CTy Tm LT) →
    Inst Tm LT → State Tm LT → Inst Tm LT → List (RPlace Tm × Tm) →
    List (RPlace Tm × Mode) → Prop
  | nil {S σ} : ArgsOk S [] [] σ S σ [] []
  | val {S S1 S2 o x T P t as ps σ σ2 ws u used} :
      OperandOk K D S o T t S1 → OperandUses K D S o u → K.convTy S.logic [] T (K.substTy σ P) →
      ArgsOk S1 as ps (σ.bind x t) S2 σ2 ws used →
      ArgsOk S (.val o :: as) ((x, .val, P) :: ps) σ S2 σ2 ws (u ++ used)
  | shr {S S2 p rp x T P t as ps σ σ2 ws used} :
      PlaceOk K D S p rp T (.whole t) → S.canRead K rp → K.convTy S.logic [] T (K.substTy σ P) →
      ArgsOk S as ps (σ.bind x t) S2 σ2 ws used →
      ArgsOk S (.shr p :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws ((rp, .shr) :: used)
  | mut {S S2 p rp x T P t v as ps σ σ2 ws used} :
      PlaceOk K D S p rp T (.whole t) → S.canWrite K rp → K.convTy S.logic [] T (K.substTy σ P) →
      S.fresh v →
      ArgsOk (S.addLogic [(v, K.snap T)]) as ps ((σ.bind x t).bind (finalName x) (K.var v))
        S2 σ2 ws used →
      ArgsOk S (.mut p :: as) ((x, .mut, P) :: ps) σ S2 σ2 ((rp, K.var v) :: ws)
        ((rp, .mut) :: used)
  /-- `core.check.place-tuple`: each part is read as a `&` argument; the
  tuple's type and content are its parts'. -/
  | shrs {S S2 qs rps Ts ts x P as ps σ σ2 ws used} :
      PartsOk K D false S qs rps Ts ts →
      K.convTy S.logic [] (.tuple Ts) (K.substTy σ P) →
      ArgsOk S as ps (σ.bind x (K.tuple (.tuple Ts) ts)) S2 σ2 ws used →
      ArgsOk S (.shrs qs :: as) ((x, .shr, P) :: ps) σ S2 σ2 ws (rps.map (·, .shr) ++ used)
  /-- Each part is written as a `&mut` argument; after the call part `i`
  holds component `i` of the tuple's fresh content. -/
  | muts {S S2 qs rps Ts ts x P v as ps σ σ2 ws used} :
      PartsOk K D true S qs rps Ts ts →
      K.convTy S.logic [] (.tuple Ts) (K.substTy σ P) → S.fresh v →
      ArgsOk (S.addLogic [(v, K.snap (.tuple Ts))]) as ps
        ((σ.bind x (K.tuple (.tuple Ts) ts)).bind (finalName x) (K.var v)) S2 σ2 ws used →
      ArgsOk S (.muts qs :: as) ((x, .mut, P) :: ps) σ S2 σ2
        (rps.mapIdx (fun i rp => (rp, K.part (K.var v) (.field (toString i)))) ++ ws)
        (rps.map (·, .mut) ++ used)

/-- The logical arguments of a call against its `needs` block
(`core.check.call`).
A proof is checked by the kernel against the declared type with earlier
parameters replaced. A permission is not checked by the kernel: its type
must equal the declared one given the proofs in scope. A variable passed by
value leaves `L`. One passed by `&` is unchanged. One passed by `&mut` gets a
fresh snapshot, bound to `final x`, and the type the signature gives back
(RFC 0023, E6). A permission in a whole place is borrowed where it is.
`erased` is true for a call of an erased function, which never takes a
pinned permission in any mode; another call may borrow one
(`core.check.enter.pinned`). No argument is used against a hold in force. -/
inductive LArgsOk (erased : Bool) : State Tm LT → Inst Tm LT → List (LArg Tm LT) →
    List (NeedsParam LT) → State Tm LT → Inst Tm LT → List (RPlace Tm × Tm) →
    List (RPlace Tm × Mode) → List (String × Mode) → Prop
  | nil {S σ} : LArgsOk erased S σ [] [] S σ [] [] []
  | term {S S2 σ σ2 t q as qs ws used pu} :
      q.perm = false → K.hasType S.logic t (K.subst σ q.ty) →
      LArgsOk erased S (σ.bind q.name t) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.term t :: as) (q :: qs) S2 σ2 ws used pu
  | permVal {S S2 σ σ2 k pv q as qs ws used pu} :
      q.perm = true → q.mode = .val → S.perms.lookup k = some pv → pv.lent = none →
      K.conv S.logic [] pv.ty (K.subst σ q.ty) → ¬ S.pinned k → ¬ S.permHeld k false →
      LArgsOk erased (S.removePerm k) (σ.bind q.name pv.snap) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.perm k .val :: as) (q :: qs) S2 σ2 ws used ((k, .val) :: pu)
  | permShr {S S2 σ σ2 k pv q as qs ws used pu} :
      q.perm = true → q.mode = .shr → S.perms.lookup k = some pv →
      K.conv S.logic [] pv.ty (K.subst σ q.ty) → (erased = true → ¬ S.pinned k) →
      ¬ S.permHeld k true →
      LArgsOk erased S (σ.bind q.name pv.snap) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.perm k .shr :: as) (q :: qs) S2 σ2 ws used ((k, .shr) :: pu)
  | permMut {S S2 σ σ2 k pv v q as qs ws used pu} :
      q.perm = true → q.mode = .mut → S.perms.lookup k = some pv → pv.lent ≠ some false →
      K.conv S.logic [] pv.ty (K.subst σ q.ty) → (erased = true → ¬ S.pinned k) →
      ¬ S.permHeld k false → S.fresh v →
      LArgsOk erased
        ((S.setPerm k { pv with ty := (q.after.map (K.subst σ)).getD pv.ty, snap := K.var v }).addLogic
          [(v, K.permSnap ((q.after.map (K.subst σ)).getD pv.ty))])
        ((σ.bind q.name pv.snap).bind (finalName q.name) (K.var v)) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.perm k .mut :: as) (q :: qs) S2 σ2 ws used ((k, .mut) :: pu)
  /-- Lending a permission field does not open the record or introduce an owned
  name. Charge the use against the entire parent in `PermsApart`. -/
  | recordFieldShr {S S2 σ σ2 k f pv A t q as qs ws used pu} :
      q.perm = true → q.mode = .shr → S.perms.lookup k = some pv →
      K.borrowedField pv.ty pv.snap f = some (A, t) → K.conv S.logic [] A (K.subst σ q.ty) →
      (erased = true → ¬ S.pinned k) → ¬ S.permHeld k true →
      LArgsOk erased S (σ.bind q.name t) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.place (.field (.loc k) f) false :: as) (q :: qs)
        S2 σ2 ws used ((k, .shr) :: pu)
  | placeShr {S S2 σ σ2 p rp A t q as qs ws used pu} :
      q.perm = true → q.mode = .shr → PlaceOk K D S p rp (.logical A) (.whole t) →
      S.canRead K rp → K.conv S.logic [] A (K.subst σ q.ty) →
      LArgsOk erased S (σ.bind q.name t) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.place p false :: as) (q :: qs) S2 σ2 ws ((rp, .shr) :: used) pu
  | placeMut {S S2 σ σ2 p rp A t v q as qs ws used pu} :
      q.perm = true → q.mode = .mut → PlaceOk K D S p rp (.logical A) (.whole t) →
      S.canWrite K rp → K.conv S.logic [] A (K.subst σ q.ty) → S.fresh v →
      LArgsOk erased (S.addLogic [(v, K.permSnap A)])
        ((σ.bind q.name t).bind (finalName q.name) (K.var v)) as qs S2 σ2 ws used pu →
      LArgsOk erased S σ (.place p true :: as) (q :: qs) S2 σ2 ((rp, K.var v) :: ws)
        ((rp, .mut) :: used) pu

/-- Two uses of one permission variable in one call are both `&`. -/
def PermsApart (uses : List (String × Mode)) : Prop :=
  uses.Pairwise fun a b => a.1 = b.1 → a.2 = .shr ∧ b.2 = .shr

/-- The names `xs` are bound to the entries of a `gives` block, each fresh,
with parameters replaced (`core.check.call`). A
permission enters `L` as a permission whose snapshot is a fresh variable of
its own name; a logical value enters as a variable. A later entry may
mention an earlier one. -/
inductive GivesOk : State Tm LT → Inst Tm LT → List String → List (String × LT) →
    State Tm LT → Inst Tm LT → Prop
  | nil {S σ} : GivesOk S σ [] [] S σ
  | pure {S S' σ σ' x xs w A gs} :
      K.isPerm A = false → S.fresh x →
      GivesOk (S.addLogic [(x, K.subst σ A)]) (σ.bind w (K.var x)) xs gs S' σ' →
      GivesOk S σ (x :: xs) ((w, A) :: gs) S' σ'
  | perm {S S' σ σ' x xs w A gs} :
      K.isPerm A = true → S.fresh x →
      GivesOk
        { S with
          logic := S.logic ++ [(x, K.permSnap (K.subst σ A))]
          perms := S.perms ++ [(x, { ty := K.subst σ A, snap := K.var x })] }
        (σ.bind w (K.var x)) xs gs S' σ' →
      GivesOk S σ (x :: xs) ((w, A) :: gs) S' σ'

/-- The arguments of a call of `f` against its signature
(`core.check.call`, `core.check.trait`, `core.check.apart`): the generic
arguments, the runtime arguments, the `needs` arguments, and the proofs that
the places used are apart. It gives the signature, the substitution, the
writes to do when the call returns, and what the call used. -/
inductive Passes : State Tm LT → Target Tm LT → List (Arg Tm LT) → List (LArg Tm LT) →
    List Tm → FnSig Tm LT → Inst Tm LT → State Tm LT → List (RPlace Tm × Tm) →
    List (RPlace Tm × Mode) → List (String × Mode) → Prop
  | intro {S S1 S2 f args largs us fs0 fs σ0 σ1 σ2 ws lws used lused pu} :
      D.sig f.callee = some fs0 → fs = D.settle fs0 f.types →
      Instantiates K D S.logic fs.typeParams fs.generic f σ0 →
      ClosedArgs K S fs f →
      (∀ e ∈ fs.needs.zip largs, e.1.name ∈ fs.closed → ∀ t, e.2 = .term t → TmClosed K S t) →
      (fs.intrinsic = some .drop → ∀ T ∈ f.types, D.droppable T) →
      ArgsOk K D S args fs.params σ0 S1 σ1 ws used →
      LArgsOk K D fs.erased S1 σ1 largs fs.needs S2 σ2 lws lused pu →
      ApartAll K S.logic (used ++ lused) us → PermsApart pu →
      Passes S f args largs us fs σ2 S2 (ws ++ lws) (used ++ lused) pu

/-- Uses participate in the call's overlap check. Only the borrowed
arguments, including each part of a tuple, stay held by the result
(core.check.accessor). A copied value is read at the call. Its source
is not one of the roots of a returned place (fn.accessor.origin).
The remaining uses come from logical place arguments. -/
def heldArguments : List (Arg Tm LT) → List (RPlace Tm × Mode) → List (RPlace Tm × Mode)
  | [], used => used.filter (·.2 ≠ .val)
  | .val (.copy _) :: args, used
  | .val (.move _) :: args, used => heldArguments args used.tail
  | .val _ :: args, used => heldArguments args used
  | .shr _ :: args, used
  | .mut _ :: args, used => used.take 1 ++ heldArguments args used.tail
  | .shrs ps :: args, used
  | .muts ps :: args, used =>
    used.take ps.length ++ heldArguments args (used.drop ps.length)

/-- The arguments of a `jump`, `continue`, `break` or `return` against
logical parameters: terms checked by the kernel, permissions passed by value
and never pinned (`core.check.join`, `core.check.return`,
`core.check.enter.pinned`). -/
inductive JumpArgsOk : State Tm LT → Inst Tm LT → List (LArg Tm LT) → List (String × LT) →
    State Tm LT → Prop
  | nil {S σ} : JumpArgsOk S σ [] [] S
  | term {S S2 σ t y A as ps} :
      K.isPerm A = false → K.hasType S.logic t (K.subst σ A) →
      JumpArgsOk S (σ.bind y t) as ps S2 →
      JumpArgsOk S σ (.term t :: as) ((y, A) :: ps) S2
  | perm {S S2 σ k pv y A as ps} :
      K.isPerm A = true → S.perms.lookup k = some pv → pv.lent = none →
      K.conv S.logic [] pv.ty (K.subst σ A) → ¬ S.pinned k → ¬ S.permHeld k false →
      JumpArgsOk (S.removePerm k) (σ.bind y pv.snap) as ps S2 →
      JumpArgsOk S σ (.perm k .val :: as) ((y, A) :: ps) S2

/-- Each listed local is whole; its content variable is bound to its
content. -/
inductive ListedWhole : State Tm LT → List (String × String) → Inst Tm LT → Inst Tm LT → Prop
  | nil {S σ} : ListedWhole S [] σ σ
  | cons {S x v l t rest σ σ'} :
      S.lookup x = some l → l.content = .whole t → ListedWhole S rest (σ.bind v t) σ' →
      ListedWhole S ((x, v) :: rest) σ σ'

/-- No linear permission of the function's own is left in `L`
(`core.check.return`). A permission a parameter lends stays. -/
def NoLinear (S : State Tm LT) : Prop :=
  ∀ e ∈ S.perms, e.2.lent = none → K.isLinear e.2.ty = false

/-- The permission variables the `needs` block lends. -/
def lentPerms (S : State Tm LT) : List (String × PermVar Tm LT) :=
  S.perms.filter fun e => e.2.lent.isSome

/-- The locals a join point does not list, with each one that merges as
unavailable taken as moved-out. -/
def unlisted (listed : List (String × String)) (unavailable : List String) (S : State Tm LT) :
    List (String × Local Tm LT) :=
  (S.locals.filter fun e => e.1 ∉ listed.map Prod.fst).map fun e =>
    if e.1 ∈ unavailable then (e.1, { e.2 with content := .moved }) else e

/-- Leaving to a join point: the listed places are whole, each shaped
local has its shape, the arguments check, no linear permission is left
behind, and every other place, every hold and every lent permission are as
at the join statement (`core.check.join`, `core.check.hold.exit`). -/
def Arrives (S : State Tm LT) (sig : JoinSig Tm LT) (args : List (LArg Tm LT)) : Prop :=
  ∃ σ S2, ListedWhole S sig.listed {} σ ∧ JumpArgsOk K S σ args sig.params S2 ∧ NoLinear K S2 ∧
    unlisted sig.listed (sig.unavailable ++ sig.shaped.map Prod.fst) S =
      unlisted sig.listed (sig.unavailable ++ sig.shaped.map Prod.fst) sig.base ∧
    (∀ x ∈ sig.moved, ∃ l, S.lookup x = some l ∧ l.content = .moved) ∧
    (∀ e ∈ sig.shaped, ∃ l, S.lookup e.1 = some l ∧ l.content.sameShape e.2 = true) ∧
    S.holds = sig.base.holds ∧ lentPerms S2 = lentPerms sig.base

/-- A local that may merge as unavailable: owned, plain and unborrowed
(`core.check.join`, `values.open.join`). -/
def Mergeable (S : State Tm LT) (x : String) : Prop :=
  ∃ l, S.lookup x = some l ∧ l.access = .owned ∧ D.plain l.ty ∧ ∀ e ∈ S.held, e.1.root ≠ .loc x

/-- `entered` is the state at the start of a join point's body or after a
loop: the listed places whole at fresh variables, the unavailable locals
moved-out, each shaped local in its shape with its whole components at
fresh variables, and `L` what was known at the statement with the
variables and the parameters. -/
def Enters (base : State Tm LT) (listed : List (String × String)) (params : List (String × LT))
    (unavailable moved : List String) (shaped : List (String × Content Tm LT))
    (entered : State Tm LT) : Prop :=
  ∃ typed shapeVars : List (String × LT),
    (listed.map Prod.snd ++ shapeVars.map Prod.fst ++ params.map Prod.fst).Nodup ∧
    (∀ v ∈ listed.map Prod.snd ++ shapeVars.map Prod.fst ++ params.map Prod.fst, base.fresh v) ∧
    Forall₂ (fun (xv : String × String) (vA : String × LT) =>
      vA.1 = xv.2 ∧ ∃ l, base.lookup xv.1 = some l ∧ vA.2 = K.snap l.ty) listed typed ∧
    (∀ x ∈ unavailable, (Mergeable D base x ∨ x ∈ moved) ∧ x ∉ listed.map Prod.fst) ∧
    (∀ e ∈ shaped, e.2.partlyMoved = true ∧ e.1 ∉ listed.map Prod.fst ∧ e.1 ∉ unavailable ∧
      (base.lookup e.1).isSome) ∧
    Forall₂ (fun (tT : Tm × CTy Tm LT) (vA : String × LT) => tT.1 = K.var vA.1 ∧ vA.2 = K.snap tT.2)
      (shaped.flatMap fun e => e.2.wholeLeaves .bool) shapeVars ∧
    entered =
      { locals := base.locals.map (fun e =>
          match listed.lookup e.1 with
          | some v => (e.1, { e.2 with content := .whole (K.var v) })
          | none =>
            match shaped.lookup e.1 with
            | some c => (e.1, { e.2 with content := c })
            | none => if e.1 ∈ unavailable then (e.1, { e.2 with content := .moved }) else e)
        holds := base.holds
        logic := base.logic ++ typed ++ shapeVars ++
          params.map (fun q => (q.1, if K.isPerm q.2 then K.permSnap q.2 else q.2))
        perms := lentPerms base ++
          (params.filter fun q => K.isPerm q.2).map
            (fun q => (q.1, { ty := q.2, snap := K.var q.1 }))
        known := base.known.filter fun e =>
          match e.1.root with
          | .loc x => x ∉ listed.map Prod.fst ++ shaped.map Prod.fst
          | .stat _ => true
        payloads := base.payloads.filter fun e =>
          match e.1.root with
          | .loc x => x ∉ listed.map Prod.fst ++ shaped.map Prod.fst
          | .stat _ => true
        opened := base.opened
        openParams := base.openParams
        closedVars := base.closedVars }

/-! ## Trait values (chapter 25) -/

/-- A trait value type's body at the witnesses given
(`core.any.construct`): type binder `i` replaced by `Cs[i]`, logical binder
`j` by `ts[j]`, at every level of nesting. -/
def anyAt (Cs : List (CTy Tm LT)) (ts : List Tm) (body : CTy Tm LT) : CTy Tm LT :=
  let σ : Nat → Inst Tm LT := fun d => { terms := ts.mapIdx fun j t => (anyLogical d j, t) }
  body.instAny 0 Cs (fun d => K.substTm (σ d)) (fun d => K.subst (σ d))

/-- The bounds of a binder at the witnesses given. -/
def boundsAt (Cs : List (CTy Tm LT)) (ts : List Tm) (bs : List (String × List (CTy Tm LT))) :
    List (Bound Tm LT) :=
  bs.map fun b => { trait := b.1, args := b.2.map (anyAt K Cs ts) }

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
    (binders : List (List (String × List (CTy Tm LT)) × Bool)) (ls : List LT)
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

/-- The right-hand side of `p := r`: its type, its value, and the state it
leaves (`core.check.assign`). -/
inductive RValOk : State Tm LT → RVal Tm LT → CTy Tm LT → Tm → State Tm LT → Prop
  | use {S S1 o T t} : OperandOk K D S o T t S1 → RValOk S (.use o) T t S1
  /-- `core.check.call`, and `core.check.prim` for a primitive operation. A
  function implementing `Scope::enter` is called only by `enter`, and one
  implementing `Scope::exit` only by `exitCall`. Each place passed by
  `&mut` is a fresh variable, and so is the result's content, which for a
  primitive operation is defined as the value the logic states for it
  (`Logic.resultTy`). The function's logical results are bound first, and
  the result's type may name them (`core.check.call`). -/
  | call {S S2 S3 S3' S4 f args largs binds us fs σ σ1 σ' ws used pu R r} :
      Passes K D S f args largs us fs σ S2 ws used pu →
      fs.scopeEnter = false → fs.scopeExit = false → fs.ret = .owned R →
      WritesAll K D S2 ws S3 →
      GivesOk K S3 σ (binds.take fs.results) (fs.gives.take fs.results) S3' σ1 →
      S3'.fresh r →
      GivesOk K (S3'.addLogic [(r, K.resultTy fs σ1 R)]) (σ1.bind fs.result (K.var r))
        (binds.drop fs.results) (fs.gives.drop fs.results) S4 σ' →
      RValOk S (.call f args largs binds us) (K.substTy σ1 R) (K.var r)
        (S4.close (closedBinds fs.closed binds fs.gives))
  /-- `core.check.enter.pinned`: `exit` takes the pinned permission by value, with
  `&x` for the hold it is pinned to, and only the function the same
  implementation names for `exit`. -/
  | exitCall {S f fs x pin h pv R r} :
      D.sig f.callee = some fs → fs.scopeExit = true → fs.ret = .owned R →
      h ∈ S.holds → h.name = x → h.entered = true → h.pinned = some pin →
      h.exitFn = some f → S.perms.lookup pin = some pv → S.fresh r →
      RValOk S (.call f [.shr (.loc x)] [.perm pin .val] [] []) R (K.var r)
        { S with
          logic := S.logic ++ [(r, K.snap R)]
          perms := S.perms.filter (·.1 ≠ pin)
          holds := S.holds.map fun h' =>
            if h'.name = x then { h' with pinned := none, exited := true } else h' }
  /-- `core.check.call-pointer`: nothing is passed in a `needs` block and
  nothing is given; no two arguments overlap unless both are `&`. -/
  | callPtr {S S1 S2 S3 o args ms Ts R c σ ws used r} :
      OperandOk K D S o (.fnPtr ms Ts R) c S1 → ms.length = Ts.length →
      ArgsOk K D S1 args (pointerParams ms Ts) {} S2 σ ws used →
      ApartAll K S1.logic used [] → WritesAll K D S2 ws S3 → S3.fresh r →
      RValOk S (.callPtr o args) R (K.var r) (S3.addLogic [(r, K.snap R)])
  /-- A struct value. Its logical fields are pure terms: a struct that holds
  a permission is built in an open place (`core.check.construct`). -/
  | struct {S S1 ty fs rf lf Ts ts σ} :
      D.fieldsOf ty = some fs →
      (fs.filter fun e => !e.2.isLogical).map Prod.fst = rf.map Prod.fst →
      (fs.filter fun e => e.2.isLogical).map Prod.fst = lf.map Prod.fst →
      OperandsOk K D S (rf.map Prod.snd) Ts ts S1 →
      σ = ({ terms := (rf.map Prod.fst).zip ts ++ lf } : Inst Tm LT) →
      (∀ e ∈ (rf.map Prod.fst).zip Ts, ∀ U, fs.lookup e.1 = some U →
        K.convTy S.logic [] e.2 (K.substTy σ U)) →
      (∀ e ∈ lf, ∀ A, fs.lookup e.1 = some (.logical A) →
        K.isPerm A = false ∧ K.hasType S.logic e.2 (K.subst σ A)) →
      RValOk S (.struct ty rf lf) ty (K.struct ty ((rf.map Prod.fst).zip ts ++ lf)) S1
  | variant {S S1 ty vs v Us os lts Ts ts} :
      (D.variants ty = some vs ∨ D.union ty = some vs) → ty ≠ .bool → vs.lookup v = some Us →
      OperandsOk K D S os Ts ts S1 →
      Forall₂ (fun T U => K.convTy S.logic [] T U) Ts (Us.filter fun U => !U.isLogical) →
      Forall₂ (fun t U => ∃ A, U = .logical A ∧ K.isPerm A = false ∧ K.hasType S.logic t A)
        lts (Us.filter fun U => U.isLogical) →
      RValOk S (.variant ty v os lts) ty (K.variant ty v (mergePayload Us ts lts)) S1
  | tuple {S S1 os Ts ts} :
      OperandsOk K D S os Ts ts S1 → RValOk S (.tuple os) (.tuple Ts) (K.tuple (.tuple Ts) ts) S1
  | array {S S1 U os Ts ts} :
      OperandsOk K D S os Ts ts S1 → (∀ T ∈ Ts, K.convTy S.logic [] T U) →
      RValOk S (.array U os) (.array U (.lit os.length)) (K.array U ts) S1
  | partialEmpty {S T t} :
      D.partialEmpty T = some t → RValOk S (.partialEmpty T) T t S
  | partible {S S1 S2 S3 o T R t r h e full exact pr} :
      OperandOk K D S o T t S1 →
      (match pr with
       | none => D.partible R T (K.var r) t = some (full, exact)
       | some p => D.partible T R t (K.var r) = some (full, exact) ∧ K.hasType S1.logic p full) →
      S1.fresh r → S2 = S1.addLogic [(r, K.snap R)] →
      S2.fresh h → S3 = S2.addLogic [(h, full)] → S3.fresh e →
      RValOk S (.partible o R pr) R (K.var r) (S3.addLogic [(e, exact)])
  /-- One-to-one element conversion. The proof is checked before the
  result snapshot or any of its facts enter the context. -/
  | slotArray {S S1 S2 S3 o T R t r h e full exact pr} :
      OperandOk K D S o T t S1 →
      (match pr with
       | none => D.slotArray R T (K.var r) t = some (full, exact)
       | some p => D.slotArray T R t (K.var r) = some (full, exact) ∧ K.hasType S1.logic p full) →
      S1.fresh r → S2 = S1.addLogic [(r, K.snap R)] →
      S2.fresh h → S3 = S2.addLogic [(h, full)] → S3.fresh e →
      RValOk S (.slotArray o R pr) R (K.var r) (S3.addLogic [(e, exact)])
  /-- `[o; n]`: more than one copy needs a `Copy` operand, and no copy at
  all would lose a value that is not. A payload-free construction
  can be reproduced independently, even at length zero. -/
  | repeated {S S1 o T t n} :
      OperandOk K D S o T t S1 → D.validLength n →
      (D.copy T ∨ n = .lit 1 ∨ D.emptyConstruction T t) →
      RValOk S (.repeated o n) (.array T n) (K.repeated T t (K.lenOf n)) S1
  /-- `core.check.len`. -/
  | constLen {S n} : D.validLength n →
      RValOk S (.constLen n) (.int D.usize false true) (K.lengthValue n) S
  | arrayLen {S p rp U n t} :
      PlaceOk K D S p rp (.array U n) (.whole t) → D.validLength n → S.canRead K rp →
      RValOk S (.len p) (.int D.usize false true) (K.lengthValue n) S
  | len {S p rp T t} :
      PlaceOk K D S p rp T (.whole t) → T.unsized = true → S.canRead K rp →
      RValOk S (.len p) (.int D.usize false true) (K.len T t) S
  /-- `core.check.replace`: `o` first, then the whole place it replaces;
  the old content is the value, and nothing is dropped. -/
  | replace {S S1 S2 p rp o T U t t0} :
      OperandOk K D S o U t S1 → PlaceOk K D S1 p rp T (.whole t0) →
      T.unsized = false → T.isLogical = false → S1.canWrite K rp →
      K.convTy S1.logic [] U T → Writes K D S1 rp (.whole t) S2 →
      RValOk S (.replace p o) T t0 S2
  /-- `core.any.construct`, `core.any.witness`: the operand has the body's
  type at the witnesses; each type witness meets its binder's bounds (an
  opened name only by the traits of the bound it was opened with and their
  supertraits, which is what `D` answers for it) and is `Discard` unless
  the binder is `?Discard`; each logical witness has its binder's type; the
  witnesses hide no open name the type does not mention. The result has a
  fresh content. -/
  | anyMk {S S1 T binders ls body Cs ts o U u x} :
      T = .any binders ls body → D.anyType T → Cs.length = binders.length → ts.length = ls.length →
      OperandOk K D S o U u S1 → K.convTy S.logic [] U (anyAt K Cs ts body) →
      (∀ e ∈ binders.zip Cs, ∀ b ∈ boundsAt K Cs ts e.1.1, D.implements e.2 b) →
      (∀ e ∈ binders.zip Cs, e.1.2 = false → D.linear e.2 = false) →
      (∀ e ∈ ls.zip ts,
        K.hasType S.logic e.2 (K.subst { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) } e.1)) →
      (∀ C ∈ Cs, TypeWitnessOk K S T C) → (∀ t ∈ ts, LogicWitnessOk K S t) →
      S1.fresh x →
      RValOk S (.anyMk T Cs ts o) T (K.var x) (S1.addLogic [(x, K.snap T)])

/-! ## Holds -/

/-- The contents of the places a hold's name yields, all whole
(`core.check.release`). -/
inductive YieldedWhole : Content Tm LT → List Tm → Prop
  | one {t} : YieldedWhole (.whole t) [t]
  | many {fs ob ts} : Forall₂ (fun (e : String × CTy Tm LT × Content Tm LT) t =>
      e.2.2 = .whole t) fs ts → YieldedWhole (.opened fs ob) ts

/-- The hold `x` may end: no hold derived from it is in force, and a
permission pinned to it has gone to `exit` (`core.check.release`). -/
def Free (S : State Tm LT) (x : String) (h : Hold Tm LT) : Prop :=
  (∀ e ∈ S.held, e.1.root ≠ .loc x) ∧ (h.entered = true → h.exited = true)

def State.dropHold (S : State Tm LT) (x : String) : State Tm LT :=
  { S with locals := S.locals.filter (·.1 ≠ x), holds := S.holds.filter (·.name ≠ x) }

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
  | view {S S1 S2 S3 x h rp l t A r u e full exact} :
      h ∈ S.holds → h.name = x → h.kind = .view A → h.held = [(rp, .mut)] → Free S x h →
      S.lookup x = some l → l.content = .whole t →
      D.slotView A l.ty (K.var r) t = some (full, exact) →
      S.fresh r → S1 = S.addLogic [(r, K.snap A)] →
      S1.fresh u → S2 = S1.addLogic [(u, full)] → S2.fresh e →
      Writes K D ((S2.addLogic [(e, exact)]).dropHold x) rp (.whole (K.var r)) S3 →
      Releases S x [] S3
  | accessor {S S1 S2 x h l σ σ' finals ws res ts zs} :
      h ∈ S.holds → h.name = x → h.kind = .accessor σ finals ws res → Free S x h →
      S.lookup x = some l → YieldedWhole l.content ts →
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
  | .elem p o _ => p.noStatic && o.noStatic
  | .range p lo hi _ => p.noStatic && lo.noStatic && hi.noStatic
  | .payload p _ => p.noStatic
  | .anyPayload p => p.noStatic
/-- The operand names no static and takes no function's address. -/
def Operand.noStatic : Operand Tm LT → Bool
  | .copy p | .move p => p.noStatic
  | .const _ => true
  | .fnAddr .. => false
end

def Arg.noStatic : Arg Tm LT → Bool
  | .val o => o.noStatic
  | .shr p | .mut p => p.noStatic
  | .shrs ps | .muts ps => ps.all (·.noStatic)

def LArg.noStatic : LArg Tm LT → Bool
  | .place p _ => p.noStatic
  | _ => true

/-- A right-hand side an erased body may have: no static, no function
address, no call through a pointer, and a call only of an erased function
(`fn.erase.body`). -/
inductive ErasedRVal : RVal Tm LT → Prop
  | use {o} : o.noStatic = true → ErasedRVal (.use o)
  | call {f args largs xs us fs} :
      D.sig f.callee = some fs → fs.erased = true →
      (∀ a ∈ args, a.noStatic = true) → (∀ a ∈ largs, a.noStatic = true) →
      ErasedRVal (.call f args largs xs us)
  | struct {T fs ts} : (∀ e ∈ fs, e.2.noStatic = true) → ErasedRVal (.struct T fs ts)
  | variant {T v os ts} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.variant T v os ts)
  | tuple {os} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.tuple os)
  | array {T os} : (∀ o ∈ os, o.noStatic = true) → ErasedRVal (.array T os)
  | partialEmpty {T} : ErasedRVal (.partialEmpty T)
  | partible {o R pr} : o.noStatic = true → ErasedRVal (.partible o R pr)
  | slotArray {o R pr} : o.noStatic = true → ErasedRVal (.slotArray o R pr)
  | repeated {o n} : o.noStatic = true → ErasedRVal (.repeated o n)
  | constLen {n} : ErasedRVal (.constLen n)
  | len {p} : p.noStatic = true → ErasedRVal (.len p)
  | replace {p o} : p.noStatic = true → o.noStatic = true → ErasedRVal (.replace p o)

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
  | take {k p s} : p.noStatic = true → ErasedBody s → ErasedBody (.take k p s)
  | put {p k s} : p.noStatic = true → ErasedBody s → ErasedBody (.put p k s)
  | unpack {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.unpack p s)
  | destruct {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.destruct p s)
  | repack {p lf s} : p.noStatic = true → ErasedBody s → ErasedBody (.repack p lf s)
  | pack {p ts s} : p.noStatic = true → ErasedBody s → ErasedBody (.pack p ts s)
  | case {o h arms} : o.noStatic = true → (∀ a ∈ arms, ErasedBody a.2.2) →
      ErasedBody (.case o h arms)
  | casePlace {e p h arms} : p.noStatic = true → (∀ a ∈ arms, ErasedBody a.2) →
      ErasedBody (.casePlace e p h arms)
  | select {p v t s} : p.noStatic = true → ErasedBody s → ErasedBody (.select p v t s)
  | selectVal {o v t h xs s} : o.noStatic = true → ErasedBody s →
      ErasedBody (.selectVal o v t h xs s)
  | join {j l ps b s} : ErasedBody b → ErasedBody s → ErasedBody (.join j l ps b s)
  | jump {j as} : (∀ a ∈ as, a.noStatic = true) → ErasedBody (.jump j as)
  | ret {o gs} : o.noStatic = true → (∀ a ∈ gs, a.noStatic = true) → ErasedBody (.ret o gs)
  | endE {x s} : ErasedBody s → ErasedBody (.endE x s)
  | clear {p s} : p.noStatic = true → ErasedBody s → ErasedBody (.clear p s)
  | hold {x e p us s} : p.noStatic = true → ErasedBody s → ErasedBody (.hold x e p us s)
  | view {x e p T h us s} : p.noStatic = true → ErasedBody s → ErasedBody (.view x e p T h us s)
  | release {x zs s} : ErasedBody s → ErasedBody (.release x zs s)

/-- The signature of an erased function (`fn.erase.signature`): runtime
parameters erasable, the result `()` or erasable and never `!`, a root
only by `&`. -/
def ErasedSig (fs : FnSig Tm LT) : Prop :=
  (∀ q ∈ fs.params, D.erasable q.2.2) ∧
  (∃ R, fs.ret = .owned R ∧ D.erasable R) ∧
  (∀ q ∈ fs.needs, q.perm = true → D.root q.ty → q.mode = .shr) ∧
  (∀ g ∈ fs.gives, ¬ D.root g.2) ∧
  fs.cAbi = false ∧ fs.scopeEnter = false ∧ fs.scopeExit = false ∧ fs.dropDef = false

/-- The functions a body calls by name. -/
partial def Stmt.callees : Stmt Tm LT → List (Callee Tm LT)
  | .var _ _ s | .letE _ _ _ s | .take _ _ s | .put _ _ s | .unpack _ s | .destruct _ s
  | .repack _ _ s | .pack _ _ s | .select _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s
  | .hold _ _ _ _ s | .view _ _ _ _ _ _ s | .release _ _ s =>
    s.callees
  | .assign _ (.call f ..) s => f.callee :: s.callees
  | .assign _ _ s => s.callees
  | .holdCall _ f _ _ _ _ s => f.callee :: s.callees
  | .enter _ f _ _ _ s => f.callee :: s.callees
  | .case _ _ arms => arms.flatMap fun a => a.2.2.callees
  | .casePlace _ _ _ arms => arms.flatMap fun a => a.2.callees
  | .join _ _ _ b s => b.callees ++ s.callees
  | .loop _ _ _ _ _ _ b s => b.callees ++ s.callees
  | .openAny _ _ _ _ b | .anyHold _ _ _ _ _ b => b.callees
  | _ => []

/-- The names a body's `open`s bind, as type parameters with the bounds of
their binders and `?Discard` as their binders have it: what a function's
declarations answer for as for its own type parameters (`Decls`,
`core.any.open`). -/
partial def Stmt.openedScope : Stmt Tm LT → List (TyParam Tm LT)
  | .var _ _ s | .letE _ _ _ s | .take _ _ s | .put _ _ s | .unpack _ s | .destruct _ s
  | .repack _ _ s | .pack _ _ s | .select _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s
  | .hold _ _ _ _ s | .view _ _ _ _ _ _ s | .release _ _ s | .assign _ _ s | .holdCall _ _ _ _ _ _ s | .enter _ _ _ _ _ s => s.openedScope
  | .case _ _ arms => arms.flatMap fun a => a.2.2.openedScope
  | .casePlace _ _ _ arms => arms.flatMap fun a => a.2.openedScope
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s => b.openedScope ++ s.openedScope
  | .openAny _ (.any bs _ _) names lnames b =>
    (names.zip bs).map (fun e =>
      { name := e.1
        bounds := boundsAt K (names.map CTy.param) (lnames.map K.var) e.2.1
        maybeLinear := e.2.2 }) ++ b.openedScope
  | .openAny _ _ _ _ b | .anyHold _ _ _ _ _ b => b.openedScope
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
      (∀ e ∈ h.perms, ∃ q ∈ sig.needs, q.name = e.1 ∧ q.perm = true ∧ q.mode ≠ .val ∧
        (e.2 = .mut → q.mode = .mut)) →
      Rooted S rp ex (x :: hs)
inductive RootedAll : State Tm LT → List (RPlace Tm × Mode) → List String → Prop
  | nil {S} : RootedAll S [] []
  | cons {S e rest hs1 hs2} : Rooted S e.1 (decide (e.2 = .mut)) hs1 → RootedAll S rest hs2 →
      RootedAll S (e :: rest) (hs1 ++ hs2)
end

/-- The places `return places` yields against the declared components: each
is whole, of the declared type, and rooted for its mode. A place in the
payload of an open trait value has a type that mentions no opened name, and
is yielded by `&mut` only when the open has `&mut` access
(`core.any.exit`). -/
inductive Yields : State Tm LT → List (Place Tm LT) → List (Bool × CTy Tm LT) → List Tm →
    List (RPlace Tm × Bool) → List String → Prop
  | nil {S} : Yields S [] [] [] [] []
  | cons {S p rp T U t ex ps cs ts rps hs1 hs} :
      PlaceOk K D S p rp T (.whole t) → K.convTy S.logic [] T U → Rooted sig S rp ex hs1 →
      (∀ a ∈ S.opened, ¬ tyMentions K T a.1) →
      (ex = true → ∀ x l, rp.root = .loc x → S.lookup x = some l →
        l.content.sharedOpenOn rp.path = false) →
      Yields S ps cs ts rps hs →
      Yields S (p :: ps) ((ex, U) :: cs) (t :: ts) ((rp, ex) :: rps) (hs1 ++ hs)

/-! ## Statements -/

/-- `core.check.end`, `core.check.return`, `core.check.drop-def`: the
content may be discarded with no action. It is moved-out, or of a plain
type, or open with its enclosing obligation consumed and every field so. -/
inductive Discardable (L : List (String × LT)) : CTy Tm LT → Content Tm LT → Prop
  | partialEmpty {I N ts is t} :
      D.emptyConstruction (.assoc I N ts is) t →
      Discardable L (.assoc I N ts is) (.whole t)
  | emptyArray {T n t} : (D.emptyConstruction (.array T n) t ∨ D.emptyArray L (.array T n) t) →
      Discardable L (.array T n) (.whole t)
  | plain {T c} : D.plain T → Discardable L T c
  | moved {T} : Discardable L T .moved
  /-- `core.any.exit`: with owned access, an open trait value whose payload
  is moved out is moved-out. -/
  | anyGone {T t U} : Discardable L T (.anyOpen .val t U .moved)
  | opened {T fs} : (∀ e ∈ fs, Discardable L e.2.1 e.2.2) → Discardable L T (.opened fs false)

/-- The parameters that must be whole at a return, each with the name of
its final content. The `self` of a `Drop` implementation's `drop` is not
one of them (`core.check.drop-def`). -/
def mutParams : List (String × String) :=
  (if sig.dropDef then sig.params.drop 1 else sig.params).filterMap fun q =>
    if q.2.1 = .mut then some (q.1, finalName q.1) else none

/-- `final k` for each permission the `needs` block lends by `&mut`. -/
def permFinals (S : State Tm LT) : List (String × Tm) :=
  S.perms.filterMap fun e => if e.2.lent = some true then some (finalName e.1, e.2.snap) else none

/-- `core.check.drop-def`: at a return of `drop`, `self` is whole or open,
and a field still whole is one elaboration can drop. -/
def DropSelf (S : State Tm LT) : Prop :=
  sig.dropDef = true → ∃ x m T l, sig.params.head? = some (x, m, T) ∧ S.lookup x = some l ∧
    ((∃ t, l.content = .whole t) ∨
      ∃ fs ob, l.content = .opened fs ob ∧
        ∀ e ∈ fs, e.2.2 = .moved ∨ ((∃ t, e.2.2 = .whole t) ∧ (D.plain e.2.1 ∨ D.droppable e.2.1)))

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

/-- The permission fields of a payload, each a permission variable named by
its payload name, whose snapshot is that name's logical value (RFC 0034). -/
def armPerms (h : String) (Us : List (CTy Tm LT)) : List (String × PermVar Tm LT) :=
  ((payloadNames h Us.length).zip Us).filterMap fun e =>
    match e.2 with
    | .logical A => if K.isPerm A then some (e.1, { ty := A, snap := K.var e.1 }) else none
    | _ => none

/-- The state an arm of a `case` by value starts in (`core.check.case`). The
operand is moved only in an arm written with a binder list, even an empty
one (RFC 0034); the runtime fields are new locals whose contents are the
payload's names, and the permission fields enter `L`. -/
def armState (S S1 : State Tm LT) (T : CTy Tm LT) (t : Tm) (h v : String)
    (binds : Option (List String)) (Us : List (CTy Tm LT)) : State Tm LT :=
  match binds with
  | none => S.addLogic (armFacts K T t h v Us)
  | some binds =>
    let runtime := ((payloadNames h Us.length).zip Us).filter fun e => !e.2.isLogical
    { S1 with
      locals := S1.locals ++ (binds.zip runtime).map fun e =>
        (e.1, { ty := e.2.2, content := .whole (K.var e.2.1) })
      logic := S1.logic ++ armFacts K T t h v Us
      perms := S1.perms ++ armPerms K h Us }

/-- When restoring a permission field, its logical indices can
refer to a definition of the value in another field. Compare the
permission in the same context as a transfer at a call. -/
def FieldMatches (S : State Tm LT) (proofs : List Tm) (A B : CTy Tm LT) : Prop :=
  K.convTy S.logic proofs A B ∨
  ∃ X Y, A = .logical X ∧ B = .logical Y ∧ K.isPerm X = true ∧ K.isPerm Y = true ∧
    K.conv S.logic [] X Y

/-- The judgement `D; J; G; L |- s : R` (chapter 13, "Checking
statements"); `R` is the current function's signature. -/
inductive Checks : Joins Tm LT → State Tm LT → Stmt Tm LT → Prop
  /-- `var x: T; s`; never of an unsized type (`core.ctx.unsized`). -/
  | var {J S x T s} :
      S.fresh x → T.unsized = false → D.validLayout T →
      Checks J (S.addLocal x { ty := T, content := .moved }) s →
      Checks J S (.var x T s)
  /-- `core.check.assign`: the place is moved-out, and assignment never
  drops. A place of permission type is never the target. -/
  | assign {J S S1 S2 p rp r T T' t s} :
      PlaceOk K D S p rp T .moved → S.canWrite K rp → T.isLogical = false →
      RValOk K D S r T' t S1 → K.convTy S1.logic [] T' T →
      Writes K D S1 rp (.whole t) S2 →
      Checks J S2 s →
      Checks J S (.assign p r s)
  /-- `let x := t`: a pure term, checked by the kernel; never a permission
  (`core.syntax.terms`). -/
  | letE {J S x A t s} :
      S.fresh x → K.isPerm A = false → K.hasType S.logic t A →
      Checks J (S.addLogic [(x, K.defined A t)]) s →
      Checks J S (.letE x A t s)
  /-- `core.check.take`: the snapshot of `k` is the place's content. -/
  | take {J S S1 k p rp A t s} :
      PlaceOk K D S p rp (.logical A) (.whole t) → K.isPerm A = true → S.canWrite K rp →
      S.fresh k → Writes K D S rp .moved S1 →
      Checks J { S1 with perms := S1.perms ++ [(k, { ty := A, snap := t })] } s →
      Checks J S (.take k p s)
  /-- `core.check.take` of a logical trait value (`core.any.held`): its
  type in `L` is the permission type of the place's trait value type. -/
  | takeAny {J S S1 k p rp T A t s} :
      PlaceOk K D S p rp T (.whole t) → K.anyLT T = some A → S.canWrite K rp →
      S.fresh k → Writes K D S rp .moved S1 →
      Checks J { S1 with perms := S1.perms ++ [(k, { ty := A, snap := t })] } s →
      Checks J S (.take k p s)
  /-- `core.check.put` of a logical trait value into a local of its type
  (`core.any.held`). -/
  | putAny {J S S1 p rp k pv T A s} :
      PlaceOk K D S p rp T .moved → rp.path = [] → K.anyLT T = some A →
      S.perms.lookup k = some pv → pv.lent = none → K.conv S.logic [] pv.ty A →
      ¬ S.pinned k → ¬ S.permHeld k false → S.canWrite K rp →
      Writes K D S rp (.whole pv.snap) S1 →
      Checks J (S1.removePerm k) s →
      Checks J S (.put p k s)
  /-- `core.any.construct` as a step (`core.any.held`): the variable `k` of
  `L`, of the body's type at the witnesses, becomes a logical trait value
  `x` of `L`, a fresh variable about which nothing is known. -/
  | anyHold {J S x T binders ls B B' Cs ts k pv A s} :
      T = .any binders ls (.logical B) → D.anyType T → K.anyLT T = some A →
      Cs.length = binders.length → ts.length = ls.length →
      S.perms.lookup k = some pv → pv.lent = none → ¬ S.pinned k → ¬ S.permHeld k false →
      anyAt K Cs ts (.logical B) = .logical B' → K.conv S.logic [] pv.ty B' →
      (∀ e ∈ binders.zip Cs, ∀ b ∈ boundsAt K Cs ts e.1.1, D.implements e.2 b) →
      (∀ e ∈ binders.zip Cs, e.1.2 = false → D.linear e.2 = false) →
      (∀ e ∈ ls.zip ts,
        K.hasType S.logic e.2 (K.subst { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) } e.1)) →
      (∀ C ∈ Cs, TypeWitnessOk K S T C) → (∀ t ∈ ts, LogicWitnessOk K S t) →
      S.fresh x →
      Checks J
        { S.removePerm k with
          logic := (S.removePerm k).logic ++ [(x, K.permSnap A)]
          perms := (S.removePerm k).perms ++ [(x, { ty := A, snap := K.var x })] } s →
      Checks J S (.anyHold x T Cs ts k s)
  /-- `core.check.put` into a permission local: its declared type equals the
  permission's. Never a pinned permission (`core.check.enter.pinned`). -/
  | put {J S S1 p rp k pv A s} :
      PlaceOk K D S p rp (.logical A) .moved → rp.path = [] →
      S.perms.lookup k = some pv → pv.lent = none → K.conv S.logic [] pv.ty A →
      ¬ S.pinned k → ¬ S.permHeld k false → S.canWrite K rp →
      Writes K D S rp (.whole pv.snap) S1 →
      Checks J (S1.removePerm k) s →
      Checks J S (.put p k s)
  /-- `core.check.put` into a field of an open struct: the field records the
  type of the permission put there, which `pack` checks. -/
  | putField {J S S1 p rp T fs ob f U k pv s} :
      PlaceOk K D S p rp T (.opened fs ob) → fs.lookup f = some (U, .moved) →
      U.isLogical = true →
      S.perms.lookup k = some pv → pv.lent = none →
      ¬ S.pinned k → ¬ S.permHeld k false → S.canWrite K rp →
      Writes K D S rp
        (.opened (fs.map fun e => if e.1 = f then (f, .logical pv.ty, .whole pv.snap) else e) ob)
        S1 →
      Checks J (S1.removePerm k) s →
      Checks J S (.put (.field p f) k s)
  /-- `core.check.unpack`: each field is whole at the struct's value, and its
  type has each sibling replaced by the sibling's value at the opening. The
  enclosing `!Discard` obligation, if the type is declared so, stays. -/
  | unpack {J S S1 p rp T t fs s} :
      PlaceOk K D S p rp T (.whole t) → D.fieldsOf T = some fs → S.canWrite K rp →
      Writes K D S rp
        (.opened (fs.map fun e =>
          (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) (D.linear T)) S1 →
      Checks J S1 s →
      Checks J S (.unpack p s)
  /-- `core.check.unpack`, `core.check.construct`: an uninitialized struct
  destination is opened with every field moved-out. It has no enclosing
  value to consume. -/
  | unpackNew {J S S1 p rp T fs s} :
      PlaceOk K D S p rp T .moved → D.fieldsOf T = some fs → S.canWrite K rp →
      Writes K D S rp (.opened (fs.map fun e => (e.1, e.2, .moved)) false) S1 →
      Checks J S1 s →
      Checks J S (.unpack p s)
  /-- `core.check.destruct`: a whole owned struct is opened and its
  enclosing obligation consumed. -/
  | destruct {J S S1 p rp T t fs s} :
      PlaceOk K D S p rp T (.whole t) → D.fieldsOf T = some fs → D.destructible T →
      S.owned rp → S.canWrite K rp →
      Writes K D S rp
        (.opened (fs.map fun e =>
          (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) false) S1 →
      Checks J S1 s →
      Checks J S (.destruct p s)
  /-- RFC 0075. Decompose the entire owned array at once. The
  components use decimal field names only while open. A normal element
  place still requires a whole array and cannot move out of it. -/
  | destructArray {J S S1 p rp E n t s} :
      PlaceOk K D S p rp (.array E (.lit n)) (.whole t) → n ≤ 1024 →
      S.owned rp → S.canWrite K rp →
      Writes K D S rp
        (.opened ((List.range n).map fun i =>
          (toString i, E, .whole (K.elem (.array E (.lit n)) t
            (K.lenOf (.lit i)) (K.literalBound i n)))) false) S1 →
      Checks J S1 s →
      Checks J S (.destruct p s)
  /-- A sequence of pure field assignments followed by pack. Only the
  proof fields named in lf change. Preserve every other field's actual
  type, including the indices of any permission. -/
  | repack {J S S1 p rp T cs ob fs ts lf σ s} :
      PlaceOk K D S p rp T (.opened cs ob) → D.fieldsOf T = some fs →
      cs.map Prod.fst = fs.map Prod.fst →
      (cs.filter (fun e => (lf.lookup e.1).isSome)).map Prod.fst = lf.map Prod.fst →
      Forall₂ (fun (c : String × CTy Tm LT × Content Tm LT) t => c.2.2 = .whole t) cs ts →
      σ = ({ terms := ((cs.map Prod.fst).zip ts).map fun (f, t) =>
        (f, (lf.lookup f).getD t) } : Inst Tm LT) →
      (∀ c ∈ cs, ∀ U, fs.lookup c.1 = some U →
        match lf.lookup c.1 with
        | none => FieldMatches K S [] c.2.1 (K.substTy σ U)
        | some t => ∃ A B, c.2.1 = .logical A ∧ U = .logical B ∧
          K.isPerm A = false ∧ K.isPerm B = false ∧ K.hasType S.logic t (K.subst σ B)) →
      S.canWrite K rp →
      Writes K D S rp (.whole (K.struct T σ.terms)) S1 →
      Checks J S1 s →
      Checks J S (.repack p lf s)
  /-- `core.check.pack`: no field is moved-out, and each field's type equals
  its declared type at the fields' values, given the proofs. -/
  | pack {J S S1 p rp T cs ob fs ts proofs s} :
      PlaceOk K D S p rp T (.opened cs ob) → D.fieldsOf T = some fs →
      cs.map Prod.fst = fs.map Prod.fst →
      Forall₂ (fun (c : String × CTy Tm LT × Content Tm LT) t => c.2.2 = .whole t) cs ts →
      (∀ c ∈ cs, ∀ U, fs.lookup c.1 = some U →
        FieldMatches K S proofs c.2.1
          (K.substTy { terms := (cs.map Prod.fst).zip ts } U)) →
      S.canWrite K rp →
      Writes K D S rp (.whole (K.struct T ((cs.map Prod.fst).zip ts))) S1 →
      Checks J S1 s →
      Checks J S (.pack p proofs s)
  /-- `core.any.open`: a whole place with its own entry (a local, or a
  component of an open place, as `Writes` requires of a content that is
  not whole) is opened with the access its path gives it now, recorded:
  `&` where it may be read, `&mut` where written, owned where it is also an
  owned local's. The names are fresh, and each opened type meets the
  bounds of its binder (`D` answers for it as for a type parameter). The
  body has no continuation. -/
  | openAny {J S S1 p rp T T' binders ls body t m names lnames e s} :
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
      Checks J (openedState K (S1.addLogic [(e, K.snap (anyAt K (names.map CTy.param)
        (lnames.map K.var) body))]) T binders ls names lnames) s →
      Checks J S (.openAny p T names lnames s)
  /-- `core.any.close`: the payload is whole and no hold is on it; the place
  is whole again, at its content at the `open` after read access and at a
  fresh content otherwise. -/
  | packAny {J S S1 p rp T m t U u t' x s} :
      PlaceOk K D S p rp T (.anyOpen m t U (.whole u)) →
      (∀ h ∈ S.held, ¬ (rp.push .any).prefixOf h.1) →
      t' = (if m = .shr then t else K.var x) → S.fresh x →
      Writes K D S rp (.whole t') S1 →
      Checks J (S1.addLogic [(x, K.snap T)]) s →
      Checks J S (.pack p [] s)
  /-- `core.check.case`, by value. -/
  | case {J S S1 o T t h arms vs} :
      OperandOk K D S o T t S1 → D.variants T = some vs →
      arms.map Prod.fst = vs.map Prod.fst → S.fresh h →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us → ∀ xs, a.2.1 = some xs →
        xs.length = (Us.filter fun U => !U.isLogical).length ∧ xs.Nodup ∧
          h ∉ xs ∧ ∀ x ∈ xs, S1.fresh x) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us →
        ∀ y ∈ payloadNames h Us.length, S.fresh y ∧ y ∉ a.2.1.getD []) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us →
        Checks J (armState K S S1 T t h a.1 a.2.1 Us) a.2.2) →
      Checks J S (.case o h arms)
  /-- `core.check.case`, on the tag of a place: the place keeps its content,
  and its payload `p@V` is the arm's payload names in each arm
  (`G[p@V -> payload]`). -/
  | casePlace {J S ex p rp T t h arms vs} :
      PlaceOk K D S p rp T (.whole t) → D.variants T = some vs →
      arms.map Prod.fst = vs.map Prod.fst → S.fresh h →
      (if ex then S.canWrite K rp else S.canRead K rp) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us → ∀ y ∈ payloadNames h Us.length, S.fresh y) →
      (∀ a ∈ arms, ∀ Us, vs.lookup a.1 = some Us →
        let S2 := S.addLogic (armFacts K T t h a.1 Us)
        Checks J { S2 with
          known := (rp, a.1) :: S2.known
          payloads := (rp, a.1, K.variant T a.1 ((payloadNames h Us.length).map K.var)) ::
            S2.payloads } a.2) →
      Checks J S (.casePlace ex p h arms)
  /-- `core.check.select`: a proved tag gives exactly the corresponding
  arm's snapshot equation. This never transfers payload ownership. -/
  | select {J S p rp T t vs v Us pr h s} :
      PlaceOk K D S p rp T (.whole t) → D.union T = some vs → vs.lookup v = some Us →
      K.hasType S.logic pr (K.isVariant T t v) → S.fresh h →
      (∀ y ∈ payloadNames h Us.length, S.fresh y) →
      (let S2 := S.addLogic (armFacts K T t h v Us)
       Checks J { S2 with known := (rp, v) :: S2.known
                          payloads := (rp, v, K.variant T v ((payloadNames h Us.length).map K.var)) ::
                            S2.payloads } s) →
      Checks J S (.select p v pr s)
  /-- `core.check.select`, by value: the union is moved whole, as by a
  `case` arm with a binder list, and its runtime payload is the new locals;
  `h` names the payload as in that arm. -/
  | selectVal {J S S1 o T t vs v Us pr h xs s} :
      OperandOk K D S o T t S1 → D.union T = some vs → vs.lookup v = some Us →
      K.hasType S.logic pr (K.isVariant T t v) → S.fresh h →
      xs.length = (Us.filter fun U => !U.isLogical).length → xs.Nodup → h ∉ xs →
      (∀ x ∈ xs, S1.fresh x) →
      (∀ y ∈ payloadNames h Us.length, S.fresh y ∧ y ∉ xs) →
      Checks J (armState K S S1 T t h v (some xs) Us) s →
      Checks J S (.selectVal o v pr h xs s)
  /-- `core.check.join`. -/
  | join {J S j listed params body rest U Mv Sh Sb} :
      Enters K D S listed params U Mv Sh Sb →
      Checks J Sb body →
      Checks ((j, { listed, params, base := S, unavailable := U, moved := Mv, shaped := Sh }) :: J) S rest →
      Checks J S (.join j listed params body rest)
  | jump {J S j js args} :
      J.lookup j = some js → Arrives K S js args →
      Checks J S (.jump j args)
  /-- `core.check.loop`: entering is arriving at the head; the body knows the
  head's parameters; the statement after knows only the exit's. -/
  | loop {J S l listed params inits exitListed exitParams body rest U Ue Me Sb Sa} :
      Arrives K S { listed, params, base := S, unavailable := U } inits →
      Enters K D S listed params U [] [] Sb →
      Enters K D S exitListed exitParams Ue Me [] Sa →
      Checks ((l, { listed, params, base := S, unavailable := U }) ::
          (l ++ ".exit", { listed := exitListed, params := exitParams, base := S,
                           unavailable := Ue, moved := Me }) :: J) Sb body →
      Checks J Sa rest →
      Checks J S (.loop l listed params inits exitListed exitParams body rest)
  | continue {J S l js args} :
      J.lookup l = some js → Arrives K S js args →
      Checks J S (.continue l args)
  | break {J S l js args} :
      J.lookup (l ++ ".exit") = some js → Arrives K S js args →
      Checks J S (.break l args)
  /-- `core.check.return`: the result checks; every `&mut` parameter is
  whole; every owned local is discardable; no hold is in force; the `gives`
  arguments check with `final x` the current content of `x`; and no linear
  permission is left in `L`. -/
  | ret {J S S1 S2 o T R t gives σ} :
      sig.ret = .owned R → OperandOk K D S o T t S1 → K.convTy S1.logic [] T R →
      ListedWhole S1 (mutParams sig) { terms := permFinals S1 } σ →
      (∀ e ∈ S1.locals, e.2.access = .owned → Discardable D S1.logic e.2.ty e.2.content) →
      (∀ e ∈ S1.locals, e.2.content.hasAnyOpen = false) →
      DropSelf D sig S1 → S1.holds = [] →
      JumpArgsOk K S1 (σ.bind sig.result t) gives sig.gives S2 →
      ClosedGives K S1 sig.closed gives sig.gives →
      NoLinear K S2 →
      Checks J S (.ret o gives)
  /-- `core.check.return` for an accessor, `core.check.accessor-def`,
  `core.check.accessor.pass`. Each yielded place is rooted for its mode, and
  the only holds in force are those the roots go through; they pass to the
  caller. A trait value place may be left open under a returned borrow
  (`core.any.exit`): the release closes it, and none is open after it. The `gives` arguments are checked at the final contents: each
  `&mut` component gets a fresh variable, the holds are released as the
  caller will release them, and `final x` is then the content of `x`. -/
  | retPlaces {J S S1 S2 S3 ps cs ts rps hs fvs gives σ} :
      sig.ret = .places cs → Yields K D sig S ps cs ts rps hs →
      (∀ h ∈ S.holds, h.name ∈ hs) →
      (∀ e ∈ S.locals, e.2.access = .owned → Discardable D S.logic e.2.ty e.2.content) →
      (∀ e ∈ S.locals, e.2.access = .owned → e.2.content.hasAnyOpen = false) →
      (∀ e ∈ S2.locals, e.2.content.hasAnyOpen = false) →
      fvs.length = cs.length → fvs.Nodup → (∀ v ∈ fvs, S.fresh v) →
      WritesAll K D (S.addLogic ((fvs.zip cs).map fun e => (e.1, K.snap e.2.2)))
        ((rps.zip fvs).filterMap fun e => if e.1.2 then some (e.1.1, K.var e.2) else none) S1 →
      Unwinds K D S1 S2 →
      ListedWhole S2 (mutParams sig) { terms := permFinals S2 } σ →
      JumpArgsOk K S2
        ((σ.bind sig.result (resultTerm K (.tuple (cs.map (·.2))) ts)).bind (finalName sig.result)
          (resultTerm K (.tuple (cs.map (·.2))) ((rps.zip (ts.zip fvs)).map fun e => if e.1.2 then K.var e.2.2 else e.2.1)))
        gives sig.gives S3 →
      ClosedGives K S2 sig.closed gives sig.gives →
      NoLinear K S3 →
      Checks J S (.retPlaces ps gives)
  /-- `core.check.abort`: `abort &k` borrows a permission of type `Abort`. -/
  | abort {J S k pv} :
      S.perms.lookup k = some pv → K.isAbort pv.ty = true → ¬ S.permHeld k true →
      Checks J S (.abort k)
  /-- `core.check.absurd`: a path that ends in a proof of `False`. -/
  | absurd {J S t} : K.hasType S.logic t K.falseProp → Checks J S (.absurd t)
  /-- `core.check.end`. -/
  | endE {J S x l s} :
      S.lookup x = some l → l.access = .owned → Discardable D S.logic l.ty l.content →
      (∀ e ∈ S.held, e.1.root ≠ .loc x) →
      Checks J (S.removeLocal x) s →
      Checks J S (.endE x s)
  /-- `core.check.clear` (RFC 0032): a clearable, writable place whose
  content `end` would accept becomes moved-out. -/
  | clear {J S p rp T c S1 s} :
      PlaceOk K D S p rp T c → rp.clearable = true → Discardable D S.logic T c →
      S.canWrite K rp → Writes K D S rp .moved S1 → Checks J S1 s →
      Checks J S (.clear p s)
  /-- `core.check.hold`: `p` is whole, and apart from every hold in force by
  the proofs given. `x` names it, with its content. -/
  | hold {J S x ex p rp T t us s} :
      PlaceOk K D S p rp T (.whole t) → (ex = true → S.exclusive rp) →
      ApartFrom K S.logic (rp, modeOf ex) S.held us [] → S.fresh x →
      Checks J
        { S with
          locals := S.locals ++ [(x, { ty := T, access := .lent ex, content := .whole t })]
          holds := S.holds ++ [{ name := x, held := [(rp, modeOf ex)] }] } s →
      Checks J S (.hold x ex p us s)
  /-- A view borrows the same path, with all tag evidence checked
  before the payload snapshot becomes available. -/
  | view {J S S1 S2 x ex p rp A t B pr us r h e full exact s} :
      PlaceOk K D S p rp A (.whole t) → (ex = true → S.exclusive rp) →
      ApartFrom K S.logic (rp, modeOf ex) S.held us [] →
      D.slotView A B t (K.var r) = some (full, exact) → K.hasType S.logic pr full →
      S.fresh r → S1 = S.addLogic [(r, K.snap B)] →
      S1.fresh h → S2 = S1.addLogic [(h, full)] → S2.fresh e →
      (S2.addLogic [(e, exact)]).fresh x →
      Checks J
        { (S2.addLogic [(e, exact)]) with
          locals := S.locals ++ [(x, { ty := B, access := .lent ex, content := .whole (K.var r) })]
          holds := S.holds ++ [{ name := x, held := [(rp, modeOf ex)], kind := if ex then .view A else .path }] } s →
      Checks J S (.view x ex p B pr us s)
  /-- `core.check.accessor`: the accessor is called as a call is, and its
  arguments stay held until the release. The entries of `gives` that do not
  mention `final` are bound now. -/
  | holdCall {J S S2 S3 x f args largs ys us fs σ σ' ws used pu cs es s} :
      Passes K D S f args largs us fs σ S2 ws used pu →
      fs.scopeEnter = false → fs.scopeExit = false → fs.ret = .places cs → cs ≠ [] →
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
               held := heldArguments args used
               perms := pu.filter (·.2 ≠ .val)
               kind := .accessor σ' (fs.gives.filter fun g => K.mentionsFinal g.2) ws fs.result }] }
        s →
      Checks J S (.holdCall x f args largs ys us s)
  /-- `core.check.release`. -/
  | release {J S S1 x zs s} :
      Releases K D S x zs S1 → Checks J S1 s →
      Checks J S (.release x zs s)
  /-- `core.check.enter`: `x` is bound by a hold of mode `&` not entered
  before; `v` is the runtime result; the key and the permission are bound as
  for a call, and the permission is pinned to the hold. -/
  | enter {J S S1 v f fs x key pin h l t self P R σ0 σ' s} :
      D.sig f.callee = some fs → fs.scopeEnter = true →
      Instantiates K D S.logic fs.typeParams fs.generic f σ0 →
      ClosedArgs K S fs f →
      h ∈ S.holds → h.name = x → h.entered = false →
      S.lookup x = some l → l.access = .lent false → l.content = .whole t →
      fs.params = [(self, .shr, P)] → K.convTy S.logic [] l.ty (K.substTy σ0 P) →
      fs.needs = [] → fs.ret = .owned R → S.fresh v →
      GivesOk K
        { S with
          locals := S.locals ++ [(v, { ty := K.substTy σ0 R, content := .whole (K.var v) })]
          logic := S.logic ++ [(v, K.snap (K.substTy σ0 R))] }
        ((σ0.bind self t).bind fs.result (K.var v)) [key, pin] fs.gives S1 σ' →
      S1.perms.lookup pin ≠ none →
      Checks J
        { S1 with
          holds := S1.holds.map fun h' =>
            if h'.name = x then
              { h' with entered := true, pinned := some pin, exitFn := D.exitOf f }
            else h' } s →
      Checks J S (.enter v f x key pin s)

/-- A function's body checks against its signature, starting from its
parameters whole at their own names and its `needs` block in `L`
(`core.syntax.functions`). `D` carries the bounds of the function's type
parameters. An erased function's signature and body also meet
`core.check.erase`. -/
def FnChecks (body : Stmt Tm LT) : Prop :=
  (sig.erased = true → ErasedSig D sig ∧ ErasedBody D body) ∧
  Checks K D sig []
    { locals := sig.params.map fun q =>
        (q.1, { ty := q.2.2
                access := (match q.2.1 with
                  | .val => .owned
                  | .shr => .lent false
                  | .mut => .lent true)
                content := .whole (K.var q.1) })
      logic := sig.generic ++ sig.params.map (fun q => (q.1, K.snap q.2.2)) ++
        sig.needs.map fun q => (q.name, if q.perm then K.permSnap q.ty else q.ty)
      openParams := (sig.typeParams.map TyParam.name ++ sig.generic.map Prod.fst).filter
        (· ∉ sig.closed)
      closedVars := sig.closed
      perms := sig.needs.filterMap fun q =>
        if q.perm then
          some (q.name, { ty := q.ty, snap := K.var q.name
                          lent := (match q.mode with
                            | .val => none
                            | .shr => some false
                            | .mut => some true) })
        else none } body

/-- `core.check.foreign`: the conservative entry rules for a defined C-ABI
function. Its types are complete, every parameter is by value, it has no
logical parameters and no `needs`, and its `gives` holds only pure
propositions. -/
def ForeignEntryOk : Prop :=
  sig.typeParams = [] ∧ sig.generic = [] ∧ sig.needs = [] ∧
  (∀ q ∈ sig.params, q.2.1 = .val ∧ D.complete q.2.2) ∧
  (∃ R, sig.ret = .owned R ∧ D.complete R) ∧
  (∀ g ∈ sig.gives, K.isPerm g.2 = false)

end Proverb.CoreSpec
