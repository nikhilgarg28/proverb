import Reference.Coherence
import Reference.GenericQueries

/-! RFC 0173. Intersections on source types, before ordinary coherence
erases indices. A failed unification removes a branch. An unsupported
intersection or exhausted search instead rejects the obligation. -/
namespace Reference.Types.Conditional

def head (a : TraitApplication) : List Ty := a.receiver :: a.arguments.toList

private def parts : Ty → List Ty
  | .tuple ts | .adt _ ts | .assoc _ _ ts => ts
  | .array a b | .arrow a b => [a,b]
  | .ptr t | .slice t | .snap t | .lent t _ | .entry t _ => [t]
  | .fnPtr ps r _ => r :: ps
  | _ => []

private partial def variables : Ty → List Nat
  | .param i => [i]
  | t => (parts t).flatMap variables

/-- Collect the argument written at each index position. The same variable
can appear twice in a type position, but never twice as an index. -/
private partial def indices (w : World) : Ty → List Ty
  | .array t n => n :: indices w t
  | .adt k ts =>
    match w.adts[k]? with
    | none => [.error]
    | some a => (a.generics.toList.zip ts).flatMap fun (g,t) =>
        if g.kind == .type then indices w t else [t]
  | t => (parts t).flatMap (indices w)

def uniform (w : World) (i : TraitInstance) (bounds : Array TraitApplication)
    (eqs : Array Equality) : Bool :=
  let slots := (head i.application).flatMap (indices w)
  let ns := (List.range i.generics.size).filter (i.generics[·]!.kind != .type)
  let used := (bounds.toList.flatMap head ++ eqs.toList.flatMap fun e =>
    [e.projection,e.value]).flatMap variables
  slots.length == ns.length && ns.all fun n => slots.contains (.param n) && !used.contains n

/-- All the headers in one region share one substitution. Index variables
from distinct headers may coincide, those from a single header may not. -/
structure Region where
  gs : Array Generic := #[]
  sub : Array Ty := #[]
  independent : List (List Nat) := []
  bounds : Array TraitApplication := #[]
  outputs : Array (Ty × Ty) := #[]
  classes : Array (Ty × Bool × Bool) := #[]
  deriving Inhabited

abbrev Result := Except Unit

/-- Class declarations use the original file's names. Once combined in a
region, a binder has only its resolved attributes and no syntax to re-read. -/
def parameters (w : World) (file : Nat) (gs : Array Generic) : Result (Array Generic) := do
  let .ok ps := Queries.parameters w file gs | throw ()
  return (gs.zip ps.toArray).map fun (g,p) =>
    {g with copyClass := p.copy, maybeLinear := !p.discard, boundNodes := #[], default := none}

private def compatible : Ty → Ty → Bool
  | .adt k _, .adt l _ => k == l
  | .tuple _, .tuple _ | .slice _, .slice _ | .array .., .array ..
  | .ptr _, .ptr _ | .snap _, .snap _ | .arrow .., .arrow .. => true
  | .fnPtr _ _ a, .fnPtr _ _ b | .lent _ a, .lent _ b | .entry _ a, .entry _ b => a == b
  | _, _ => false

/-- Eliminate each variable everywhere, retaining the full types of
repeated parameters. Only structural model projections are injective. -/
def intersect (w : World) (r : Region) (xs ys : List Ty) (limit : Nat) (fits : Ty → Bool) :
    Result (Option Region) := do
  if xs.length != ys.length then return none
  let mut todo := xs.zip ys
  let mut sub := r.sub
  for _ in [:limit] do
    let (l,h) :: rest := todo | break
    todo := rest
    let a := l.subst sub
    let b := h.subst sub
    if a == b then continue
    match a,b with
    | _, .param n | .param n, _ =>
      let t := if b == .param n then a else b
      if (variables t).contains n then return none
      if n >= sub.size then throw ()
      let step := sub.set! n t
      sub := step.map (·.subst step)
      unless sub.all fits do throw ()
    | .assoc .., _ | _, .assoc .. =>
      match structuralSource w a, structuralSource w b with
      | some x, some y => todo := (x,y) :: todo
      | some _, none => if b matches .assoc .. then throw () else return none
      | none, some _ => if a matches .assoc .. then throw () else return none
      | none, none => throw ()
    | _, _ =>
      let ls := parts a
      let rs := parts b
      unless compatible a b && ls.length == rs.length do return none
      todo := ls.zip rs ++ todo
  unless todo.isEmpty do throw ()
  for group in r.independent do
    let actual := group.map (sub[·]!)
    if actual.eraseDups != actual then throw ()
  return some {r with sub}

/-- For structural classes the premises form a conjunction. Relax each
variable in turn from the strongest assignment to recover that conjunction.
A symbolic output can acquire a class later and cannot prove emptiness. -/
def reduceClasses (w : World) (file : Nat) (r : Region) (normalize : Ty → Ty)
    (projected : Ty → Bool) (facts : Array TraitApplication) : Result (Option TyScope) := do
  let mut gs := r.gs
  for (arg,copy,discard) in r.classes do
    let t := normalize (arg.subst r.sub)
    if let .param n := t then
      gs := gs.modify n fun g => {g with copyClass := g.copyClass || copy,
                                          maybeLinear := g.maybeLinear && !discard}
      continue
    if t matches .assoc .. then continue
    let holds := fun (params : Array Generic) => do
      let .ok failure := Queries.checkRequirements w {file, generics := params, selfTy := none} facts
        [(t,copy,discard)] #[] | throw ()
      pure failure.isNone
    if ← holds gs then continue
    let ns := (variables t).eraseDups
    let best := ns.foldl (fun acc n => acc.modify n fun g =>
      {g with copyClass := true, maybeLinear := false}) gs
    if !(← holds best) then
      if projected t then continue
      return none
    for n in ns do
      let canLackCopy ← holds (best.modify n fun g => {g with copyClass := false})
      let canBeLinear ← holds (best.modify n fun g => {g with maybeLinear := true})
      gs := gs.modify n fun g => {g with copyClass := g.copyClass || !canLackCopy,
                                          maybeLinear := g.maybeLinear && canBeLinear}
  return some {file, generics := gs, selfTy := none}

end Reference.Types.Conditional
