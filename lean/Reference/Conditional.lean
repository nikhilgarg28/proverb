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
  slots.length == ns.length && ns.all fun n =>
    slots.contains (.param n) && !used.contains n && !i.generics[n]!.closed

/-- All the headers in one region share one substitution. Index variables
from distinct headers may coincide, those from a single header may not. -/
structure Region where
  gs : Array Generic := #[]
  sub : Array Ty := #[]
  independent : List (List Nat) := []
  bounds : Array TraitApplication := #[]
  outputs : Array (Ty × Ty) := #[]
  classes : Array (Ty × Bool × Bool) := #[]
  markers : Array (Ty × String) := #[]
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

/-- Only a definite failure on a concrete constructor excludes a
region. An exhausted traversal rejects the obligation instead. -/
def markerParams (w : World) (c : String) (t : Ty) (fuel : Nat := 128) :
    Result (Option (List Nat)) := do
  let fuel + 1 := fuel | throw ()
  if c == "Closed" then return some (variables t)
  let all (ts : List Ty) : Result (Option (List Nat)) := do
    let mut ns := []
    for arg in ts do
      let some more ← markerParams w c arg fuel | return none
      ns := more ++ ns
    return some ns
  let holds (b : Bool) := if b then some ([] : List Nat) else none
  match t with
  | .param n => return some [n]
  | .tuple ts => all ts
  | .array t _ => if c == "Logical" then return none else markerParams w c t fuel
  | .slice t => if c == "Literal" then markerParams w c t fuel else return none
  | .adt key args =>
    let some a := w.adts[key]? | throw ()
    if c == "Phantom" && hasClass w a.file a.node "Logical" then return some []
    unless hasClass w a.file a.node c do return none
    if c != "Literal" then return some []
    all ((a.fields.toList.map (·.ty) ++ a.variants.toList.flatMap (·.2)).map
      (·.subst args.toArray))
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ => return holds (c != "Literal")
  | .bool => return holds (c == "Logical" || c == "Literal")
  | .int _ | .float _ | .char | .str => return holds (c == "Literal")
  | .never => return holds (c == "Phantom")
  | .assoc key _ _ => return holds (w.lang.get? "model" == some key && c != "Literal")
  | .error => throw ()
  | _ => return none

def satisfies (w : World) (sc : TyScope) (facts : Array TraitApplication) (t : Ty) (c : String) :
    Bool := Id.run do
  if c == "Copy" || c == "Discard" then
    let .ok none := Queries.checkRequirements w sc facts [(t,c == "Copy",c == "Discard")] #[] | return false
    return true
  let .ok (some ns) := markerParams w c t | return false
  return ns.all fun n => sc.generics[n]?.any (classGiven · c)

/-- Check the source markers separately from the generic query, which
represents only Copy and Discard. Keep every ordinary requirement. -/
def instanceClasses (w : World) (sc : TyScope) (facts : Array TraitApplication)
    (i : TraitInstance) (args : Array Ty) : Bool := Id.run do
  let other := fun c => c != "Copy" && c != "Discard"
  for (g,t) in i.generics.zip args do
    for c in g.classes.filter other do
      unless satisfies w sc facts t c do return false
  let ownership := fun fi (g : Generic) =>
    { g with boundNodes := g.boundNodes.filter fun b => !((typeClass? w fi b).any other) }
  return Queries.instanceClasses w {sc with generics := sc.generics.map (ownership sc.file)}
    facts {i with generics := i.generics.map (ownership i.file)} args

def Region.addClass (r : Region) (t : Ty) (c : String) : Region :=
  if c == "Copy" || c == "Discard" then
    {r with classes := r.classes.push (t,c == "Copy",true)}
  else {r with markers := r.markers.push (t,c)}

/-- For structural classes the premises form a conjunction. Relax each
variable in turn from the strongest assignment to recover that conjunction.
A symbolic output can acquire a class later and cannot prove emptiness. -/
def reduceClasses (w : World) (file : Nat) (r : Region) (normalize : Ty → Ty)
    (projected : Ty → Bool) (facts : Array TraitApplication) : Result (Option TyScope) := do
  let mut gs := r.gs
  for (arg,c) in r.markers do
    let t := normalize (arg.subst r.sub)
    let some ns ← markerParams w c t | do
      if projected t then continue
      return none
    for n in ns do
      gs := gs.modify n fun g => g.withClasses (c :: g.classes)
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
