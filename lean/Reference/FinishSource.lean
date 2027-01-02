import Reference.Finish
import Reference.JoinShapes

namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T]

def path (x : String) : RPlace T := ⟨.loc x, []⟩

def moved (s : Flow T L) (x : String) : Bool :=
  match s.lookup x with
  | some {content := .moved, ..} => true
  | _ => false

def take (s : Flow T L) (x : String) := (s.setContent x .moved).forget (path x)

def isPartial : Content T L → Bool
  | c@(.opened ..) => c.partlyMoved
  | _ => false

def openFields (K : Logic T L) (w : World) (l : Local T L) :
    Option (List (String × CTy T L × Content T L) × Bool) :=
  match l.content with
  | .opened fs obligation => some (fs,obligation)
  | .whole old => (w.fields l.ty).map fun fields =>
    (fields.map (fun (f,t) => (f,t,.whole (K.part old (.field f)))),false)
  | _ => none

def writeOpenField (s : Flow T L) (x f : String) (fs : List (String × CTy T L × Content T L))
    (obligation : Bool) (content : Content T L) : Flow T L :=
  let changed := fs.map fun (name,t,c) => (name,t,if name == f then content else c)
  (s.setContent x (.opened changed obligation)).forget ((path x).push (.field f))

-- spec: values.open.join core.check.join core.check.loop
open ArrivalShape

def policy (w : World) (s : Flow T L) (x : String) (l : Local T L) : ArrivalMerge.Policy :=
  let home := match l.access with
    | .owned => if s.held.any (fun e => decide (e.1.root = .loc x)) then Home.heldLocal else .freeLocal
    | _ => .borrowed
  ⟨home,if w.containsLinear l.ty then .linear else if w.cleanup l.ty then .supplied else .plain⟩

def shapes (edges : At (Flow T L)) (x : String) : Option (List Shape) :=
  edges.mapM fun (_,s) => match s.lookup x with
    | some ⟨_,_,.whole _⟩ => some .whole
    | some ⟨_,_,.moved⟩ => some .moved
    | _ => none

-- Before cleanup the source may require an edge-specific drop. After
-- cleanup Core can only merge an ordinary plain split. The second test
-- implies the source rule for the normalized edges without rerunning it.
def classify (site : JoinState.Site) (p : ArrivalMerge.Policy) (xs : List Shape) :=
  match JoinState.resolve site p xs with
  | .ok dst => dst
  | .error _ => none

omit [DecidableEq T] in
theorem shape_rejection (p : ArrivalMerge.Policy) (edges : At (Flow T L))
    (hs : shapes edges x = some xs) (bad : (ArrivalMerge.merge p ((shapes edges x).getD [])).isOk = false) :
    ∃ err, ArrivalMerge.Reject p xs err := by
  rw [hs] at bad
  cases r : ArrivalMerge.merge p xs with
  | ok => simp [r,Except.isOk,Except.toBool] at bad
  | error e => exact ⟨e,(ArrivalMerge.rejected ..).mp r⟩

omit [DecidableEq T] in
theorem classify_agrees (site : JoinState.Site) (p : ArrivalMerge.Policy)
    (edges : At (Flow T L)) (x : String) (hs : shapes edges x = some xs)
    (h : (shapes edges x).bind (classify site p) = some a) :
    ArrivalMerge.merge p xs = .ok (some a) ∧
    (site = .top → ∀ b ∈ xs, b = a) ∧ (site = .exit → classify .ordinary p xs = some a) := by
  rw [hs,Option.bind_some, classify] at h
  split at h
  · next dst r =>
    subst dst
    have ok := (JoinState.resolved ..).mp r
    refine ⟨(ArrivalMerge.merged ..).mpr (JoinState.agrees ok),?_,?_⟩
    · intro top
      subst site
      cases xs with
      | nil => simp
      | cons b bs =>
        obtain ⟨eq,rest⟩ := JoinState.at_entry ok
        cases eq
        exact List.forall_mem_cons.mpr ⟨rfl,rest⟩
    · intro exit
      subst site
      unfold classify
      rw [← JoinState.exit_agrees_with_join, r]
  · contradiction

def listedTypes (K : Logic T L) (D : Decls T L) (base : Flow T L) (ls : List (Listed T)) :=
  ls.map fun v =>
    let root := ((base.lookup v.place).map Local.ty).getD (.tuple [])
    let ty := v.fields.foldl (fun t f => stepTy D t (.field f)) root
    (v.var, v.value.elim (K.snap ty) (K.defined (K.snap ty)))

def enterFlow (K : Logic T L) (D : Decls T L) (s : Flow T L) (ls : List (Listed T)) (xs : List String) (params : List (String × L) := []) :=
  let written := ls.foldl (fun t v =>
    let content := match v.fields,t.lookup v.place with
      | _::_,some ⟨ty,_,.whole old⟩ => withPath K D ty old (v.fields.map RProj.field) (K.var v.var)
      | _,_ => K.var v.var
    (t.setContent v.place (.whole content)).forget v.resolved) s
  { written with locals := unlisted [] xs written, logic := s.logic ++ listedTypes K D s ls ++ params }

def listedAt (p : String) (s : Flow T L) (writes : WrittenPlaces) (roots : List String) : List (Listed T) :=
  roots.flatMap fun x =>
    let paths := (writes.filterMap fun (y,fs) => if x == y then some fs else none).eraseDups
    let paths := match s.lookup x with
      | some ⟨_,_,.whole _⟩ => paths.filter fun (fs : List String) =>
        !paths.any fun gs => gs.length < fs.length && gs.isPrefixOf fs
      | _ => [[]]
    paths.map fun fs => {place := x, fields := fs, var := "$at." ++ p ++ "." ++ ".".intercalate (x::fs)}

-- A nested loop consumes only its own transfers. A transfer never
-- supplies a predecessor to an ordinary join on the way out.
structure Transfer (T L : Type) where
  way : Direction
  site : String
  flow : Flow T L
  bindings : List (String × Binding) := []

def addressed (way : Direction) (ts : List (Transfer T L)) : At (Flow T L) :=
  (ts.filter fun t => decide (t.way = way)).map fun t => (t.site,t.flow)

-- #933 JoinLoop.arrives, specialized to the nearest unlabelled loop.
omit [DecidableEq T] in
theorem arrives (way : Direction) (ts : List (Transfer T L)) (e : Site × Flow T L) :
    e ∈ addressed way ts ↔ ∃ bs, Transfer.mk way e.1 e.2 bs ∈ ts := by
  rw [addressed,List.mem_map]
  constructor
  · rintro ⟨⟨d,p,t,bs⟩,m,rfl⟩
    simp only [List.mem_filter,decide_eq_true_eq] at m
    obtain ⟨m,rfl⟩ := m
    exact ⟨bs,m⟩
  · rintro ⟨bs,m⟩
    exact ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

structure TailEntries (L : Type) where
  dst : String
  order : Nat
  slots : Contract.Slots String
  labels : List String
  result : String
  proofs : List (String × L)

structure Context (T L : Type) where
  tailEntries : Option (TailEntries L) := none
  inLoop : Bool := false
  live : Bool := true
  transfers : List (Transfer T L) := []
  flow : Flow T L
  joined : List String := []
  writes : WrittenPlaces := []
  bindings : List (String × Binding) := []

def Context.binding (s : Context T L) (x : String) : Binding :=
  (s.bindings.lookup x).getD {assigned := .onEveryPath}

def Context.proofName (s : Context T L) (x : String) : String :=
  ((s.binding x).kept.map Prod.snd).getD x

def Context.uninitialized (s : Context T L) (x : String) : Bool :=
  (s.binding x).assigned != .onEveryPath

def Context.setBinding (s : Context T L) (x : String) (binding : Binding) : Context T L :=
  {s with bindings := (x,binding) :: s.bindings.filter (·.1 != x)}

def joinedBindings (base : Context T L) (incoming : List (List (String × Binding))) :
    List (String × Binding) :=
  base.bindings.map fun (x,b) =>
    let assigned := incoming.filterMap fun bindings => (bindings.lookup x).map Binding.assigned
    let merged := match assigned with
      | [] => b.assigned
      | first::rest => rest.foldl Assigned.merge first
    (x,{b with assigned := merged})

inductive SourceSite (T L : Type) where
  | place (name : String) (bare : Bool)
  | field (name field : String)
  | letPlace (root : String) (pat : LetPlacePattern)
  | matchPlace (root : String) (pat : LetPlacePattern)
  | enumArm (ty : CTy T L) (binds movesInMatch : Bool)
  | arm (cond tag site : String)
  | indexedCall (callee base left right site : String)
  | holdEdges (edges : At (Flow T L))
  | returnLoans
  | scopeExit (retained : Nat)
  | cleanupRoot (name : String)
  | linearRoot (name : String)
  | literal (a : Atom)
  | bind (name : String)
  | assignLocal (name : String)
  | assignField (name field : String)
  | transfer (way : Direction)
  | loop (writes : List String)
  | joinLocals (writes unavailable : List String)
  | join (site : JoinState.Site) (edges : At (Flow T L))

structure SourceInput (T L : Type) where
  node : SourceSite T L
  world : World
  old : Context T L

inductive SourceAnswer (T L : Type) where
  | preserve
  | moveRoot (name : String)
  | openAfterMove (name field : String)
  | writeRoot (name : String) (value : T)
  | facts (entries : List (String × L))
  | unavailable (locals : List String)
  | copy
  | move
  | roots (names : List String)
  | literal (ty : Ty) (value : Const)
  | dropTarget (callee : Option String)
  | dropFields (targets : List (List String × String))
  deriving DecidableEq

def arrivalContents (edges : At (Flow T L)) (x : String) : Option (List (Content T L)) :=
  edges.mapM fun (_,edge) => (edge.lookup x).map Local.content

def uniformPartial (edges : At (Flow T L)) (x : String) : Option (Content T L) := do
  let first::rest ← arrivalContents edges x | none
  if isPartial first && rest.all first.sameShape then some first else none

def differingPartialShapes (arrivals : List (Content T L)) : Bool :=
  match arrivals with
  | [] => false
  | first::rest => arrivals.any isPartial && rest.any (fun c => !first.sameShape c)

def plainPartialJoin (p : ArrivalMerge.Policy) (arrivals : List (Content T L)) : Bool :=
  decide (p.home = .freeLocal) && decide (p.duty = .plain) && differingPartialShapes arrivals

-- spec: values.open.join
def unavailablePlainPartials (w : World) (s : Flow T L) (edges : At (Flow T L)) : List String :=
  s.locals.filterMap fun (x,entry) =>
    if (arrivalContents edges x).any (plainPartialJoin (policy w s x entry)) then some x else none

def arrivingShapes (w : World) (s : Flow T L) (edges : At (Flow T L)) :=
  let unavailable := unavailablePlainPartials w s edges
  (s.locals.filter fun (x,_) => (uniformPartial edges x).isNone && !unavailable.contains x).mapM
    fun (x,l) => (shapes edges x).map fun ss => (x,policy w s x l,ss)

def partialJoinMismatch (test : ArrivalMerge.Policy → List (Content T L) → Bool)
    (w : World) (s : Flow T L) (edges : At (Flow T L)) : Bool :=
  s.locals.any fun (x,entry) =>
    (arrivalContents edges x).any (test (policy w s x entry))

def refusedPartialJoin (p : ArrivalMerge.Policy) (arrivals : List (Content T L)) : Bool :=
  differingPartialShapes arrivals && !plainPartialJoin p arrivals

omit [DecidableEq T] in
theorem differingPartialShapes_partition (p : ArrivalMerge.Policy) (arrivals : List (Content T L)) :
    differingPartialShapes arrivals = true ↔
    (plainPartialJoin p arrivals = true ∧ refusedPartialJoin p arrivals = false) ∨
    (plainPartialJoin p arrivals = false ∧ refusedPartialJoin p arrivals = true) := by
  unfold refusedPartialJoin
  cases h : differingPartialShapes arrivals
  · simp [plainPartialJoin,h]
  · cases plainPartialJoin p arrivals <;> simp

-- spec: values.open.join
def valuesOpenJoin : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.join"
  checkParts := ["place availability", "join agreement"]
  applies input := match input.node with
    | .join _ edges => (arrivingShapes input.world input.old.flow edges).isSome ||
        partialJoinMismatch refusedPartialJoin input.world input.old.flow edges
    | .place x _ => input.old.joined.contains x && moved input.old.flow x && !input.old.uninitialized x
    | _ => false
  says input := match input.node with
    | .place .. => {checks := [("place availability", false)]}
    | .join _ edges => match arrivingShapes input.world input.old.flow edges with
      | none => {checks := [("join agreement",false)]}
      | some locals =>
        let shapes := locals.map fun (x,p,xs) => (x,ArrivalMerge.merge p xs)
        let moved := shapes.filterMap fun (x,r) =>
          match r with | .ok (some .moved) => some x | _ => none
        {checks := [("join agreement", shapes.all fun (_,r) => r.isOk)]
         answers := [("unavailable locals", .unavailable
           (moved ++ unavailablePlainPartials input.world input.old.flow edges))]}
    | _ => {}

-- spec: values.modes.bare
def valuesModesBare : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.modes.bare"
  applies input := match input.node with
    | .place x bare => match input.old.flow.lookup x with
      | some ⟨_,_,.whole _⟩ => bare
      | _ => false
    | _ => false
  says input := match input.node with
    | .place x _ => match input.old.flow.lookup x with
      | some ⟨ty,_,.whole _⟩ =>
        let copy := input.world.copies ty
        {answers := [("value mode", if copy then .copy else .move),
                     ("local content", if copy then .preserve else .moveRoot x)]}
      | _ => {}
    | _ => {}

-- spec: values.moved
def valuesMoved : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.moved"
  checkParts := ["place availability"]
  applies i := match i.node with
    | .place x _ => !i.old.joined.contains x && moved i.old.flow x && !i.old.uninitialized x
    | _ => false
  says _ := {checks := [("place availability",false)]}

abbrev SourceRules (T L : Type) := List (Rule (SourceInput T L) (SourceAnswer T L))

-- spec: ops.pat.let-place
def opsPatLetPlace : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "ops.pat.let-place"
  applies input := match input.node with
    | .letPlace root _ => (input.old.flow.lookup root).any (fun l => l.access == .owned)
    | _ => false
  says _ := {answers := [("ignored parts",.preserve)]}

-- spec: values.open.owned
def valuesOpenOwned : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.owned"
  checkParts := ["owned field access","owned payload access"]
  applies i := match i.node with | .field .. | .enumArm .. => true | _ => false
  says i := match i.node with
    | .enumArm ty binds moves =>
      {checks := [("owned payload access", !(binds || (moves && i.world.cleanup ty)) || !i.world.hasDrop ty)]}
    | .field x f =>
      let field := do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        let ty ← fields.lookup f
        return (owner.ty,ty)
      {checks := [("owned field access",field.any fun (owner,ty) => i.world.copies ty || !i.world.hasDrop owner)]}
    | _ => {}

-- spec: values.match.move
def valuesMatchMove : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.match.move"
  applies i := match i.node with
    | .enumArm .. => true
    | .matchPlace root _ => (i.old.flow.lookup root).any (fun l => l.access == .owned)
    | _ => false
  says i := match i.node with
    | .matchPlace .. => {answers := [("ignored parts",.preserve)]}
    | .enumArm ty binds moves =>
      {answers := [("arm payload",if binds || (moves && i.world.cleanup ty) then .move else .preserve)]}
    | _ => {}

-- spec: values.open.move
def valuesOpenMove : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.move"
  applies i := match i.node with
    | .field x f => (do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        fields.lookup f).any (!i.world.copies ·)
    | _ => false
  says i := match i.node with
    | .field x f => {answers := [("field mode",.move),("local content",.openAfterMove x f)]}
    | _ => {}

-- spec: values.open.use
def valuesOpenUse : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.use"
  checkParts := ["initialized field"]
  applies i := match i.node with
    | .field x f => match i.old.flow.lookup x with
      | some ⟨_,_,.opened fs _⟩ => match fs.lookup f with
        | some (_, .moved) => true
        | _ => false
      | _ => false
    | _ => false
  says _ := {checks := [("initialized field",false)]}

-- spec: values.open.close
def valuesOpenClose : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.close"
  checkParts := ["whole place"]
  applies i := match i.node with
    | .place x _ => (i.old.flow.lookup x).any (fun l => isPartial l.content)
    | _ => false
  says _ := {checks := [("whole place",false)]}

-- spec: types.struct
def typesStruct : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "types.struct"
  applies i := match i.node with
    | .field x f => (do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        fields.lookup f).any i.world.copies
    | _ => false
  says _ := {answers := [("field mode",.copy),("local content",.preserve)]}

-- spec: values.local
def valuesLocal : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.local"
  checkParts := ["initialized local","place availability","assignment permitted"]
  applies i := match i.node with
    | .bind _ | .assignLocal _ => true
    | .place x _ => moved i.old.flow x && i.old.uninitialized x
    | _ => false
  says i := match i.node with
    | .bind x =>
      {checks := [("initialized local",decide (x ∉ i.old.flow.names))]}
    | .place .. => {checks := [("place availability",false)]}
    | .assignLocal x =>
      let b := i.old.binding x
      let writable := match i.old.flow.lookup x with
        | some ⟨_,.lent exclusive,_⟩ => exclusive
        | some ⟨_,.owned,_⟩ => b.mutable || b.assigned == .onNoPath
        | _ => false
      {checks := [("assignment permitted",writable)]}
    | _ => {}

-- spec: values.open.assign
def valuesOpenAssign : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.assign"
  checkParts := ["moved field destination"]
  applies i := match i.node with
    | .assignField .. => true
    | _ => false
  says i := match i.node with
    | .assignField x f =>
      let empty := match i.old.flow.lookup x with
        | some ⟨_,.owned,.opened fs _⟩ | some ⟨_,.lent true,.opened fs _⟩ =>
          match fs.lookup f with | some (_, .moved) => true | _ => false
        | _ => false
      {checks := [("moved field destination",empty)]}
    | _ => {}

omit [DecidableEq T] in
theorem movedReadClauses (w : World) (s : Context T L) (x : String) (bare : Bool)
    (removed : moved s.flow x = true) :
    let i : SourceInput T L := ⟨.place x bare,w,s⟩
    ((valuesLocal.applies i).toNat + (valuesOpenJoin.applies i).toNat +
      (valuesMoved.applies i).toNat) = 1 := by
  dsimp [valuesLocal,valuesOpenJoin,valuesMoved]
  rw [removed]
  cases s.uninitialized x <;> cases s.joined.contains x <;> decide

-- spec: ops.loop
def opsLoop : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "ops.loop"
  checkParts := ["loop target"]
  applies i := match i.node with | .transfer _ | .loop _ => true | _ => false
  says i := match i.node with
    | .transfer _ => {checks := [("loop target",i.old.inLoop)]}
    | .loop writes => {answers := [("loop writes",.roots writes)]}
    | _ => {}

-- spec: elab.join
def elabJoin : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "elab.join"
  applies i := match i.node with | .joinLocals .. => true | _ => false
  says i := match i.node with
    | .joinLocals writes unavailable =>
      {answers := [("listed roots",.roots ((i.old.flow.locals.map Prod.fst).filter
        fun x => x ∈ writes && x ∉ unavailable))]}
    | _ => {}

-- spec: elab.decides
def elabDecides : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "elab.decides"
  applies i := match i.node with | .literal _ => true | _ => false
  says i := match i.node with
    | .literal .unit => {answers := [("Core literal",.literal .unit .unit)]}
    | .literal (.num v n signed size) =>
      {answers := [("Core literal",.literal (.int n signed size) (.int v n signed size))]}
    | .literal (.bool b) => {answers := [("Core literal",.literal .bool (.bool b))]}
    | _ => {}

def SourceInput.wholeAt (i : SourceInput T L) (x : String) : Option (CTy T L × T) :=
  match i.old.flow.lookup x with
  | some ⟨ty,_,.whole t⟩ => some (ty,t)
  | _ => none

-- spec: logic.facts.flow
def logicFactsFlow (K : Logic T L) : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "logic.facts.flow"
  applies i := match i.node with | .arm .. => true | _ => false
  says i := match i.node with
    | .arm cond tag site =>
      {answers := ((i.wholeAt cond).map fun (_,y) =>
        ("arm facts",.facts [("$arm" ++ site,K.variantEq .bool y tag [])])).toList}
    | _ => {}

-- spec: core.check.hold.exit
-- Without aliases the only reachable hold list is empty. A surviving
-- loan at a return or on a join edge violates the exit discipline.
def holdExit : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "core.check.hold.exit"
  checkParts := ["holds at exit"]
  applies i := match i.node with | .returnLoans | .holdEdges .. => true | _ => false
  says i :=
    let clear := i.old.flow.holds.isEmpty && match i.node with
      | .holdEdges edges => edges.all (fun (_,s) => s.holds.isEmpty)
      | _ => true
    {checks := [("holds at exit",clear)]}

-- spec: values.open.borrowed
def valuesOpenBorrowed : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.open.borrowed"
  checkParts := ["borrowed parameters restored"]
  applies i := match i.node with | .returnLoans => true | _ => false
  says i :=
    let restored := i.old.flow.locals.all fun (_,l) => match l.access,l.content with
      | .lent true,.whole _ => true
      | .lent true,_ => false
      | _,_ => true
    {checks := [("borrowed parameters restored",restored)]}

variable [Connectives L]

-- spec: elab.drop-order
def elabDropOrder : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "elab.drop-order"
  applies i := match i.node with | .scopeExit _ => true | _ => false
  says i := match i.node with
    | .scopeExit retained =>
      {answers := [("locals to end",.roots (((i.old.flow.locals.drop retained).map Prod.fst).reverse))]}
    | _ => {}

def indexedVersions (flow : Flow T L) (site : String) : String × String :=
  let left := freshSlot flow.names ("$left" ++ site)
  (left,freshSlot (left::flow.names) ("$right" ++ site))

-- spec: logic.version
def logicVersion (K : Logic T L) : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "logic.version"
  applies i := match i.node with | .indexedCall .. => true | _ => false
  says i := match i.node with
    | .indexedCall _ x left right site =>
      let values : Option (String × SourceAnswer T L) := do
        let (arr,old) ← i.wholeAt x
        let (_,a) ← i.wholeAt left
        let (_,b) ← i.wholeAt right
        let put := fun t idx name => withPath K (declarations K i.world) arr t
          [.elem (K.indexModel 64 idx)] (K.var name)
        let (leftName,rightName) := indexedVersions i.old.flow site
        return ("call content",.writeRoot x (put (put old a leftName) b rightName))
      {answers := values.toList}
    | _ => {}

-- The two reads use the same entry snapshot. During source selection
-- the proof arguments are named holes. At lowering they are the checked
-- bounds at the corresponding sites. No proof-irrelevance law on K.elem
-- is required.
def pairInstantiation (K : Logic T L) (arr : CTy T L) (old i j : T)
    (a b left right : String) (bi bj : T) : Inst T L :=
  let read := fun v proof => K.elem arr old (K.indexModel 64 v) proof
  let first := (({} : Inst T L).bind a (read i bi)).bind (finalName a) (K.var left)
  (first.bind b (read j bj)).bind (finalName b) (K.var right)

-- spec: fn.contract.final
def fnContractFinal (K : Logic T L) : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "fn.contract.final"
  applies i := match i.node with | .indexedCall .. => true | _ => false
  says i := match i.node with
    | .indexedCall f x left right site =>
      let entries : Option (String × SourceAnswer T L) := do
        let (arr@(.array elem _),old) ← i.wholeAt x | none
        let (_,a) ← i.wholeAt left
        let (_,b) ← i.wholeAt right
        let callee ← i.world.functions.lookup f
        let (leftName,rightName) := indexedVersions i.old.flow site
        let [(u,_,_),(v,_,_)] := callee.params | none
        let σ := pairInstantiation K arr old a b u v leftName rightName
          (K.var (site ++ ".left")) (K.var (site ++ ".right"))
        let (_,posts) := (callee.sig K).gives.foldl
          (fun (live,posts) (name,A) =>
            let chosen := freshSlot live (name ++ site)
            (chosen::live,(chosen,K.subst σ A)::posts))
          (rightName::leftName::i.old.flow.names,[])
        return ("call facts",.facts ([(leftName,K.snap elem),(rightName,K.snap elem)] ++ posts.reverse))
      {answers := entries.toList}
    | _ => {}

def fieldPath (x : String) (fs : List String) : RPlace T := ⟨.loc x,fs.map RProj.field⟩

def projected (x : String) (fs : List String) : Place T L :=
  fs.foldl Place.field (.loc x)

def changePart (c : Content T L) (path : List String) (new : Content T L) : Content T L :=
  match path,c with
  | [],_ => new
  | f::fs,.opened fields obligation =>
    .opened (fields.map fun (name,ty,old) =>
      (name,ty,if f == name then changePart old fs new else old)) obligation
  | _,_ => c
termination_by structural path

mutual
def partDrops (w : World) (ty : CTy T L) (c : Content T L) : List (List String × String) :=
  match c with
  | .opened fields _ => dropsIn w fields
  | .whole _ => match ty with
    | .named t [] [] [] => if w.cleanup ty then [([],glue t)] else []
    | _ => []
  | _ => []
termination_by structural c
def dropsIn (w : World) : List (String × CTy T L × Content T L) → List (List String × String)
  | [] => []
  | (f,t,c)::rest => (partDrops w t c).map (fun (path,target) => (f::path,target)) ++ dropsIn w rest
termination_by structural fs => fs
end

def dropAction (w : World) (s : Flow T L) (x : String) : SourceAnswer T L :=
  match s.lookup x with
  | some {ty := .named t [] [] [], access := .owned, content := .whole _, ..} =>
    .dropTarget (if w.cleanup (T := T) (L := L) (.named t [] [] []) then some (glue t) else none)
  | some ⟨ty,.owned,.opened fs _⟩ =>
    if w.cleanup ty then
      .dropFields (dropsIn w fs)
    else .dropTarget none
  | _ => .dropTarget none

-- spec: types.class.discard
def linearExit : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "types.class.discard"
  checkParts := ["linear values consumed"]
  applies i := match i.node with | .linearRoot _ => true | _ => false
  says i := match i.node with
    | .linearRoot x =>
      let live := (i.old.flow.lookup x).any fun l =>
        l.access == .owned && (l.content.wholeLeaves l.ty).any fun (_,t) => i.world.containsLinear t
      {checks := [("linear values consumed",!live)]}
    | _ => {}

-- spec: values.drop
def valuesDropSource : Rule (SourceInput T L) (SourceAnswer T L) where
  id := "values.drop"
  applies input := match input.node with | .cleanupRoot _ => true | _ => false
  says input := match input.node with
    | .cleanupRoot x => {answers := [("drop action",dropAction input.world input.old.flow x)]}
    | _ => {}

def sourceRules (K : Logic T L) : SourceRules T L :=
  [valuesOpenJoin,valuesModesBare,valuesMoved,opsPatLetPlace,valuesOpenOwned,valuesMatchMove,valuesOpenMove,valuesOpenUse,valuesOpenClose,
   typesStruct,valuesLocal,valuesOpenAssign,opsLoop,elabJoin,elabDecides,logicFactsFlow K,elabDropOrder,linearExit,valuesDropSource,
   logicVersion K,fnContractFinal K,valuesOpenBorrowed,holdExit]

-- Interpret state edits. The site supplies their names, destinations, and
-- values; this interpreter does not choose an edit.
def applySource (K : Logic T L) (w : World) (s : Flow T L) : SourceAnswer T L → Flow T L
  | .preserve => s
  | .moveRoot x => take s x
  | .openAfterMove x f =>
    match (s.lookup x).bind (openFields K w) with
    | some (fs,obligation) => writeOpenField s x f fs obligation .moved
    | none => s
  | .writeRoot x t => s.setContent x (.whole t)
  | .facts entries => s.addLogic entries
  | _ => s

variable [DecidableEq L]

def endOrder (rules : SourceRules T L) (w : World) (s : Flow T L) (p : String)
    (retained : Nat) : Build (List String) :=
  Build.stage (RuleSite.one .source p "locals to end" ⟨.scopeExit retained,w,{flow := s}⟩ rules) fun
    | .roots names => pure names
    | _ => RuleSite.modelError .source p "locals to end"

def clean (rules : SourceRules T L) (w : World) (s : Flow T L) (p : String) :
    List String → Build (Arrival T L)
  | [] => pure ⟨s,[],s⟩
  | x::xs =>
    Build.stage (if w.linearNames.isEmpty then pure () else
      RuleSite.check .source p ["linear values consumed"] ⟨.linearRoot x,w,{flow := s}⟩ rules) fun () =>
    Build.stage (RuleSite.one .source p "drop action" ⟨.cleanupRoot x,w,{flow := s}⟩ rules) fun
      | .dropTarget none => clean rules w s p xs
      | .dropTarget (some target) =>
        let next := take s x
        Build.stage (clean rules w next p xs) fun rest =>
        pure ⟨s,.drop (path x) {target,before := s,after := next}::rest.cleanup,rest.after⟩
      | .dropFields fields =>
        let front : Arrival T L := fields.foldl (fun a (f,target) =>
          match a.after.lookup x with
          | some ⟨_,_,.opened fs obligation⟩ =>
            let next := (a.after.setContent x (changePart (.opened fs obligation) f .moved)).forget (fieldPath x f)
            let action := Cleanup.drop (fieldPath x f) {target,before := a.after,after := next}
            {a with after := next, cleanup := a.cleanup ++ [action]}
          | _ => a) ⟨s,[],s⟩
        Build.stage (clean rules w front.after p xs) fun rest =>
        pure ⟨s,front.cleanup ++ rest.cleanup,rest.after⟩
      | _ => RuleSite.modelError .source p "drop action"

def exits (rules : SourceRules T L) (w : World) (p : String) (s : Flow T L) :
    Build (List (Cleanup T L)) :=
  Build.stage (RuleSite.check .source p ["borrowed parameters restored","holds at exit"]
    ⟨.returnLoans,w,{flow := s}⟩ rules) fun () =>
  Build.stage (endOrder rules w s p 0) fun names =>
  Build.stage (clean rules w s p names) fun edge =>
  pure edge.cleanup

def leaveArm (rules : SourceRules T L) (w : World) (p : String) (base s : Flow T L) :
    Build (Arrival T L) := do
  let names ← endOrder rules w s p base.locals.length
  names.foldlM (fun a name => do
    let d ← clean rules w a.after p [name]
    return {a with cleanup := a.cleanup ++ d.cleanup ++ [.endLocal name], after := d.after.removeLocal name})
    (Arrival.mk s [] s)

def branchFlow (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L) (p c tag : String) :
    Build (Flow T L) := do
  let .facts fs ← RuleSite.one .source (p ++ "." ++ tag) "arm facts" ⟨.arm c tag p,w,s⟩ rules
    | return ← RuleSite.modelError .source p "arm facts"
  return applySource K w s.flow (.facts fs)

def bindName (rules : SourceRules T L) (w : World) (s : Context T L) (p x : String) : Build Unit :=
  RuleSite.check .source p ["initialized local"] ⟨.bind x,w,s⟩ rules

inductive EdgeValue (T : Type) where
  | known (t : T)
  | arbitrary
  | unknown

-- Source provenance does not change the Core type of a snapshot.
class JoinOps (T L : Type) where
  scope : List (String × L) → List (String × L) → T → EdgeValue T
  inferable : World → List (String × L) → T → Bool
  refl : T → T
  arbitrary : L → L
  unknown : L → L
  exitEvidence : List (String × L) → List (String × L) → List (T × String) → List (T × Bool × L)
  renameTerm : (String → String) → T → T
  renameSort : (String → String) → L → L

def markSnapshots [JoinOps T L] (flow : Flow T L) (ls : List (Listed T))
    (unknown constrained : List String) : Flow T L :=
  {flow with logic := flow.logic.map fun (x,a) =>
    if unknown.contains x then (x,JoinOps.unknown (T := T) a)
    else if !constrained.contains x && ls.any (fun v => v.var == x && v.value.isNone)
      then (x,JoinOps.arbitrary (T := T) a)
    else (x,a)}

-- spec: values.open.join
-- Compare the same projection on all incoming paths. A moved parent
-- requires the whole subtree to end. Otherwise descend only as far as
-- the open fields, in the product's declaration order.
private def joinParts (K : Logic T L) (w : World) (p x : String) :
    Nat → List String → CTy T L → Content T L → List (Content T L) →
    Arrival T L → Build (Arrival T L)
  | 0, _, _, _, _, _ => .blocked (Node.at .source p "values.open.join") "field join depth"
  | fuel+1, fs, ty, here, others, a => do
    if let .moved := here then return a
    let gone := others.any fun c => match c with | .moved => true | _ => false
    if !gone && !others.any isPartial then return a
    let setPart := fun (s : Flow T L) c =>
      match s.lookup x with
      | some l => (s.setContent x (changePart l.content fs c)).forget (fieldPath x fs)
      | none => s
    let clear := fun (edge : Arrival T L) =>
      {edge with cleanup := edge.cleanup ++ [.clear (projected x fs)], after := setPart edge.after .moved}
    if gone then
      if w.containsLinear ty then return ← .reject (Node.at .source p "types.class.discard")
      if let .whole _ := here then
        if !w.cleanup ty then return clear a
        if let .named t [] [] [] := ty then
          let after := setPart a.after .moved
          let action := Cleanup.drop (fieldPath x fs) {target := glue t,before := a.after,after}
          return {a with cleanup := a.cleanup ++ [action], after}
    let some (fields,false) := openFields K w ⟨ty,.owned,here⟩
      | return ← .blocked (Node.at .source p "values.open.join") "unsupported product join"
    let mut edge := a
    if let .whole _ := here then
      edge := {a with cleanup := a.cleanup ++ [.unpack (projected x fs)],
                      after := setPart a.after (.opened fields false)}
    for (f,t,c) in fields do
      let incoming := if gone then [.moved] else others.filterMap fun other => do
        let .opened parts _ := other | none
        (parts.lookup f).map Prod.snd
      edge ← joinParts K w p x fuel (fs ++ [f]) t c incoming edge
    return if gone then clear edge else edge

private def alignFields (K : Logic T L) (w : World) (p : String)
    (base : Flow T L) (edges : At (Flow T L)) (edge : Arrival T L) : Build (Arrival T L) := do
  let mut a := edge
  for (x,l) in base.locals.reverse do
    let pol := policy w base x l
    if pol.home = .freeLocal && pol.duty = .supplied && !w.containsLinear l.ty then
      let some cs := arrivalContents edges x | continue
      if differingPartialShapes cs then
        let some localDecl := a.after.lookup x | continue
        a ← joinParts K w p x 64 [] l.ty localDecl.content cs a
  return a

-- The shared fragment has fixed field types. A retained term needs
-- no binder, while a fresh leaf gets its snapshot in declaration order.
def shapedTypes (K : Logic T L) (base : State T L) (shaped : List (String × Content T L)) :
    List (String × L) :=
  shaped.flatMap fun (x,c) =>
    ((c.wholePaths .bool []).zip (c.wholeLeaves .bool)).filterMap fun ((fields,ty),t,_) =>
      let n := base.leafName x fields
      if t = K.var n then some (n,K.snap ty) else none

def reconcile [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String) (site : JoinState.Site)
    (old : Context T L) (edges : At (Flow T L)) (writes : WrittenPlaces) : Build (JoinSummary T L) := do
  let s := old.flow
  let node := Node.at .source p "values.open.join"
  let prepared ← edges.mapM fun (tag,t) => do
    let a ← leaveArm rules w (p ++ "." ++ tag) s t
    let b ← if site != .top then alignFields K w p s edges a else pure a
    return (tag,b)
  let edges := prepared.map fun (tag,a) => (tag,a.after)
  if partialJoinMismatch refusedPartialJoin w s edges then
    RuleSite.check .source p ["join agreement"] ⟨.join site edges,w,old⟩ rules
  let plainPartials := unavailablePlainPartials w s edges
  if site = .top && !plainPartials.isEmpty then
    return ← .reject (Node.at .core p "core.check.loop")
  let shaped := s.locals.filterMap fun (x,_) => (uniformPartial edges x).map (x, ·)
  if site == .top && !shaped.isEmpty then
    return ← .blocked node "partial loop arrival"
  let some seen := arrivingShapes w s edges
    | return ← .blocked node "partial arrival"
  if site = .top && seen.any (fun (_,_,ss) => mixed ss) then
    return ← .reject (Node.at .core p "core.check.loop")
  RuleSite.check .source p ["holds at exit"] ⟨.holdEdges edges,w,old⟩ rules
  let answers ← RuleSite.run .source p ["join agreement","unavailable locals"] ⟨.join site edges,w,old⟩ rules
  let some (.unavailable xs) := answers.lookup "unavailable locals"
    | return ← RuleSite.silent .source p "unavailable locals"
  let arrivals ← prepared.mapM fun (tag,a) => do
    let d ← clean rules w a.after (p ++ "." ++ tag) xs.reverse
    return (tag,{a with after := d.after,cleanup := a.cleanup ++ d.cleanup})
  let post := arrivals.map fun (tag,a) => (tag,a.after)
  if !s.locals.all (fun (x,l) =>
    if plainPartials.contains x then
      (arrivalContents post x).any (plainPartialJoin (policy w s x l))
    else match shaped.lookup x with
      | some c => (uniformPartial post x).any c.sameShape
      | none => match (shapes post x).bind (classify site (policy w s x l)) with
        | none => false
        | some sh => decide ((sh = .moved) ↔ x ∈ xs)) then
    return ← RuleSite.modelError .lower p "join arrivals after cleanup"
  let .roots roots ← RuleSite.one .source p "listed roots"
    ⟨.joinLocals (writes.map Prod.fst) (xs ++ shaped.map Prod.fst),w,old⟩ rules
    | return ← RuleSite.modelError .source p "listed roots"
  -- logic.facts.exits. Scope each edge before comparing. A failed
  -- comparison must not be used to justify a counterexample.
  let mut ls := []
  let mut params := []
  let mut args := []
  let mut unknown := []
  let mut constrained := []
  for v in listedAt p s writes roots do
    if site == .top then
      ls := v :: ls
      continue
    let read (edge : Flow T L) := do
      let ⟨_,_,.whole root⟩ ← edge.lookup v.place | none
      return v.fields.foldl (fun u f => K.part u (.field f)) root
    let compareAt (project : T → T) :=
      post.map fun (_,edge) => match read edge with
        | some t => JoinOps.scope s.logic edge.logic (project t)
        | none => EdgeValue.unknown
    let common := fun (values : List (EdgeValue T)) => do
      let .known t :: rest := values | none
      guard (rest.all fun | .known u => decide (u = t) | _ => false)
      return t
    let incomplete := fun (vs : List (EdgeValue T)) =>
      vs.isEmpty || vs.any (fun | .unknown => true | _ => false)
    let contents := compareAt id
    if let some t := common contents then
      if JoinOps.inferable w s.logic t then
        ls := {v with value := some t} :: ls
        continue
      unknown := v.var :: unknown
    ls := v :: ls
    if incomplete contents then
      unknown := v.var :: unknown
      continue
    let root := ((s.lookup v.place).map Local.ty).getD (.tuple [])
    let ty := v.fields.foldl (fun a f => stepTy (declarations K w) a (.field f)) root
    let .named name .. := ty | continue
    let some owner := w.records.lookup name | continue
    for (f,fieldTy) in owner.fields do
      let project := fun u => K.part u (.field f)
      let values := compareAt project
      let some rhs := common values | do
        if incomplete values || (match fieldTy with | .record _ => true | _ => false) then
          unknown := v.var :: unknown
        continue
      -- Every jump must instantiate the parameter with the actual field.
      -- If that would need a further proof, withhold counterexamples.
      unless post.all (fun (_,edge) => decide ((read edge).map project = some rhs)) do
        unknown := v.var :: unknown
        continue
      let some eq := K.eqAt s.logic (project (K.var v.var)) rhs | do
        unknown := v.var :: unknown
        continue
      constrained := v.var :: constrained
      params := (v.var ++ ".eq." ++ f,eq) :: params
      args := LArg.term (JoinOps.refl (L := L) rhs) :: args
  ls := ls.reverse
  let facts := h.needs.zipIdx.map fun (_,n) =>
    let x := h.needName n
    (x,Origin.before x)
  let entry := shaped.foldl (fun t (x,c) =>
    let read := fun edge fields => do
      let (_, .whole v) ← fieldAt K (declarations K w) edge x fields | none
      some v
    let contents := c.renameLeaves (fun fields =>
      match read s fields with
      | some old => if post.all (fun (_,edge) => read edge fields == some old)
                    then old else K.var (s.leafName x fields)
      | none => K.var (s.leafName x fields)) []
    let snapshots := shapedTypes K s [(x,contents)]
    ((t.setContent x contents).forget (path x)).addLogic snapshots)
    (enterFlow K (declarations K w) s ls xs)
  return {
    incoming := arrivals, unavailable := xs, listed := ls, params, args
    moved := xs.filter (fun x => arrivals.all fun (_,a) => moved a.after x)
    facts, entry := markSnapshots (entry.addLogic params) ls unknown constrained }

-- Evaluate children before packing. A saved operand is consumed exactly
-- once, even when its field occurs out of declaration order.
-- Keep the operand for the captured index separate from the proof of
-- its bound. The latter is selected against the call-entry context.
inductive CallOperand (T L : Type) where
  | ready (arg : Arg T L)
  | element (mode : Mode) (root slot : String) (index : T) (length : Nat) (literal : Option Nat)

inductive Construction (T L : Type) where
  | exchange (name : String) (ty : CTy T L) (place : Place T L) (value : Operand T L)
  | dropSaved (name target : String)
  | openPart (place : Place T L)
  | closePart (place : Place T L)
  | putPart (place : Place T L) (ty : CTy T L) (value : Operand T L)
      (old : Option (String × Option String))
  | borrowCall (x : String) (ty : CTy T L) (fn : String) (args : List (CallOperand T L))
      (entry : Flow T L) (needs : List (L × Option String)) (posts outputs : List String)
  | invoke (x : String) (ty : CTy T L) (fn : String) (arg : Operand T L) (result : String)
  | unpack (root : String)
  | save (x : String) (ty : CTy T L) (value : Operand T L)
  | record (x : String) (ty : CTy T L) (order : List String) (slots : List (String × Operand T L))
  | variant (x : String) (ty : CTy T L) (tag : String) (slots : List (Operand T L))

inductive Plan (T L : Type) where
  | absurd (flow : Flow T L) (proof : Option String)
  | prepare (steps : List (Construction T L)) (next : Plan T L)
  | done
  | ret (o : Operand T L) (exits : List (Cleanup T L)) (flow : Flow T L) (value : T)
      (proofs : Contract.Slots (Option String) := .omitted)
  | bind (x : String) (ty : CTy T L) (o : Operand T L) (next : Plan T L)
  | declare (x : String) (ty : CTy T L) (next : Plan T L)
  | store (steps : List (Construction T L)) (next : Plan T L)
  | bindCall (x : String) (ty : CTy T L) (c : Call T L) (o : Operand T L) (next : Plan T L)
  | prove (flow : Flow T L) (goal : L) (next : Plan T L) (byName : Option String := none) (binder : Option String := none)
  | call (c : Call T L) (o : Operand T L) (next : Plan T L)
  | result (c : Call T L) (o : Operand T L) (ty : CTy T L) (exits : List (Cleanup T L))
  | elements (c : Call T L) (base i j : String) (n : Nat) (next : Plan T L)
  | branch (c : String) (j : JoinSummary T L) (a b next : Plan T L)
  | tail (c : String) (a b : Plan T L)
  | matchPlace (arm : Plan T L) (cleanup : List (Cleanup T L)) (next : Plan T L)
  | matchEnum (op : Operand T L) (tag : String)
      (arms : List (String × Option (List String) × Plan T L)) (join : Option (JoinSummary T L))
      (next : Plan T L)
  | loop (head exit : JoinSummary T L) (body next : Plan T L)
  | transfer (way : Direction)
  | unpack (x : String) (k : Plan T L)


def src (p id : String) := Node.at .source p id

structure Selected (T L : Type) where
  ty : CTy T L
  op : Operand T L
  value : T
  after : Flow T L
  setup : Option (String ⊕ List (Construction T L)) := none

def Selected.wrap (a : Selected T L) (k : Plan T L) :=
  match a.setup with
  | none => k
  | some (.inl x) => .unpack x k
  | some (.inr steps) => .prepare steps k

def Selected.steps (a : Selected T L) : List (Construction T L) :=
  match a.setup with
    | none => []
    | some (.inl root) => [.unpack root]
    | some (.inr steps) => steps

def Selected.save (a : Selected T L) (x : String) : List (Construction T L) :=
  a.steps ++ [.save x a.ty a.op]

structure Children (T L : Type) where
  steps : List (Construction T L)
  slots : List (String × Operand T L)
  values : List (String × T)
  after : Flow T L
  indices : List (String × T)

def savedChild (w : World) (ty : CTy T L) (x : String) : Operand T L :=
  if w.copies ty then .copy (.loc x) else .move (.loc x)

def Children.prepend (rest : Children T L) (w : World) (field x : String) (a : Selected T L) : Children T L :=
  ⟨a.save x ++ rest.steps,(field,savedChild w a.ty x)::rest.slots,(field,a.value)::rest.values,rest.after,rest.indices⟩

def whole (rules : SourceRules T L) (w : World) (s : Context T L) (p x : String) :
    Build (CTy T L × Access × T) := do
  let n := Node.at .source p "values.place"
  match s.flow.lookup x with
  | some ⟨ty,m,.whole y⟩ => return (ty,m,y)
  | some ⟨_,_,.moved⟩ =>
    RuleSite.check .source p ["place availability"] ⟨.place x false,w,s⟩ rules
    RuleSite.modelError .source p "moved root permitted"
  | some ⟨_,_,c@(.opened ..)⟩ =>
    if c.partlyMoved then
      RuleSite.check .source p ["whole place"] ⟨.place x false,w,s⟩ rules
    Build.blocked n "packing an open place"
  | _ => .blocked n "unavailable projection"

def callResultName (p name : String) (s : Flow T L) : String :=
  freshSlot (name::s.names) ("$init." ++ p)

def callResultState (K : Logic T L) (p name : String) (ty : CTy T L) (s : Flow T L) : Flow T L :=
  let result := callResultName p name s
  (s.addLogic [(result,K.snap ty)]).addLocal name {ty,content := .whole (K.var result)}

private def resultOperand (K : Logic T L) (w : World) (p f : String) (arg : Selected T L) :
    Build (Selected T L) := do
  let some sig := w.functions.lookup f | return ← .blocked (src p "elab.decides") "callee"
  unless sig.needs.isEmpty && sig.finalEquals.isEmpty && sig.gives.isEmpty do
    return ← .blocked (src p "fn.contract.explicit") "nested call with contract"
  let ty : CTy T L := sig.result.core
  let x := "$call." ++ p
  let y := "$input." ++ p
  let result := callResultName p x arg.after
  let steps := arg.save y ++ [.invoke x ty f (savedChild w arg.ty y) result]
  return ⟨ty,savedChild w ty x,K.var result,arg.after.addLogic [(result,K.snap ty)],some (.inr steps)⟩

-- spec: values.modes.meaning
def canTake : Access → Bool
  | .owned | .lent true => true
  | _ => false

def selectLocal (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L)
    (p x : String) : Build (Selected T L) := do
    match s.flow.lookup x with
    | some ⟨ty,m,.whole y⟩ =>
      if !w.copies ty && !canTake m then
        return ← .reject (src p "values.modes.meaning")
      let ans ← RuleSite.run .source p ["value mode","local content"] ⟨.place x true,w,s⟩ rules
      let some effect := ans.lookup "local content" | return ← RuleSite.modelError .source p "local content"
      let after := applySource K w s.flow effect
      match ans.lookup "value mode" with
      | some .copy => return ⟨ty,.copy (.loc x),y,after,none⟩
      | some .move => return ⟨ty,.move (.loc x),y,after,none⟩
      | _ => return ← RuleSite.modelError .source p "value mode"
    | some ⟨_,_,.moved⟩ =>
      RuleSite.check .source p ["place availability"] ⟨.place x true,w,s⟩ rules
      Build.blocked (src p "values.modes.bare") "unavailable projection"
    | some ⟨_,_,.opened ..⟩ => do
      discard (whole rules w s p x)
      Build.blocked (src p "values.open.close") "packing an open place"
    | _ => .blocked (src p "values.modes.bare") "unavailable projection"

-- Focus each field rule on its immediate owner. Rebuild the ancestors
-- only for a move or store, so a read never opens an enclosing place.
structure Focus (T L : Type) where
  ty : CTy T L
  old : Content T L
  root : Content T L
  copied : Bool := false
  before : List (Construction T L) := []
  after : List (Construction T L) := []

def focused (s : Context T L) (owner : Local T L) : Context T L :=
  {s with flow := s.flow.addLocal "$owner" owner}

def focus (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L)
    (p : String) (dest : Option T) (place : Place T L) (owner : Local T L)
    (fields : List String) : Build (Focus T L) := do
  let f::tail := fields | return ← RuleSite.modelError .source p "empty field path"
  let some (parts,obligation) := openFields K w owner
    | return ← .blocked (src p "values.open.move") "unavailable field owner"
  let some (ty,c) := parts.lookup f | return ← RuleSite.modelError .source p "typed field path"
  let here := focused s owner
  let input := {node := .field "$owner" f,world := w,old := here : SourceInput T L}
  let child ← match tail with
    | [] => do
      if dest.isNone then
        match c with
        | .moved => RuleSite.check .source p ["initialized field"] input rules
        | .opened .. => discard (whole rules w (focused s ⟨ty,owner.access,c⟩) p "$owner")
        | _ => pure ()
        let answers ← RuleSite.run .source p ["field mode","owned field access","local content"] input rules
        match answers.lookup "field mode", answers.lookup "local content" with
        | some .copy, some .preserve => pure ({ty,old := c,root := c,copied := true} : Focus T L)
        | some .move, some (.openAfterMove _ _) => pure {ty,old := c,root := .moved}
        | _,_ => RuleSite.modelError .source p "nested field mode"
      else
        if let .moved := c then
          RuleSite.check .source p ["moved field destination"] ⟨.assignField "$owner" f,w,here⟩ rules
        pure ({ty,old := c,root := dest.elim .moved Content.whole} : Focus T L)
    | _::_ => do
      if let .moved := c then RuleSite.check .source p ["initialized field"] input rules
      focus K rules w s p dest (.field place f) ⟨ty,owner.access,c⟩ tail
  if child.copied then return child
  if !canTake owner.access then return ← .reject (src p "values.modes.meaning")
  if dest.isNone && !tail.isEmpty then RuleSite.check .source p ["owned field access"] input rules
  let before := match owner.content with
    | .whole _ => Construction.openPart place :: child.before
    | _ => child.before
  let updated := parts.map fun (name,t,old) => (name,t,if name == f then child.root else old)
  if dest.isSome then
    let values := updated.mapM fun (name,_,part) =>
      match part with | .whole v => some (name,v) | _ => none
    if let some vs := values then
      return {child with before,root := .whole (K.struct owner.ty vs),after := child.after ++ [.closePart place]}
  return {child with before,root := .opened updated obligation}
termination_by structural fields

private def dropOnReplace (w : World) (ty : CTy T L) : Option String :=
  match ty with
  | .named t [] [] [] => if w.cleanup ty then some (glue t) else none
  | _ => none

-- Core replace requires a whole destination. Split the saved RHS along
-- the open nodes of the old value. Each initialized leaf is exchanged
-- into a slot, each moved leaf is filled, and all packs precede any drop.
private def displaced (p : String) (path : List String) :=
  "$old." ++ p ++ "." ++ String.intercalate "." path

mutual
private def refill (w : World) (p : String) (dest rhs : Place T L) (path : List String)
    (ty : CTy T L) (old : Content T L) : Build (List (Construction T L)) := do
  let op := if w.copies ty then Operand.copy rhs else Operand.move rhs
  match old with
  | .moved => return [.putPart dest ty op none]
  | .whole _ => return [.exchange (displaced p path) ty dest op]
  | .opened fields _ =>
    let parts ← refillFields w p dest rhs path fields
    return [.openPart rhs] ++ parts ++ [.closePart dest]
  | _ => .blocked (src p "values.open.assign") "assignment to non-record open content"
termination_by structural old

private def refillFields (w : World) (p : String) (dest rhs : Place T L) (path : List String) :
    List (String × CTy T L × Content T L) → Build (List (Construction T L))
  | [] => pure []
  | (f,ty,c)::rest => do
    let steps ← refill w p (.field dest f) (.field rhs f) (path ++ [f]) ty c
    return steps ++ (← refillFields w p dest rhs path rest)
termination_by structural fields => fields
end

private def storeSteps (w : World) (p : String) (v : Selected T L) (place : Place T L)
    (a : Focus T L) : Build (List (Construction T L)) := do
  let put := fun op old => Construction.putPart place a.ty op old
  match a.old with
  | .moved => return v.steps ++ a.before ++ [put v.op none] ++ a.after
  | .whole _ =>
    let old := some ("$old." ++ p,dropOnReplace w a.ty)
    return v.steps ++ a.before ++ [put v.op old] ++ a.after
  | .opened .. =>
    let rhs := "$rhs." ++ p
    let replacements ← refill w p place (.loc rhs) [] a.ty a.old
    let drops := (partDrops w a.ty a.old).map fun (fields,target) =>
      Construction.dropSaved (displaced p fields) target
    return v.save rhs ++ a.before ++ replacements ++ a.after ++ drops
  | _ => .blocked (src p "values.open.assign") "assignment to non-record open content"

-- spec: values.exclusive.fields
def overlappingArguments (a b : String × List String) : Bool :=
  a.1 == b.1 && (a.2.isPrefixOf b.2 || b.2.isPrefixOf a.2)

-- spec: values.exclusive
def checkArguments (p : String) : List (Mode × Atom) → Build Unit
  | [] => pure ()
  | (m,a)::rest => do
    if let some left := a.placePath then
      for (n,b) in rest do
        if let some right := b.placePath then
          if m != .val && n != .val && (m == .mut || n == .mut) then
            -- Two elements require a separation proof for the saved
            -- indices. A borrow of their whole owner still overlaps.
            if let (.indexed ..,.indexed ..) := (a,b) then continue
            if overlappingArguments left right then
              return ← .reject (src p "values.exclusive")
            if left.1 == right.1 then Build.act (src p "values.exclusive.fields") ()
    checkArguments p rest

-- Walk the original content without selecting a by-value operand.
def borrowedType (K : Logic T L) (rules : SourceRules T L) (w : World)
    (s : Context T L) (p : String) (l : Local T L) : List String → Build (CTy T L)
  | [] => do
    discard (whole rules w (focused s l) p "$owner")
    return l.ty
  | f::fs => do
    let some (parts,_) := openFields K w l
      | return ← .blocked (src p "values.open.use") "unavailable borrowed parent"
    let some (ty,c) := parts.lookup f | return ← RuleSite.modelError .source p "borrowed field"
    if let .moved := c then
      RuleSite.check .source p ["initialized field"] ⟨.field "$owner" f,w,focused s l⟩ rules
    borrowedType K rules w s p ⟨ty,l.access,c⟩ fs

-- A partial parent stays open. Update only the whole subtree reached
-- by the borrow, leaving holes in its siblings untouched.
def writeBorrow (K : Logic T L) (w : World) (value : T) (ty : CTy T L)
    (c : Content T L) (fs : List String) : Content T L :=
  match c,fs with
  | .whole old,_ => .whole (withPath K (declarations K w) ty old (fs.map RProj.field) value)
  | .opened parts debt,f::rest =>
    .opened (parts.map fun (g,u,v) =>
      (g,u,if g == f then writeBorrow K w value u v rest else v)) debt
  | _,_ => c
termination_by structural fs

-- spec: values.exclusive.extent
-- Values were saved in written order. Check all places in the same
-- entry state, then accumulate the pairwise disjoint mutable outputs.
def passArguments [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World)
    (s : Context T L) (p : String) (actuals : List (Mode × Atom)) (saved : List (Operand T L) := [])
    (indices : List (String × T) := []) :
    Build (List (CallOperand T L) × Flow T L) := do
  let mut captured := indices
  checkArguments p actuals
  Build.act (src p "values.exclusive") ()
  Build.act (src p "values.exclusive.extent") ()
  let mut values := saved
  let mut args := []
  let mut flow := s.flow
  for (mode,a) in actuals do
    if mode == .val then
      let op::tail := values | return ← RuleSite.modelError .source p "missing saved argument"
      values := tail
      args := .ready (.val op) :: args
    else
      let some (x,fs) := a.placePath
        | return ← .blocked (src p "values.modes.meaning") "borrow of non-place"
      let some l := s.flow.lookup x | return ← RuleSite.modelError .source p "borrow root"
      if mode == .mut then
        match l.access with
        | .owned =>
          unless (s.binding x).mutable do return ← .reject (src p "values.local")
          Build.act (src p "values.local") ()
        | .lent true => pure ()
        | _ => return ← .reject (src p "values.modes.meaning")
      if let .moved := l.content then discard (whole rules w s p x)
      if let .indexed _ i := a then
        let (slot,idx)::tail := captured | return ← RuleSite.modelError .source p "index snapshot"
        captured := tail
        let (.array ty (.lit n),_,_) ← whole rules w s p x
          | return ← .blocked (src p "elab.element") "non-array indexed argument"
        Build.act (src p "values.modes.meaning") ()
        let literal := match i with | .literal k => some k | _ => none
        args := .element mode x slot idx n literal :: args
        if mode == .mut then
          let some ⟨_,_,.whole old⟩ := flow.lookup x | return ← RuleSite.modelError .source p "array output"
          let name := freshSlot flow.names ("$arg." ++ p ++ "." ++ toString args.length)
          let place := (path x).push (.elem idx)
          let next := withPath K (declarations K w) l.ty old place.path (K.var name)
          flow := ((flow.setContent x (.whole next)).forget place).addLogic [(name,JoinOps.arbitrary (T := T) (K.snap ty))]
        continue
      let ty ← borrowedType K rules w s p l fs
      Build.act (src p "values.modes.meaning") ()
      if mode == .shr then
        args := .ready (.shr (projected x fs)) :: args
      else
        let some ⟨_,_,old⟩ := flow.lookup x
          | return ← RuleSite.modelError .source p "borrow output"
        let name := freshSlot flow.names ("$arg." ++ p ++ "." ++ toString args.length)
        let place := fieldPath x fs
        let updated := writeBorrow K w (K.var name) l.ty old fs
        flow := ((flow.setContent x updated).forget place).addLogic [(name,JoinOps.arbitrary (T := T) (K.snap ty))]
        args := .ready (.mut (projected x fs)) :: args
  return (args.reverse,flow)

-- Read the fixed projection in the requested version of the owner.
def readBorrow (K : Logic T L) (w : World) (flow : Flow T L) (a : Atom) : Option T := do
  let (x,fs) ← a.placePath
  let owner ← flow.lookup x
  let part ← fs.foldlM (fun l f => do
    let (fields,_) ← openFields K w l
    let (ty,c) ← fields.lookup f
    pure (Local.mk ty l.access c)) owner
  let .whole v := part.content | none
  return v

def contractSlots (site : String → Node) (names : List String) (slots : Contract.Slots α) :
    Build (List (Option α)) :=
  match Contract.align names slots with
  | .ok xs => pure xs
  | .error rule => .reject (site rule)

-- spec: fn.contract.discharge fn.contract.final
def instantiateCall (K : Logic T L) (w : World) (p : String) (h : Header)
    (entry after : Flow T L) (args : List Atom) (values : List (String × T))
    (proofs : Contract.Arguments) (result : String) :
    Build (List (L × Option String) × List String × Flow T L) := do
  let sig := h.sig K
  let inputs ← contractSlots (src p) (sig.needs.map (·.name)) proofs.needs
  let outputs ← contractSlots (src p) (sig.gives.map Prod.fst) proofs.gives
  unless proofs.gives.values.Nodup do return ← .reject (src p "fn.contract.scope")
  if sig.needs.isEmpty && sig.gives.isEmpty then return ([],[],after)
  let mut inst : Inst T L := {}
  let mut saved := values
  for ((name,m,_),a) in h.params.zip args do
    if m == .val then
      let (_,v)::tail := saved | return ← RuleSite.modelError .source p "saved value"
      inst := inst.bind name v
      saved := tail
    else
      let some old := readBorrow K w entry a | return ← .blocked (src p "fn.contract.discharge") "borrow snapshot"
      inst := inst.bind name old
      if m == .mut then
        let some v := readBorrow K w after a | return ← RuleSite.modelError .source p "fresh output"
        inst := inst.bind (finalName name) v
  let goals := (sig.needs.zip inputs).map fun (q,proof) => (K.subst inst q.ty, proof.join)
  let post := inst.bind sig.result (K.var result)
  let facts := (sig.gives.zip outputs).zipIdx.map fun (((_,a),name),i) =>
    (name.getD ("$post." ++ p ++ "." ++ toString i),K.subst post a)
  let names := facts.map Prod.fst
  unless names.Nodup && names.all (fun x => !after.names.contains x && x != result) do
    return ← RuleSite.modelError .source p "result proof binder not fresh"
  if !goals.isEmpty then Build.act (src p "fn.contract.discharge") ()
  if !h.finalEquals.isEmpty then Build.act (src p "fn.contract.final") ()
  return (goals,names,after.addLogic facts)

mutual
def select [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L) (p : String)
    (a : Atom) : Build (Selected T L) := do
  match a with
  | .unit | .num .. | .bool _ =>
    let .literal ty v ← RuleSite.one .source p "Core literal" ⟨.literal a,w,s⟩ rules
      | return ← RuleSite.modelError .source p "Core literal"
    return ⟨ty.core,.const v,K.const v,s.flow,none⟩
  | .writeIndex x n result =>
    RuleSite.check .source p ["assignment permitted"] ⟨.assignLocal x,w,s⟩ rules
    let some l := s.flow.lookup x | return ← RuleSite.modelError .source p "index destination"
    let c := Const.int n 64 false true
    let rhs : Selected T L := ⟨Ty.word.core,.const c,K.const c,s.flow,none⟩
    let steps ← storeSteps w p rhs (.loc x) {ty := l.ty,old := l.content,root := .whole rhs.value}
    let flow := (s.flow.setContent x (.whole rhs.value)).forget (path x)
    let selected ← select K rules w {s with flow} (p ++ ".tail") result
    return {selected with setup := some (.inr (steps ++ selected.steps))}
  | .localVar x => selectLocal K rules w s p x
  | .passing f ms args proofs =>
    let some sig := w.functions.lookup f | return ← RuleSite.modelError .source p "callee"
    let children ← evaluateArgs K rules w s p ms args
    if !children.indices.isEmpty && (!sig.needs.isEmpty || !sig.finalEquals.isEmpty || !sig.gives.isEmpty) then
      return ← .blocked (src p "fn.contract.discharge") "indexed contract outside swap fragment"
    let (actuals,after) ← passArguments K rules w {s with flow := children.after} p
      (ms.zip args) (children.slots.map Prod.snd) children.indices
    let ty : CTy T L := sig.result.core
    let x := "$call." ++ p
    let outputs := (after.logic.drop children.after.logic.length).map Prod.fst
    let result := callResultName p x after
    let (needs,posts,after) ← instantiateCall K w p sig children.after after args children.values {proofs with needs := proofs.needs.rename s.proofName} result
    let steps := children.steps ++ [.borrowCall x ty f actuals children.after needs posts (outputs ++ [result])]
    let valueType := if sig.comparison.isSome then
        let inst := (sig.params.zip children.values).foldl
          (fun σ pair => σ.bind pair.1.1 pair.2.2) ({} : Inst T L)
        K.resultTy (sig.sig K) inst ty
      else JoinOps.arbitrary (T := T) (K.snap ty)
    return ⟨ty,savedChild w ty x,K.var result,after.addLogic [(result,valueType)],some (.inr steps)⟩
  | .applied f x => resultOperand K w p f (← selectLocal K rules w s (p ++ ".input") x)
  | .callValue f arg => resultOperand K w p f (← select K rules w s (p ++ ".input") arg)
  | .nested x fs =>
    let some owner := s.flow.lookup x | return ← RuleSite.modelError .source p "typed root"
    if let .moved := owner.content then discard (whole rules w s p x)
    let a ← focus K rules w s p none (.loc x) owner fs
    let .whole z := a.old | return ← RuleSite.modelError .source p "unavailable field permitted"
    if a.copied then return ⟨a.ty,.copy (projected x fs),z,s.flow,none⟩
    let flow := (s.flow.setContent x a.root).forget (fieldPath x fs)
    return ⟨a.ty,.move (projected x fs),z,flow,some (.inr a.before)⟩
  | .field x f =>
    let some owner := s.flow.lookup x | return ← .blocked (src p "types.struct") "field owner"
    let some (fs,_) := openFields K w owner
      | do
        discard (whole rules w s p x)
        return ← .blocked (src p "types.struct") "fields"
    let some (u,c) := fs.lookup f | return ← .blocked (src p "types.struct") "field"
    let z ← match c with
      | .whole t => pure t
      | .moved =>
        RuleSite.check .source p ["initialized field"] ⟨.field x f,w,s⟩ rules
        RuleSite.modelError .source p "moved field permitted"
      | _ => do
        discard (whole rules w (focused s ⟨u,owner.access,c⟩) p "$owner")
        RuleSite.modelError .source p "partial field permitted"
    let ans ← RuleSite.run .source p ["field mode","owned field access","local content"] ⟨.field x f,w,s⟩ rules
    let some effect := ans.lookup "local content" | return ← RuleSite.modelError .source p "local content"
    let post := applySource K w s.flow effect
    if ans.lookup "field mode" = some .copy then
      return ⟨u,.copy (.field (.loc x) f),z,post,none⟩
    if ans.lookup "field mode" != some .move then
      return ← RuleSite.modelError .source p "field mode"
    if !canTake owner.access then return ← .reject (src p "values.modes.meaning")
    let unpack := match owner.content with | .whole _ => some x | _ => none
    return ⟨u,.move (.field (.loc x) f),z,post,unpack.map Sum.inl⟩
  | .record t fs =>
    let some d := w.records.lookup t | return ← RuleSite.modelError .source p "typed record"
    let children ← selectFields K rules w s p fs
    let order := d.fields.map Prod.fst
    let some values := order.mapM (fun f => (children.values.lookup f).map (f,·))
      | return ← RuleSite.modelError .source p "typed fields"
    let ty : CTy T L := (Ty.record t).core
    let x := "$value." ++ p
    let steps := children.steps ++ [.record x ty order children.slots]
    return ⟨ty,savedChild w ty x,K.struct ty values,children.after,some (.inr steps)⟩
  | .variant t tag args =>
    let children ← selectArgs K rules w s p args
    let ty : CTy T L := (Ty.enumType t).core
    let x := "$value." ++ p
    let steps := children.steps ++ [.variant x ty tag (children.slots.map Prod.snd)]
    return ⟨ty,savedChild w ty x,K.variant ty tag (children.values.map Prod.snd),children.after,some (.inr steps)⟩
  | _ => .blocked (src p "elab.decides") "operand"
termination_by structural a

def evaluateArgs [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World)
    (s : Context T L) (p : String) (ms : List Mode) : List Atom → Build (Children T L)
  | [] => pure ⟨[],[],[],s.flow,[]⟩
  | a::xs => do
    let m::modes := ms | return ← RuleSite.modelError .source p "argument count"
    if let .indexed _ i := a then
      if m == .val then return ← .blocked (src p "values.element.move") "by-value element"
      let slot := "$index." ++ p
      let (op,v) ← match i with
        | .literal n =>
          let c := Const.int n 64 false true
          pure (Operand.const c,K.const c)
        | .localVar i => do
          let (_,_,v) ← whole rules w s p i
          pure (.copy (.loc i),v)
      let rest ← evaluateArgs K rules w s (p ++ ".next") modes xs
      return {rest with
        steps := .save slot Ty.word.core op :: rest.steps
        indices := (slot,K.indexModel 64 v)::rest.indices}
    if m != .val then return ← evaluateArgs K rules w s (p ++ ".next") modes xs
    let q := p ++ ".arg"
    let child ← select K rules w s q a
    let rest ← evaluateArgs K rules w {s with flow := child.after} (p ++ ".next") modes xs
    return rest.prepend w "" ("$arg." ++ q) child
termination_by structural children => children

def selectFields [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L) (p : String) :
    List (String × Atom) → Build (Children T L)
  | [] => pure ⟨[],[],[],s.flow,[]⟩
  | (f,a)::fs => do
    let q := p ++ ".field." ++ f
    let child ← select K rules w s q a
    let rest ← selectFields K rules w {s with flow := child.after} p fs
    return rest.prepend w f ("$child." ++ q) child
termination_by structural children => children

def selectArgs [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L) (p : String) :
    List Atom → Build (Children T L)
  | [] => pure ⟨[],[],[],s.flow,[]⟩
  | a::xs => do
    let q := p ++ ".arg"
    let child ← select K rules w s q a
    let rest ← selectArgs K rules w {s with flow := child.after} (p ++ ".next") xs
    return rest.prepend w "" ("$child." ++ q) child
termination_by structural children => children
end

abbrev Source (T L : Type) := Context T L → Build (Plan T L × Context T L)

def bodyTransfers (p : String) (s : Context T L) : List (Transfer T L) :=
  if s.live then ⟨.again,p ++ ".fall",s.flow,s.bindings⟩ :: s.transfers else s.transfers

-- The loop head includes the first entry and every back edge. Each
-- history can broaden from the entry's value to "on some paths" once.
def loopBody (p : String) (body : Source T L) (base : Context T L) :
    Nat → Context T L → Build (Plan T L × List (Transfer T L))
  | 0, _ => .blocked (src p "values.local") "loop assignment history"
  | fuel+1, start => do
    let (plan,out) ← body start
    let incoming := bodyTransfers p out
    let backs := incoming.filter (fun t => t.way == .again)
    let bindings := joinedBindings base (base.bindings :: backs.map Transfer.bindings)
    if bindings == start.bindings then return (plan,incoming)
    loopBody p body base fuel {start with bindings}

private def subjects : Need → List String
  | .conj a b | .disj a b | .imp a b => subjects a ++ subjects b
  | .neg a => subjects a
  | .above x _ | .equal x _ | .equalU32 x _ | .bound x _ => [x]
  | .same x y | .apart x y | .lt x y => [x,y]
  | .falseProp => []

private def proofGoal (K : Logic T L) (rules : SourceRules T L) (w : World)
    (s : Context T L) (p : String) (q : Need) : Build L := do
    let vars := (subjects q).eraseDups
    let mut inst : Inst T L := {}
    let mut params : Params := []
    for x in vars do
      let v ← selectLocal K rules w s p x
      let ty ← match v.ty with
        | .int w signed size => pure (Ty.int w signed size)
        | .bool => pure Ty.bool
        | .tuple [] => pure Ty.unit
        | _ => Build.blocked (src p "logic.prove") "non-scalar proof"
      params := (x,.val,ty)::params
      inst := inst.bind x v.value
    return K.subst inst (q.prop K params)

-- spec: logic.kept, logic.kept.loop
-- A join carries a proof only when each edge supplies the template at
-- that edge's versions. Never ask hole search to repair a stale proof.
private def carryKept (K : Logic T L) (rules : SourceRules T L) (w : World)
    (p : String) (s : Context T L) (edges : At (Flow T L))
    (histories : List (List (String × Binding))) (j : JoinSummary T L)
    (top : Option (List String) := none) :
    Build (JoinSummary T L × List (String × Binding)) := do
  let mut out := j
  let mut bindings := joinedBindings s histories
  for (x,b) in s.bindings do
    if let some (q,old) := b.kept then
      let changed := histories.any fun bs => ((bs.lookup x).bind Binding.kept) != b.kept
      if b.mutable && (top.map (·.contains x)).getD changed then
        let mut ok := true
        let mut args := []
        for ((tag,flow),bs) in edges.zip histories do
          let name := (((bs.lookup x).bind Binding.kept).map Prod.snd).getD old
          let goal ← proofGoal K rules w {s with flow, bindings := bs} p q
          if flow.logic.lookup name != some goal then ok := false
          args := (tag,(out.edgeArgs.lookup tag).getD [] ++ [LArg.term (K.var name)]) :: args
        if ok then
          let name := "$kept." ++ p ++ "." ++ x
          let goal ← proofGoal K rules w {s with flow := j.entry} p q
          out := {out with params := out.params ++ [(name,goal)], edgeArgs := args,
                           entry := out.entry.addLogic [(name,goal)]}
          bindings := bindings.map fun (y,v) =>
            (y,if x == y then {v with kept := some (q,name)} else v)
        else if top.isSome then return ← .reject (src p "logic.kept.loop")
  return (out,bindings)

-- spec: logic.facts.exits
-- Each edge supplies its own evidence. Compare the propositions after
-- naming the current, whole contents by their join parameters.
private def carryExits [JoinOps T L] (p : String) (edges : At (Flow T L))
    (j : JoinSummary T L) : JoinSummary T L := Id.run do
  let arrivals := edges.map fun (tag,edge) =>
    let names := j.listed.filterMap fun v => do
      guard v.fields.isEmpty
      let .whole t := (← edge.lookup v.place).content | none
      return (t,v.var)
    (tag,JoinOps.exitEvidence j.entry.logic edge.logic names)
  let (_,first) :: _ := arrivals | return j
  let mut out := j
  -- Keep the polarity of the source proposition. The false arm of
  -- n >= k proves n < k in Core, but its source fact is !(n >= k).
  for (_,negative,goal) in first do
    let exitPrefix := if negative then "$exitFact.neg." else "$exitFact.pos."
    if out.entry.logic.any (fun e => e.1.startsWith exitPrefix && decide (e.2 = goal)) then continue
    let some args := arrivals.mapM (fun (tag,choices) => do
      let (proof,_) ← choices.find? fun e => e.2.1 == negative && decide (e.2.2 = goal)
      return (tag,(out.edgeArgs.lookup tag).getD [] ++ [LArg.term proof])) | continue
    let name := exitPrefix ++ p ++ "." ++ toString out.params.length
    out := {out with params := out.params ++ [(name,goal)], edgeArgs := args,
                     entry := out.entry.addLogic [(name,goal)]}
  return out

-- spec: fn.contract.tail.branches
-- Transfer the entire proof list or none of it. The first arriving
-- branch in source order supplies the labels, independently of Core's
-- variant order. Each jump passes the actual proof from its own call.
private def carryTail [JoinOps T L] (K : Logic T L) (p : String) (edges : At (Option (TailEntries L)))
    (j : JoinSummary T L) : Build (JoinSummary T L) := do
  let offered := edges.filterMap fun (tag,t) => t.map (tag,·)
  let (_,head)::rest := offered | return j
  let first := rest.foldl (fun old e => if e.2.order < old.order then e.2 else old) head
  let some result := j.listed.find? (fun v => v.place == first.dst && v.fields.isEmpty)
    | return ← .blocked (src p "fn.contract.tail.branches") "unlisted branch value"
  let types := fun (t : TailEntries L) =>
    t.proofs.map fun (_,q) =>
      JoinOps.renameSort (T := T) (fun x => if x == t.result then result.var else x) q
  let goals := types first
  unless offered.length == edges.length && offered.all (fun (_,t) =>
      t.dst == first.dst && t.slots == first.slots && types t == goals) do
    if !first.slots.values.isEmpty then return ← .reject (src p "fn.contract.tail.branches")
    return j
  let bindings ← contractSlots (src p) first.labels first.slots
  unless first.slots.values.Nodup do return ← .reject (src p "fn.contract.scope")
  let mut out := j
  for ((goal,binder),i) in (goals.zip bindings).zipIdx do
    let name := binder.getD ("$tailFact." ++ p ++ "." ++ toString i)
    if out.entry.names.contains name then
      return ← .blocked (src p "fn.contract.scope") "shadowed tail output"
    let args ← offered.mapM fun (tag,t) => do
      let some (proof,_) := t.proofs[i]? | return ← RuleSite.modelError .source p "tail arity"
      return (tag,(out.edgeArgs.lookup tag).getD [] ++ [LArg.term (K.var proof)])
    out := {out with params := out.params ++ [(name,goal)], edgeArgs := args,
                     entry := out.entry.addLogic [(name,goal)]}
  return out

def joinEdges [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String) (s a b : Context T L) :
    Build (JoinSummary T L × Context T L) := do
  let changes := fun (q : Context T L) =>
    if q.live then q.writes.take (q.writes.length - s.writes.length) else []
  let edges := [("true",a),("false",b)].filterMap fun (tag,t) =>
    if t.live then some (tag,t.flow) else none
  let writes := changes a ++ changes b
  let j ← reconcile K rules w h p .ordinary s edges writes
  let bindingEdges := [a,b].filterMap fun t => if t.live then some t.bindings else none
  let (j,bindings) ← carryKept K rules w p s edges bindingEdges j
  let j := carryExits p edges j
  let j ← carryTail K p ([("true",a),("false",b)].filterMap fun (tag,t) =>
    if t.live then some (tag,t.tailEntries) else none) j
  return (j,{s with flow := j.entry, joined := j.unavailable, writes := j.listed.map (fun v => (v.place,v.fields)) ++ s.writes,
                    bindings := bindings
                    transfers := a.transfers ++ b.transfers ++ s.transfers})

def scalarCallType (w : World) (p f : String) (initializer : Bool) : Build (CTy T L) := do
  let step := src p "elab.decides"
  let some sig := w.functions.lookup f | return ← .blocked step "callee"
  if !initializer && !scalar sig.result then
    return ← .blocked step "non-scalar result"
  if initializer && (!sig.needs.isEmpty || !sig.finalEquals.isEmpty || !sig.gives.isEmpty) then
    return ← .blocked step "call initializer outside scalar fragment"
  return sig.result.core

def indexedCall (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L)
    (p f x i j : String) : Build (Call T L × Nat) := do
  let step := src p "elab.decides"
  let (.array _ (.lit n),.lent true,_) ← whole rules w s p x | return ← .blocked step "array access"
  discard (whole rules w s p i)
  discard (whole rules w s p j)
  unless (w.functions.lookup f).isSome do return ← .blocked step "callee"
  let ans ← RuleSite.run .source p ["call content","call facts"] ⟨.indexedCall f x i j p,w,s⟩ rules
  let some content := ans.lookup "call content" | return ← RuleSite.modelError .source p "call content"
  let some (.facts facts) := ans.lookup "call facts" | return ← RuleSite.modelError .source p "call facts"
  let post := applySource K w (applySource K w s.flow content) (.facts facts)
  let names := (facts.drop 2).map Prod.fst
  return ({target := f,posts := names,before := s.flow,after := post},n)

-- Synthetic pattern roots cannot be spelled by a source identifier.
private def finishTemporary (rules : SourceRules T L) (w : World) (p root : String)
    (k : Source T L) : Source T L := fun s => do
  if !root.startsWith "$temporary." then return ← k s
  let edge ← clean rules w s.flow p [root]
  let (rest,out) ← k {s with flow := edge.after.removeLocal root}
  return (.matchPlace .done (edge.cleanup ++ [.endLocal root]) rest,out)

private def bindLetFields [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World)
    (root p : String) (k : Source T L) (s : Context T L) :
    List (String × String) → Build (Plan T L × Context T L)
  | [] => k s
  | (field,x)::rest => do
    let useSite := p ++ "." ++ field
    let value ← select K rules w s useSite (.field root field)
    bindName rules w {s with flow := value.after} useSite x
    let flow := value.after.addLocal x {ty := value.ty,content := .whole value.value}
    let (tail,after) ← bindLetFields K rules w root p k {s with flow} rest
    return (value.wrap (.bind x value.ty value.op tail),after)

private def enumBinders (ruleInput : SourceInput T L) (rules : SourceRules T L)
    (p : String) (pat : EnumPattern) : Build (Option (List String)) := do
  let answer ← RuleSite.one .source p "arm payload" ruleInput rules
  RuleSite.check .source p ["owned payload access"] ruleInput rules
  match answer with
  | .preserve => return none
  | .move =>
    return some (pat.positions.zipIdx.map fun (name,n) =>
      name.getD ("$ignored." ++ p ++ "." ++ toString n))
  | _ => RuleSite.modelError .source p "arm payload"

private def sourceEnum [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World)
    (h : Header) (p root : String) (s : Context T L) (arms : List (EnumPattern × Source T L))
    (next : Source T L) : Build (Plan T L × Context T L) := do
  -- Selecting the scrutinee as a value would try to move a borrowed
  -- enum before the reader has determined how the pattern binds it.
  if (s.flow.lookup root).any (fun l => l.access != .owned) then
    return ← .blocked (src p "values.match.move") "match pattern on borrowed place"
  let pick ← select K rules w s p (.localVar root)
  let .named name [] [] [] := pick.ty | return ← .blocked (src p "values.open.enum") "enum root type"
  let some decl := w.enums.lookup name | return ← .blocked (src p "values.open.enum") "enum declaration"
  -- RFC 0235. A copy alone cannot discharge a mixed linear enum.
  let linear := w.linearNames.contains name
  let allPlain := decl.variants.all fun (_,ts) =>
    ts.all fun t => !w.nonPlain (T := T) (L := L) t.core
  -- RFC 0239. The typed fragment admits only exhaustive, unguarded,
  -- explicitly named variants. Some [] consumes even a nullary arm.
  let endsToken := linear && !decl.variants.isEmpty &&
    decl.variants.all (fun (_,fields) => fields.isEmpty)
  let binds := endsToken || arms.any fun (pat,_) =>
    if linear && !allPlain then (pat.boundTypes w).any fun (_,t) => !w.copyTy t
    else !pat.names.isEmpty
  if linear && !binds && arms.any (fun (pat,_) => !pat.names.isEmpty) then
    return ← .blocked (src p "values.match.move") "copy payload without consuming a mixed enum"
  let tag := freshSlot s.flow.names ("$enum." ++ p)
  let mut plans := []
  let mut arrivals := []
  let mut written := []
  let mut histories := []
  let mut tails := []
  let mut transfers := s.transfers
  for (variant,fields) in decl.variants do
    let some (pat,arm) := arms.find? (fun a => a.1.variant == variant)
      | return ← RuleSite.modelError .source p "missing typed match arm"
    let site := p ++ "." ++ variant
    let binderList ← enumBinders ⟨.enumArm pick.ty (if linear then binds else !pat.names.isEmpty) binds,w,s⟩ rules site pat
    let entry := armState K s.flow pick.after pick.ty pick.value tag variant binderList (Ty.coreFields fields)
    -- Keep the Core binder list in variant order. Register ignored parts
    -- before the named locals, reversed for newest-first scope cleanup.
    let old := pick.after.locals.length
    let (named,ignored) := (entry.locals.drop old).partition fun e => pat.names.contains e.1
    let entry := {entry with locals := entry.locals.take old ++ ignored.reverse ++ named}
    let (plan,out) ← arm {s with flow := entry, transfers := []}
    plans := plans ++ [(variant,binderList,plan)]
    if out.live then
      arrivals := arrivals ++ [(variant,out.flow)]
      histories := histories ++ [out.bindings]
      tails := tails ++ [(variant,out.tailEntries)]
      written := written ++ out.writes.take (out.writes.length - s.writes.length)
    transfers := transfers ++ out.transfers
  if arrivals.isEmpty then
    return (.matchEnum pick.op tag plans none .done,{s with live := false, transfers})
  let join ← reconcile K rules w h p .ordinary s arrivals written
  let (join,bindings) ← carryKept K rules w p s arrivals histories join
  let join := carryExits p arrivals join
  let join ← carryTail K p tails join
  let updated := {s with
    flow := join.entry
    transfers := transfers
    joined := join.unavailable
    writes := join.listed.map (fun v => (v.place,v.fields)) ++ s.writes
    bindings := bindings}
  let (rest,out) ← next updated
  return (.matchEnum pick.op tag plans (some join) rest,out)

-- spec: logic.prove
-- A statement supplies evidence to the rest of this block. The generated
-- proof binder has no source spelling and expires with its scope.
private def establish (s : Context T L) (p : String) (goal : L) (byName : Option String)
    (k : Source T L) : Build (Plan T L × Context T L) := do
  let x := "$proved." ++ p
  let (rest,u) ← k {s with flow := s.flow.addLogic [(x,goal)]}
  return (.prove s.flow goal rest (byName.map s.proofName) (some x),u)

private def refreshProof (K : Logic T L) (rules : SourceRules T L) (w : World)
    (s : Context T L) (p x : String) (written : Option Need) (byName : Option String)
    (k : Source T L) : Build (Plan T L × Context T L) := do
  let b := s.binding x
  let some (q,_) := b.kept | return ← .blocked (src p "logic.kept") "not a proof binding"
  unless b.mutable do return ← .reject (src p "logic.kept")
  let goal ← proofGoal K rules w s p q
  if let some prop := written then
    unless (← proofGoal K rules w s p prop) == goal do return ← .reject (src p "logic.kept")
  let name := "$kept." ++ p
  let t := {s with flow := s.flow.addLogic [(name,goal)]}
  let (rest,u) ← k (t.setBinding x {b with kept := some (q,name)})
  return (.prove s.flow goal rest (byName.map s.proofName) (some name),u)

def sourceNode [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String)
    (node : Layer (Source T L)) : Source T L := fun s => do
  let step := src p "elab.decides"
  match node with
  | .done => return (.done,s)
  | .implicitReturn =>
    Build.stage (select K rules w s p .unit) fun v =>
    Build.stage (exits rules w p s.flow) fun cs =>
    pure (.ret v.op cs s.flow v.value,s)
  | .afterTerminal t _ => t s
  | .transfer d =>
    RuleSite.check .source p ["loop target"] ⟨.transfer d,w,s⟩ rules
    return (.transfer d,
      {s with live := false, transfers := ⟨d,p,s.flow,s.bindings⟩ :: s.transfers})
  | .loop paths body k =>
    let writes := paths.exit.getD []
    let .roots roots ← RuleSite.one .source p "loop writes" ⟨.loop (paths.top.map Prod.fst),w,s⟩ rules
      | return ← RuleSite.modelError .source p "loop writes"
    let top := p ++ ".head"
    let headWrites := paths.top.filter fun (x,_) =>
      roots.contains x && match s.flow.lookup x with | some ⟨_,_,.whole _⟩ => true | _ => false
    let names := (s.flow.locals.map Prod.fst).filter fun x => (headWrites.map Prod.fst).contains x
    let ls := listedAt top s.flow headWrites names
    let start := markSnapshots (enterFlow K (declarations K w) s.flow ls []) ls [] []
    let assigned := some (paths.top.map Prod.fst)
    let seed : JoinSummary T L := {incoming := [], unavailable := [], moved := [], facts := [], entry := start}
    let (seed,initial) ← carryKept K rules w top s [("entry",s.flow)] [s.bindings] seed assigned
    let base := {s with bindings := initial}
    let (b,ts) ← loopBody p body base (s.bindings.length + 1)
      {base with flow := seed.entry, inLoop := true, transfers := []}
    let backs := ("entry",s.flow) :: addressed .again ts
    let head ← reconcile K rules w h top .top s backs headWrites
    let histories := s.bindings :: (ts.filter fun t => t.way == .again).map Transfer.bindings
    let (head,_) ← carryKept K rules w top s backs histories head assigned
    let breaks := addressed .leave ts
    if breaks.isEmpty then
      let exit : JoinSummary T L := {incoming := [], unavailable := [], moved := [], facts := [], entry := s.flow}
      return (.loop head exit b .done,{s with live := false})
    let exit ← reconcile K rules w h (p ++ ".exit") .exit s breaks writes
    let histories := (ts.filter fun t => t.way == .leave).map Transfer.bindings
    let (exit,bindings) ← carryKept K rules w (p ++ ".exit") s breaks histories exit
    let exit := carryExits (p ++ ".exit") breaks exit
    let next := {s with
      flow := exit.entry
      joined := exit.unavailable
      writes := writes ++ s.writes
      bindings := bindings}
    let (rest,u) ← k next
    return (.loop head exit b rest,u)
  -- spec: logic.unreachable
  | .ret (.absurd proof) .omitted =>
    return (.absurd s.flow (proof.map s.proofName),{s with live := false})
  | .ret (.applied f x) .omitted =>
    Build.stage (scalarCallType w p f false) fun ty =>
    Build.stage (select K rules w s p (.localVar x)) fun a =>
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    Build.stage (exits rules w p a.after) fun cs =>
    pure (.result c a.op ty cs,{s with flow := a.after, live := false})
  | .ret (.callValue f arg) .omitted =>
    Build.stage (scalarCallType w p f false) fun ty =>
    Build.stage (select K rules w s p arg) fun a =>
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    Build.stage (exits rules w p a.after) fun cs =>
    pure (a.wrap (.result c a.op ty cs),{s with flow := a.after, live := false})
  | .ret a proofs =>
    Build.stage (select K rules w s p a) fun v =>
    Build.stage (exits rules w p v.after) fun cs =>
    pure (v.wrap (.ret v.op cs v.after v.value (proofs.rename s.proofName)),{s with flow := v.after, live := false})
  | .letPlace pat root k => do
    unless (s.flow.lookup root).any (fun l => l.access == .owned) do
      return ← .blocked (src p "ops.pat.let-place") "let pattern on borrowed place"
    let .preserve ← RuleSite.one .source p "ignored parts" ⟨.letPlace root pat,w,s⟩ rules
      | return ← RuleSite.modelError .source p "ignored parts"
    bindLetFields K rules w root p (finishTemporary rules w p root k) s pat.bindings
  | .bind x (.proofInput (some y)) k m => do
    if m then return ← .blocked (src p "logic.kept") "mutable proof copy without template"
    let prior := s.proofName y
    let some goal := s.flow.logic.lookup prior | return ← .reject (src p "fn.contract.scope")
    let (rest,u) ← k {s with flow := s.flow.addLogic [(x,goal)]}
    return (.prove s.flow goal rest (some prior) (some x),u)
  | .bind x (.prove q byName) k m => do
    let goal ← proofGoal K rules w s p q
    let t := {s with flow := s.flow.addLogic [(x,goal)]}
    let (rest,u) ← k (t.setBinding x ⟨m,.onEveryPath,some (q,x)⟩)
    return (.prove s.flow goal rest (byName.map s.proofName) (some x),u)
  | .assign x (.proofInput h) k [] => refreshProof K rules w s p x none h k
  | .assign x (.prove q byName) k [] => refreshProof K rules w s p x (some q) byName k
  | .bind x (.applied f arg) k m =>
    Build.stage (scalarCallType w p f true) fun ty =>
    Build.stage (select K rules w s p (.localVar arg)) fun v =>
    Build.stage (bindName rules w {s with flow := v.after} p x) fun () =>
    let t := {s with flow := callResultState K p x ty v.after}
    Build.stage (k (if m then t.setBinding x ⟨true,.onEveryPath,none⟩ else t)) fun (rest,u) =>
    pure (.bindCall x ty {target := f,before := s.flow,after := v.after} v.op rest,u)
  | .bind x (.callValue f arg) k m =>
    Build.stage (scalarCallType w p f true) fun ty =>
    Build.stage (select K rules w s p arg) fun v =>
    Build.stage (bindName rules w {s with flow := v.after} p x) fun () =>
    let t := {s with flow := callResultState K p x ty v.after, writes := arg.written ++ s.writes}
    Build.stage (k (if m then t.setBinding x ⟨true,.onEveryPath,none⟩ else t)) fun (rest,u) =>
    pure (v.wrap (.bindCall x ty {target := f,before := s.flow,after := v.after} v.op rest),u)
  | .bind x a k m =>
    Build.stage (select K rules w s p a) fun v =>
    Build.stage (bindName rules w {s with flow := v.after} p x) fun () =>
    let t := {s with flow := v.after.addLocal x {ty := v.ty,content := .whole v.value}, writes := a.written ++ s.writes}
    Build.stage (k (if m then t.setBinding x ⟨true,.onEveryPath,none⟩ else t)) fun (rest,u) =>
    pure (v.wrap (.bind x v.ty v.op rest),u)
  | .pending x (some ty) m k => do
    bindName rules w s p x
    let t := s.flow.addLocal x {ty := ty.core,content := .moved}
    let next := {s with flow := t}
    let (rest,u) ← k (next.setBinding x ⟨m,.onNoPath,none⟩)
    return (.declare x ty.core rest,u)
  | .assign x rhs k fields => do
    let key := src p "values.open.assign"
    RuleSite.check .source p ["assignment permitted"] ⟨.assignLocal x,w,s⟩ rules
    let v ← select K rules w s p rhs
    let some owner := v.after.lookup x | return ← RuleSite.modelError .source p "typed destination"
    let a ← match fields with
      | [] => pure ({ty := owner.ty,old := owner.content,root := .whole v.value} : Focus T L)
      | _::_ => do
        if let .moved := owner.content then
          return ← .blocked key (if s.uninitialized x then "field assignment on uninitialized local"
                                  else "field assignment under moved-out root")
        focus K rules w {s with flow := v.after} p (some v.value) (.loc x) owner fields
    let steps ← storeSteps w p v (projected x fields) a
    let flow := (v.after.setContent x a.root).forget (fieldPath x fields)
    let next := {s with flow,writes := (x,fields)::rhs.written ++ s.writes}
    let next := if fields.isEmpty then
        {next with joined := s.joined.filter (· != x)}.setBinding x {s.binding x with assigned := .onEveryPath}
      else next
    let (rest,u) ← k next
    if let .passing callee _ _ args := rhs then
      if let some (order,slots) := args.tail then
        let some sig := w.functions.lookup callee | return ← RuleSite.modelError .source p "tail callee"
        let some (result,_) := v.after.logic.getLast? | return ← RuleSite.modelError .source p "tail result"
        unless v.value == K.var result && sig.finalEquals.isEmpty do
          return ← .blocked (src p "fn.contract.tail.branches") "non-scalar tail"
        let proofs ← sig.gives.zipIdx.mapM fun (_,i) => do
          let proof := "$post." ++ p ++ "." ++ toString i
          let some goal := v.after.logic.lookup proof | return ← RuleSite.modelError .source p "tail proof"
          return (proof,goal)
        let entries : TailEntries L := ⟨x,order,slots,sig.gives.map Prod.fst,result,proofs⟩
        return (.store steps rest,{u with tailEntries := some entries})
    return (.store steps rest,u)
  | .call f x k =>
    Build.stage (select K rules w s p (.localVar x)) fun a =>
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    Build.stage (k {s with flow := a.after}) fun (rest,u) =>
    pure (.call c a.op rest,u)
  -- spec: logic.prove
  | .statement (.prove q byName) k => do
    let goal ← proofGoal K rules w s p q
    establish s p goal byName k
  | .statement (.proveEq x f rhs) k => do
    let a ← select K rules w s p (f.elim (Atom.localVar x) (Atom.field x))
    let b ← match rhs with
      | .localVar y => do pure (← select K rules w s p (.localVar y)).value
      | .literal n | .u32Literal n =>
        let size := match a.ty with | .int _ false true => true | _ => false
        pure (K.const (.int n (if size then 64 else 32) false size))
    let some goal := K.eqAt s.flow.logic a.value b
      | return ← .blocked (src p "logic.prove") "equality unavailable"
    establish s p goal none k
  | .statement (.passing f ms args proofs) k => do
    let a ← select K rules w s p (.passing f ms args proofs)
    let (rest,u) ← k {s with flow := a.after,writes := Atom.written (.passing f ms args proofs) ++ s.writes}
    return (.store a.steps rest,u)
  | .statement (.callValue f arg) k =>
    Build.stage (select K rules w s p arg) fun a =>
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    Build.stage (k {s with flow := a.after,writes := arg.written ++ s.writes}) fun (rest,u) =>
    pure (a.wrap (.call c a.op rest),u)
  | .elements f x i j k =>
    Build.stage (indexedCall K rules w s p f x i j) fun (c,n) =>
    Build.stage (k {s with flow := c.after, writes := (x,[])::s.writes}) fun (rest,u) =>
    pure (.elements c x i j n rest,u)
  | .branch c yes no k =>
    discard (whole rules w s p c)
    let (l,a) ← yes {s with flow := ← branchFlow K rules w s p c "true", transfers := []}
    let (r,b) ← no {s with flow := ← branchFlow K rules w s p c "false", transfers := []}
    if !a.live && !b.live then
      return (.tail c l r,{s with live := false, transfers := a.transfers ++ b.transfers ++ s.transfers})
    let (j,t) ← joinEdges K rules w h p s a b
    let (rest,u) ← k t
    return (.branch c j l r rest,u)
  | .matchPlace pat root arm k => do
    unless (s.flow.lookup root).any (fun l => l.access == .owned) do
      return ← .blocked (src p "values.match.move") "match pattern on borrowed place"
    let .preserve ← RuleSite.one .source p "ignored parts" ⟨.matchPlace root pat,w,s⟩ rules
      | return ← RuleSite.modelError .source p "ignored parts"
    let (plan,out) ← bindLetFields K rules w root (p ++ ".arm") arm s pat.bindings
    if !out.live then return (plan,out)
    let ended ← leaveArm rules w (p ++ ".arm") s.flow out.flow
    let continued := {out with flow := ended.after, bindings := s.bindings.map fun (x,b) =>
      (x,(out.bindings.lookup x).getD b)}
    let (next,final) ← finishTemporary rules w p root k continued
    return (.matchPlace plan ended.cleanup next,final)
  | .matchEnum root arms k => sourceEnum K rules w h p root s arms (finishTemporary rules w p root k)
  | .tailIf c yes no =>
    discard (whole rules w s p c)
    let (l,_) ← yes {s with flow := ← branchFlow K rules w s p c "true"}
    let (r,_) ← no {s with flow := ← branchFlow K rules w s p c "false"}
    return (.tail c l r,s)
  | _ => .blocked step "statement"

def initialContext (K : Logic T L) (h : Header) : Context T L :=
  {flow := initial K h, bindings := h.mutableParams.map fun x =>
    (x,{mutable := true, assigned := .onEveryPath})}

def source [JoinOps T L] (K : Logic T L) (rules : SourceRules T L) (p : Input) : Build (Plan T L) :=
  Build.stage (p.body.fold (sourceNode K rules p.world p.header) "body" (initialContext K p.header))
    (fun (plan,_) => pure plan)

end Reference.Shared
