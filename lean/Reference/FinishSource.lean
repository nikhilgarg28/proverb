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

-- spec: values.drop
def clean (w : World) (s : Flow T L) (xs : List String) : Arrival T L :=
  xs.foldl (fun a x =>
    match a.after.lookup x with
    | some {ty := .named t [] [] [], access := .owned, content := .whole _, ..} =>
      if w.cleanup (T := T) (L := L) (.named t [] [] []) then
        let next := take a.after x
        {a with after := next, cleanup := a.cleanup ++
          [.drop (path x) {target := glue t, before := a.after, after := next}]}
      else a
    | _ => a) (Arrival.mk s [] s)

def exits (w : World) (s : Flow T L) := (clean w s (s.locals.map Prod.fst).reverse).cleanup

-- spec: values.open.join core.check.join core.check.loop
open ArrivalShape

def policy (w : World) (s : Flow T L) (x : String) (l : Local T L) : ArrivalMerge.Policy :=
  let home := match l.access with
    | .owned => if s.held.any (fun e => decide (e.1.root = .loc x)) then Home.heldLocal else .freeLocal
    | _ => .borrowed
  ⟨home,if w.cleanup l.ty then .supplied else .plain⟩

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
    (site = .top → ∀ b ∈ xs, b = a) ∧ (site = .exit → Atomic a) := by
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
      exact JoinState.no_partial ok
  · contradiction

def listedTypes (K : Logic T L) (base : Flow T L) (ls : List (Listed T)) :=
  ls.map fun v => (v.var,K.snap (((base.lookup v.place).map Local.ty).getD (.tuple [])))

def enterFlow (K : Logic T L) (s : Flow T L) (ls : List (Listed T)) (xs : List String) :=
  let written := ls.foldl (fun t v => (t.setContent v.place (.whole (K.var v.var))).forget (path v.place)) s
  { written with locals := unlisted [] xs written, logic := s.logic ++ listedTypes K s ls }

-- End arm-local bindings in reverse introduction order. Never drop a
-- moved value or feed an arm's private names into the continuation.
def leaveArm (w : World) (base s : Flow T L) : Arrival T L :=
  let extra := (s.locals.drop base.locals.length).reverse
  extra.foldl (fun a e =>
    let d := clean w a.after [e.1]
    {a with cleanup := a.cleanup ++ d.cleanup ++ [.endLocal e.1], after := d.after.removeLocal e.1})
    (Arrival.mk s [] s)

def listedAt (p : String) (s : Flow T L) (writes xs : List String) : List (Listed T) :=
  let names := (s.locals.map Prod.fst).filter (fun x => x ∈ writes && x ∉ xs)
  names.map fun x => {place := x, var := "$at." ++ p ++ "." ++ x}

-- A nested loop consumes only its own transfers. A transfer never
-- supplies a predecessor to an ordinary join on the way out.
structure Transfer (T L : Type) where
  way : Direction
  site : String
  flow : Flow T L

def addressed (way : Direction) (ts : List (Transfer T L)) : At (Flow T L) :=
  (ts.filter fun t => decide (t.way = way)).map fun t => (t.site,t.flow)

-- #933 JoinLoop.arrives, specialized to the nearest unlabelled loop.
omit [DecidableEq T] in
theorem arrives (way : Direction) (ts : List (Transfer T L)) (e : Site × Flow T L) :
    e ∈ addressed way ts ↔ Transfer.mk way e.1 e.2 ∈ ts := by
  rw [addressed,List.mem_map]
  constructor
  · rintro ⟨⟨d,p,t⟩,m,rfl⟩
    simp only [List.mem_filter,decide_eq_true_eq] at m
    obtain ⟨m,rfl⟩ := m
    exact m
  · exact fun m => ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

structure Context (T L : Type) where
  inLoop : Bool := false
  live : Bool := true
  transfers : List (Transfer T L) := []
  flow : Flow T L
  joined : List String := []
  writes : List String := []

inductive SourceSite (T L : Type) where
  | place (name : String) (bare : Bool)
  | field (name field : String)
  | literal (a : Atom)
  | bind (name : String)
  | transfer (way : Direction)
  | loop (writes : List String)
  | joinLocals (writes unavailable : List String)
  | join (site : JoinState.Site) (edges : At (Flow T L))

structure SourceInput (T L : Type) where
  node : SourceSite T L
  world : World
  old : Context T L

inductive SourceAnswer where
  | unavailable (locals : List String)
  | copy
  | move
  | roots (names : List String)
  | localName (name : String)
  | literal (ty : Ty) (value : Const)
  deriving DecidableEq

def arrivingShapes (w : World) (s : Flow T L) (edges : At (Flow T L)) :=
  s.locals.mapM fun (x,l) => (shapes edges x).map fun ss => (x,policy w s x l,ss)

-- spec: values.open.join
def valuesOpenJoin : Rule (SourceInput T L) SourceAnswer where
  id := "values.open.join"
  applies input := match input.node with
    | .join _ edges => (arrivingShapes input.world input.old.flow edges).isSome
    | .place x _ => input.old.joined.contains x && moved input.old.flow x
    | _ => false
  says input := match input.node with
    | .place .. => {checks := [("place availability", false)]}
    | .join _ edges => match arrivingShapes input.world input.old.flow edges with
      | none => {}
      | some locals =>
        let shapes := locals.map fun (x,p,xs) => (x,ArrivalMerge.merge p xs)
        {checks := [("join agreement", shapes.all fun (_,r) => r.isOk)]
         answers := [("unavailable locals", .unavailable (shapes.filterMap fun (x,r) =>
           match r with | .ok (some .moved) => some x | _ => none))]}
    | _ => {}

-- spec: values.modes.bare
def valuesModesBare : Rule (SourceInput T L) SourceAnswer where
  id := "values.modes.bare"
  applies input := match input.node with
    | .place x bare => match input.old.flow.lookup x with
      | some ⟨_,_,.whole _⟩ => bare
      | some ⟨_,_,.moved⟩ => !input.old.joined.contains x
      | _ => false
    | _ => false
  says input := match input.node with
    | .place x _ => match input.old.flow.lookup x with
      | some ⟨ty,_,.whole _⟩ =>
        {answers := [("value mode", if input.world.copies ty then .copy else .move)]}
      | _ => {checks := [("place availability", false)]}
    | _ => {}

abbrev SourceRules (T L : Type) := List (Rule (SourceInput T L) SourceAnswer)

-- spec: values.open.owned
def valuesOpenOwned : Rule (SourceInput T L) SourceAnswer where
  id := "values.open.owned"
  applies i := match i.node with | .field .. => true | _ => false
  says i := match i.node with
    | .field x f =>
      let field := do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        let ty ← fields.lookup f
        return (owner.ty,ty)
      {checks := [("owned field access",field.any fun (owner,ty) => i.world.copies ty || !i.world.hasDrop owner)]}
    | _ => {}

-- spec: values.open.move
def valuesOpenMove : Rule (SourceInput T L) SourceAnswer where
  id := "values.open.move"
  applies i := match i.node with
    | .field x f => (do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        fields.lookup f).any (!i.world.copies ·)
    | _ => false
  says _ := {answers := [("field mode",.move)]}

-- spec: types.struct
def typesStruct : Rule (SourceInput T L) SourceAnswer where
  id := "types.struct"
  applies i := match i.node with
    | .field x f => (do
        let owner ← i.old.flow.lookup x
        let fields ← i.world.fields owner.ty
        fields.lookup f).any i.world.copies
    | _ => false
  says _ := {answers := [("field mode",.copy)]}

-- spec: values.local
def valuesLocal : Rule (SourceInput T L) SourceAnswer where
  id := "values.local"
  applies i := match i.node with | .bind _ => true | _ => false
  says i := match i.node with
    | .bind x => {answers := [("initialized local",.localName x)]}
    | _ => {}

-- spec: ops.loop
def opsLoop : Rule (SourceInput T L) SourceAnswer where
  id := "ops.loop"
  applies i := match i.node with | .transfer _ | .loop _ => true | _ => false
  says i := match i.node with
    | .transfer _ => {checks := [("loop target",i.old.inLoop)]}
    | .loop writes => {answers := [("loop writes",.roots writes)]}
    | _ => {}

-- spec: elab.join
def elabJoin : Rule (SourceInput T L) SourceAnswer where
  id := "elab.join"
  applies i := match i.node with | .joinLocals .. => true | _ => false
  says i := match i.node with
    | .joinLocals writes unavailable =>
      {answers := [("listed roots",.roots ((i.old.flow.locals.map Prod.fst).filter
        fun x => x ∈ writes && x ∉ unavailable))]}
    | _ => {}

-- spec: elab.decides
def elabDecides : Rule (SourceInput T L) SourceAnswer where
  id := "elab.decides"
  applies i := match i.node with | .literal _ => true | _ => false
  says i := match i.node with
    | .literal .unit => {answers := [("Core literal",.literal .unit .unit)]}
    | .literal (.num v n signed) =>
      {answers := [("Core literal",.literal (.int n signed false) (.int v n signed false))]}
    | .literal (.bool b) => {answers := [("Core literal",.literal .bool (.bool b))]}
    | _ => {}

def sourceRules : SourceRules T L :=
  [valuesOpenJoin,valuesModesBare,valuesOpenOwned,valuesOpenMove,typesStruct,valuesLocal,opsLoop,elabJoin,
   elabDecides]

def bindName (rules : SourceRules T L) (w : World) (s : Context T L) (p x : String) : Build String := do
  let .localName name ← RuleSite.one .source p "initialized local" ⟨.bind x,w,s⟩ rules
    | return ← RuleSite.modelError .source p "initialized local"
  return name

def reconcile (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String) (site : JoinState.Site)
    (old : Context T L) (edges : At (Flow T L)) (writes : List String) : Build (JoinSummary T L) := do
  let s := old.flow
  let node := Node.at .source p "values.open.join"
  let some seen := arrivingShapes w s edges
    | return ← .blocked node "partial arrival"
  if site = .top && seen.any (fun (_,_,ss) => mixed ss) then
    return ← .reject (Node.at .core p "core.check.loop")
  let answers ← RuleSite.run .source p ["join agreement","unavailable locals"] ⟨.join site edges,w,old⟩ rules
  let some (.unavailable xs) := answers.lookup "unavailable locals"
    | return ← RuleSite.silent .source p "unavailable locals"
  let arrivals := edges.map fun (tag,t) =>
    let a := leaveArm w s t
    let d := clean w a.after xs.reverse
    (tag,{a with after := d.after,cleanup := a.cleanup ++ d.cleanup})
  let post := arrivals.map fun (tag,a) => (tag,a.after)
  if !s.locals.all (fun (x,l) =>
    match (shapes post x).bind (classify site (policy w s x l)) with
    | none => false
    | some sh => decide ((sh = .moved) ↔ x ∈ xs)) then
    return ← RuleSite.modelError .lower p "join arrivals after cleanup"
  let .roots roots ← RuleSite.one .source p "listed roots" ⟨.joinLocals writes xs,w,old⟩ rules
    | return ← RuleSite.modelError .source p "listed roots"
  let ls : List (Listed T) := roots.map fun x => {place := x, var := "$at." ++ p ++ "." ++ x}
  let facts := h.needs.zipIdx.map fun (_,n) =>
    let x := "$h" ++ toString n
    (x,Origin.before x)
  return {
    incoming := arrivals, unavailable := xs, listed := ls
    moved := xs.filter (fun x => arrivals.all fun (_,a) => moved a.after x)
    facts, entry := enterFlow K s ls xs }

inductive Plan (T L : Type) where
  | done
  | ret (o : Operand T L) (exits : List (Cleanup T L))
  | bind (x : String) (ty : CTy T L) (o : Operand T L) (next : Plan T L)
  | bindCall (x : String) (ty : CTy T L) (c : Call T L) (o : Operand T L) (next : Plan T L)
  | call (c : Call T L) (o : Operand T L) (next : Plan T L)
  | result (c : Call T L) (o : Operand T L) (ty : CTy T L) (exits : List (Cleanup T L))
  | elements (c : Call T L) (base i j : String) (n : Nat) (next : Plan T L)
  | branch (c : String) (j : JoinSummary T L) (a b next : Plan T L)
  | tail (c : String) (a b : Plan T L)
  | loop (head exit : JoinSummary T L) (body next : Plan T L)
  | transfer (way : Direction)
  | unpack (x : String) (k : Plan T L)


-- spec: core.check.call.part
def writePair (K : Logic T L) (w : World) (s : Flow T L) (v : CTy T L) (old : T)
    (i j : T) (x : String) (callee : Header) (site : String) : Flow T L :=
  let arr := (s.lookup x).map Local.ty |>.getD (.tuple [])
  let put := fun t k z => withPath K (declarations K w) arr t [.elem (K.indexModel 64 k)] (K.var z)
  let σ := callee.params.zip [(i,("$left" ++ site)),(j,("$right" ++ site))] |>.foldl
    (fun (acc : Inst T L) ((arg,_,_),z,name) =>
      let term := K.part old (.elem (K.indexModel 64 z))
      (acc.bind arg term).bind (finalName arg) (K.var name)) {}
  let facts := (callee.sig K).gives.map fun (name,A) => (name ++ site,K.subst σ A)
  (s.setContent x (.whole (put (put old i ("$left" ++ site)) j ("$right" ++ site)))).addLogic
    ([(("$left" ++ site),K.snap v),(("$right" ++ site),K.snap v)] ++ facts)

def arm (K : Logic T L) (s : Flow T L) (y : T) (tag site : String) :=
  s.addLogic [("$arm" ++ site, K.variantEq .bool y tag [])]

def src (p id : String) := Node.at .source p id

structure Selected (T L : Type) where
  ty : CTy T L
  op : Operand T L
  value : T
  after : Flow T L
  unpack : Option String := none

def Selected.wrap (a : Selected T L) (k : Plan T L) :=
  match a.unpack with | none => k | some x => .unpack x k

def whole (rules : SourceRules T L) (w : World) (s : Context T L) (p x : String) :
    Build (CTy T L × Access × T) := do
  let n := Node.at .source p "values.place"
  match s.flow.lookup x with
  | some ⟨ty,m,.whole y⟩ => return (ty,m,y)
  | some ⟨_,_,.moved⟩ =>
    RuleSite.check .source p ["place availability"] ⟨.place x false,w,s⟩ rules
    RuleSite.modelError .source p "moved root permitted"
  | _ => .blocked n "unavailable projection"

def select (K : Logic T L) (rules : SourceRules T L) (w : World) (s : Context T L) (p : String)
    (a : Atom) : Build (Selected T L) := do
  match a with
  | .unit | .num .. | .bool _ =>
    let .literal ty v ← RuleSite.one .source p "Core literal" ⟨.literal a,w,s⟩ rules
      | return ← RuleSite.modelError .source p "Core literal"
    return ⟨ty.core,.const v,K.const v,s.flow,none⟩
  | .localVar x =>
    match s.flow.lookup x with
    | some ⟨ty,m,.whole y⟩ =>
      if !w.copies ty && m != .owned then
        return ← .blocked (src p "values.modes.bare") "move from borrowed place"
      let mode ← RuleSite.one .source p "value mode" ⟨.place x true,w,s⟩ rules
      match mode with
      | .copy => return ⟨ty,.copy (.loc x),y,s.flow,none⟩
      | .move => return ⟨ty,.move (.loc x),y,take s.flow x,none⟩
      | _ => return ← RuleSite.modelError .source p "value mode"
    | some ⟨_,_,.moved⟩ =>
      RuleSite.check .source p ["place availability"] ⟨.place x true,w,s⟩ rules
      Build.blocked (src p "values.modes.bare") "unavailable projection"
    | _ => .blocked (src p "values.modes.bare") "unavailable projection"
  | .field x f =>
    let (ty,m,y) ← whole rules w s p x
    let some fs := w.fields ty | return ← .blocked (src p "types.struct") "fields"
    let some u := fs.lookup f | return ← .blocked (src p "types.struct") "field"
    let z := K.part y (.field f)
    let ans ← RuleSite.run .source p ["field mode","owned field access"] ⟨.field x f,w,s⟩ rules
    if ans.lookup "field mode" = some .copy then
      return ⟨u,.copy (.field (.loc x) f),z,s.flow,none⟩
    if ans.lookup "field mode" != some .move then
      return ← RuleSite.modelError .source p "field mode"
    if m != .owned || fs.length != 1 then return ← .blocked (src p "values.open.move") "partial record"
    let post := s.flow.setContent x (.opened [(f,u,.moved)] false)
    return ⟨u,.move (.field (.loc x) f),z,post,some x⟩
  | _ => .blocked (src p "elab.decides") "operand"

abbrev Source (T L : Type) := Context T L → Build (Plan T L × Context T L)

def joinEdges (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String) (s a b : Context T L) :
    Build (JoinSummary T L × Context T L) := do
  let changes := fun (q : Context T L) => q.writes.take (q.writes.length - s.writes.length)
  let edges := [("true",a),("false",b)].filterMap fun (tag,t) =>
    if t.live then some (tag,t.flow) else none
  let j ← reconcile K rules w h p .ordinary s edges (changes a ++ changes b)
  return (j,{s with flow := j.entry, joined := j.unavailable, writes := j.listed.map Listed.place ++ s.writes
                    transfers := a.transfers ++ b.transfers ++ s.transfers})

def sourceNode (K : Logic T L) (rules : SourceRules T L) (w : World) (h : Header) (p : String)
    (node : Layer (Source T L)) : Source T L := fun s => do
  let step := src p "elab.decides"
  match node with
  | .done => return (.done,s)
  | .implicitReturn =>
    let v ← select K rules w s p .unit
    return (.ret v.op (exits w s.flow),s)
  | .afterTerminal t _ => t s
  | .transfer d =>
    RuleSite.check .source p ["loop target"] ⟨.transfer d,w,s⟩ rules
    return (.transfer d,
      {s with live := false, transfers := ⟨d,p,s.flow⟩ :: s.transfers})
  | .loop writes body k =>
    let .roots writes ← RuleSite.one .source p "loop writes" ⟨.loop writes,w,s⟩ rules
      | return ← RuleSite.modelError .source p "loop writes"
    let top := p ++ ".head"
    let ls := listedAt top s.flow writes []
    let start := enterFlow K s.flow ls []
    let (b,t) ← body {s with flow := start, inLoop := true, transfers := []}
    let ts := if t.live then ⟨Direction.again,p ++ ".fall",t.flow⟩ :: t.transfers else t.transfers
    let backs := ("entry",s.flow) :: addressed .again ts
    let head ← reconcile K rules w h top .top s backs writes
    let breaks := addressed .leave ts
    if breaks.isEmpty then
      let exit : JoinSummary T L := {incoming := [], unavailable := [], moved := [], facts := [], entry := s.flow}
      return (.loop head exit b .done,{s with live := false})
    let exit ← reconcile K rules w h (p ++ ".exit") .exit s breaks writes
    let (rest,u) ← k {s with flow := exit.entry, joined := exit.unavailable, writes := writes ++ s.writes}
    return (.loop head exit b rest,u)
  | .ret (.applied f x) =>
    let some h' := w.functions.lookup f | return ← .blocked step "callee"
    if !scalar h'.result then return ← .blocked step "non-scalar result"
    let a ← select K rules w s p (.localVar x)
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    return (.result c a.op h'.result.core (exits w a.after),{s with flow := a.after, live := false})
  | .ret a =>
    let v ← select K rules w s p a
    return (v.wrap (.ret v.op (exits w v.after)),{s with flow := v.after, live := false})
  | .bind x (.applied f arg) k =>
    let some sig := w.functions.lookup f | return ← .blocked step "callee"
    if !scalar sig.result || !sig.needs.isEmpty || !sig.finalEquals.isEmpty then
      return ← .blocked step "call initializer outside scalar fragment"
    let v ← select K rules w s p (.localVar arg)
    let name ← bindName rules w {s with flow := v.after} p x
    let ty := sig.result.core
    let result := K.var ("$init." ++ p)
    let t := (v.after.addLogic [("$init." ++ p,K.snap ty)]).addLocal name {ty,content := .whole result}
    let (rest,u) ← k {s with flow := t}
    return (.bindCall name ty {target := f,before := s.flow,after := v.after} v.op rest,u)
  | .bind x a k =>
    let v ← select K rules w s p a
    let x ← bindName rules w {s with flow := v.after} p x
    let t := v.after.addLocal x {ty := v.ty,content := .whole v.value}
    let (rest,u) ← k {s with flow := t}
    return (v.wrap (.bind x v.ty v.op rest),u)
  | .call f x k =>
    let a ← select K rules w s p (.localVar x)
    let c := {target := f,before := s.flow,after := a.after : Call T L}
    let (rest,u) ← k {s with flow := a.after}
    return (.call c a.op rest,u)
  | .elements f x i j k =>
    let (.array v (.lit n),.lent true,y) ← whole rules w s p x | return ← .blocked step "array access"
    let (_,_,a) ← whole rules w s p i
    let (_,_,b) ← whole rules w s p j
    let some callee := w.functions.lookup f | return ← .blocked step "callee"
    let post := writePair K w s.flow v y a b x callee p
    let (rest,u) ← k {s with flow := post, writes := x::s.writes}
    let names := (callee.sig K).gives.map (fun q => q.1 ++ p)
    return (.elements {target := f,posts := names,before := s.flow,after := post} x i j n rest,u)
  | .branch c yes no k =>
    let (_,_,y) ← whole rules w s p c
    let (l,a) ← yes {s with flow := arm K s.flow y "true" p, transfers := []}
    let (r,b) ← no {s with flow := arm K s.flow y "false" p, transfers := []}
    if !a.live && !b.live then
      return (.tail c l r,{s with live := false, transfers := a.transfers ++ b.transfers ++ s.transfers})
    let (j,t) ← joinEdges K rules w h p s a b
    let (rest,u) ← k t
    return (.branch c j l r rest,u)
  | .tailIf c yes no =>
    let (_,_,y) ← whole rules w s p c
    let (l,_) ← yes {s with flow := arm K s.flow y "true" p}
    let (r,_) ← no {s with flow := arm K s.flow y "false" p}
    return (.tail c l r,s)
  | _ => .blocked step "statement"

def source (K : Logic T L) (rules : SourceRules T L) (p : Input) : Build (Plan T L) := do
  let (plan,_) ← p.body.fold (sourceNode K rules p.world p.header) "body" {flow := initial K p.header}
  return plan

end Reference.Shared
