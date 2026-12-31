import Reference.FinishSource
namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T]

-- Each offered term must still typecheck under the supplied Logic.
-- None from linear is an unavailable solver, never evidence against a goal.
structure Search (T L : Type) where
  fact : List (String × L) → L → Option T
  compute : L → Option T
  linear : List (String × L) → L → Option T
  afterJoin : Bool := false
  incomplete : Bool → List (String × L) → L → Bool := fun _ _ _ => false

inductive Goal (T : Type) where
  | bound (x : T) (n : Nat)
  | apart (x y : T)
  | lt (x y : T)

inductive LowerSite (T : Type) where
  | pair (left right : String)
  | index (name : String)
  | drop (name : String)
  | dropField (name : String) (field : List String)
  | candidate (term : T) (fromFact : Bool)
  | literalBound (index length : Nat)
  | refute (goal : Goal T) (header : Header)

inductive LowerAnswer (T : Type) where
  | indices (left right : T)
  | term (value : T)
  | place (name : String)
  | field (name : String) (field : List String)
  deriving DecidableEq

structure LowerInput (T L : Type) where
  node : LowerSite T
  old : Flow T L

def LowerInput.indices (K : Logic T L) (input : LowerInput T L) : Option (T × T) := do
  let .pair i j := input.node | none
  let some ⟨_,_,.whole a⟩ := input.old.lookup i | none
  let some ⟨_,_,.whole b⟩ := input.old.lookup j | none
  return (K.indexModel 64 a,K.indexModel 64 b)

-- spec: values.exclusive.elements
def valuesExclusiveElements (K : Logic T L) : Rule (LowerInput T L) (LowerAnswer T) where
  id := "values.exclusive.elements"
  checkParts := ["indices can separate"]
  applies input := (input.indices K).isSome
  says input := match input.indices K with
    | some (a,b) =>
      {checks := [("indices can separate",decide (a ≠ b))]
       answers := [("separation obligation", .indices a b)]}
    | none => {}

def Goal.prop (K : Logic T L) : Goal T → L
  | .bound x n => K.inBounds x (K.lenOf (.lit n))
  | .apart x y => K.ne x y
  | .lt x y => K.inBounds x y

def Goal.holds (env : T → Nat) : Goal T → Bool
  | .apart x y => env x != env y
  | .bound x n => env x < n
  | .lt x y => env x < env y

-- Countermodels range over the original word parameters. Both the
-- assumptions and the goal are interpreted on snapshot values. In
-- particular, copying a binding cannot introduce a free variable.
def counter (K : Logic T L) (h : Header) (q : Goal T) : Bool :=
  let val := fun x => K.indexModel 64 (K.var x)
  let known := fun x => h.params.any fun (name,_,ty) => decide (ty = Ty.word ∧ val name = x)
  let env := match q with
    | .bound x n => fun y => if y = x then n else 0
    | _ => fun _ => 0
  let valid := match q with
    | .bound x n => known x && decide (n < 2^64)
    | .apart x y | .lt x y => known x && known y
  valid && !q.holds env && h.needs.all fun a =>
    match a with
    | .equal .. => false
    | .bound x n => Goal.holds env (.bound (val x) n)
    | .apart x y => Goal.holds env (.apart (val x) (val y))
    | .lt x y => Goal.holds env (.lt (val x) (val y))

def lowerAt (p id : String) := Node.at .lower p id
def coreAt (p id : String) := Node.at .core p id

-- spec: elab.hole
def elabHole (K : Logic T L) : Rule (LowerInput T L) (LowerAnswer T) where
  id := "elab.hole"
  checkParts := ["no counterexample"]
  applies input := match input.node with | .refute .. | .literalBound .. => true | _ => false
  says input := match input.node with
    | .literalBound i n => {checks := [("no counterexample",decide (i < n))]}
    | .refute q h => {checks := [("no counterexample",!counter K h q)]}
    | _ => {}

-- spec: logic.hole.fact
def logicHoleFact : Rule (LowerInput T L) (LowerAnswer T) where
  id := "logic.hole.fact"
  applies i := match i.node with | .candidate _ true => true | _ => false
  says i := match i.node with
    | .candidate t _ => {answers := [("hole term",.term t)]}
    | _ => {}

-- spec: logic.hole
def logicHole : Rule (LowerInput T L) (LowerAnswer T) where
  id := "logic.hole"
  applies i := match i.node with | .candidate _ false => true | _ => false
  says i := match i.node with
    | .candidate t _ => {answers := [("hole term",.term t)]}
    | _ => {}

-- spec: elab.element
def elabElement (K : Logic T L) : Rule (LowerInput T L) (LowerAnswer T) where
  id := "elab.element"
  applies i := match i.node with | .index _ => true | _ => false
  says i := match i.node with
    | .index x => match i.old.lookup x with
      | some ⟨_,_,.whole t⟩ => {answers := [("index model",.term (K.indexModel 64 t))]}
      | _ => {}
    | _ => {}

def wholePart : Content T L → List String → Bool
  | .whole _,[] => true
  | .opened fs _,f::path => (fs.lookup f).any fun (_,c) => wholePart c path
  | _,_ => false
termination_by structural _ path => path

-- spec: values.drop
def valuesDrop : Rule (LowerInput T L) (LowerAnswer T) where
  id := "values.drop"
  applies i := match i.node with | .drop _ | .dropField .. => true | _ => false
  says i := match i.node with
    | .drop x => match i.old.lookup x with
      | some ⟨_,.owned,.whole _⟩ => {answers := [("drop place",.place x)]}
      | _ => {}
    | .dropField x f => match i.old.lookup x with
      | some ⟨_,.owned,c⟩ =>
        if wholePart c f then {answers := [("drop place",.field x f)]} else {}
      | _ => {}
    | _ => {}

def lowerRules (K : Logic T L) : List (Rule (LowerInput T L) (LowerAnswer T)) :=
  [valuesExclusiveElements K, elabHole K, logicHoleFact, logicHole, elabElement K, valuesDrop]

def checkHole (K : Logic T L) (flow : Flow T L) (p : String) (q : Goal T)
    (proof : T) (fromFact : Bool) : Build T := do
  let .term t ← RuleSite.one .lower p "hole term" ⟨.candidate proof fromFact,flow⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "hole term"
  Build.evidence (lowerAt p (if fromFact then "logic.hole.fact" else "logic.hole"))
    (K.hasType flow.logic t (q.prop K)) (.done t)

def fill (K : Logic T L) (s : Search T L) (h : Header) (flow : Flow T L) (p : String)
    (q : Goal T) : Build T :=
  let a := q.prop K
  match s.fact flow.logic a with
  | some t => checkHole K flow p q t true
  | none => match s.compute a with
    | some t => checkHole K flow p q t false
    | none => match s.linear flow.logic a with
      | some t => checkHole K flow p q t false
      | none =>
        Build.stage (RuleSite.check .lower p ["no counterexample"] ⟨.refute q h,flow⟩ (lowerRules K))
          (fun () => .blocked (lowerAt p "logic.hole") "linear")

abbrev Body := Stmt

-- The Core constructors below build the actual statement at the current
-- site. The end of the walk independently requires the chapter 13 proof.
def operand (p : String) (o : Operand T L) : Build (Operand T L) :=
  match o with
  | .copy q => Build.act (coreAt p "core.check.copy") (.copy q)
  | .move q => Build.act (coreAt p "core.check.move") (.move q)
  | .const c => Build.act (coreAt p "core.check.literal") (.const c)
  | _ => .blocked (coreAt p "core.syntax.places") "operand"

def bindSlot (site : String) (live : List String) (x : String) : Build Unit :=
  if x ∈ live then .invalidCandidate (lowerAt site "") "local name already in scope" else pure ()

def headerNames (h : Header) : List String :=
  h.params.map Prod.fst ++ h.needs.zipIdx.map (fun (_,i) => "$h" ++ toString i)

def indexedNames (p : String) (c : Call T L) : List String :=
  let (left,right) := indexedVersions c.before p
  left :: right :: c.posts

abbrev indexedTemporary (p : String) (c : Call T L) (live : List String) (name : String) : Prop :=
  name ∉ live ++ indexedNames p c

def savedOperand (name : String) : Operand T L → Operand T L
  | .move _ => .move (.loc name)
  | _ => .copy (.loc name)

def unitCall (f x : String) (args : List (Arg T L)) (posts : List String)
    (apart : List T) (rest : Body T L) : Body T L :=
  .var x (.tuple []) (.assign (.loc x) (.call {callee := .fn f} args [] posts apart) (.endE x rest))

def call (p f : String) (args : List (Arg T L)) (posts : List String) (apart : List T)
    (rest : Body T L) (name : String) : Build (Body T L) := do
  Build.act (coreAt p "core.check.call") ()
  Build.act (coreAt p "core.check.end") ()
  Build.act (coreAt p "core.check.assign") (unitCall f name args posts apart rest)

def dropPlace (K : Logic T L) (p x : String) (before : Flow T L) : Build String := do
  let .place name ← RuleSite.one .lower p "drop place" ⟨.drop x,before⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "drop place"
  return name

def dropFieldPlace (K : Logic T L) (p x : String) (path : List (RProj T)) (before : Flow T L) :
    Build (String × List String) := do
  let some f := path.mapM (fun | .field f => some f | _ => none)
    | return ← .blocked (lowerAt p "elab.hold") "cleanup"
  let .field name field ← RuleSite.one .lower p "drop place" ⟨.dropField x f,before⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "drop field"
  return (name,field)

def closeAt (K : Logic T L) (p : String) (k : Body T L) (live : List String) :
    List (Cleanup T L) → Build (Body T L)
  | [] => pure k
  | .drop ⟨.loc x,[]⟩ chosen :: cs =>
    Build.stage (closeAt K p k live cs) fun body =>
    Build.stage (dropPlace K p x chosen.before) fun name =>
    Build.stage (operand p (.move (.loc name))) fun op =>
    call p chosen.target [.val op] [] [] body (freshSlot (live ++ chosen.before.names) "$tmp")
  | .drop ⟨.loc x,f::fs⟩ chosen :: cs =>
    Build.stage (closeAt K p k live cs) fun body =>
    Build.stage (dropFieldPlace K p x (f::fs) chosen.before) fun (name,field) =>
    Build.stage (operand p (.move (projected name field))) fun op =>
    call p chosen.target [.val op] [] [] body (freshSlot (live ++ chosen.before.names) "$tmp")
  | .endLocal x :: cs =>
    Build.stage (closeAt K p k (live.filter (· != x)) cs) fun body =>
    Build.act (coreAt p "core.check.end") (.endE x body)
  | _ => .blocked (lowerAt p "elab.hold") "cleanup"

def forkBody (site c : String) (l r : Body T L) : Build (Body T L) := do
  let guard ← operand site (.copy (.loc c))
  Build.act (coreAt site "core.check.case") (.case guard ("$arm" ++ site) [("true",none,l),("false",none,r)])

def split (site : String) (j : JoinSummary T L) (arms k : Body T L) : Body T L :=
  .join ("$join" ++ site) j.listed [] k arms

def indexTerm (K : Logic T L) (s : Flow T L) (site x : String) : Build T := do
  let .term t ← RuleSite.one .lower site "index model" ⟨.index x,s⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower site "index model"
  return t

def indexPair (K : Logic T L) (flow : Flow T L) (p i j : String) : Build (T × T) := do
  let .indices a b ← RuleSite.one .lower (p ++ ".apart") "separation obligation"
    ⟨.pair i j,flow⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "separation obligation"
  return (a,b)

def elementArgs (p x i j : String) (first second : T) : Build (List (Arg T L)) := do
  let left ← Build.act (coreAt (p ++ ".left") "core.check.element")
    (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc i))) first))
  let right ← Build.act (coreAt (p ++ ".right") "core.check.element")
    (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc j))) second))
  return [left,right]

def cycle (p : String) (head exit : JoinSummary T L) (b k : Body T L) : Body T L :=
  .loop ("$loop" ++ p) head.listed [] [] exit.listed [] b k

-- A breakless loop's exit requires False (core.check.absurd). Neither
-- a synthetic result value nor an abort authority is needed.
def falseExitName (p : String) := "$never." ++ p

def falseExit (K : Logic T L) (site : String) : List (String × L) :=
  [(falseExitName site,K.falseProp)]

def cycleNoExit (K : Logic T L) (p : String) (head : JoinSummary T L) (b : Body T L) : Body T L :=
  .loop ("$loop" ++ p) head.listed [] [] [] (falseExit K p) b (.absurd (K.var (falseExitName p)))

def transferAt (K : Logic T L) (p : String) (head exit : JoinSummary T L) (q : String) (d : Direction) :
    Build (Body T L) := do
  let n := coreAt q "core.check.loop"
  let label := "$loop" ++ p
  let (j,out) := match d with
    | .again => (head,Stmt.continue label [])
    | .leave => (exit,Stmt.break label [])
  let some edge := j.incoming.lookup q | return ← .blocked n "loop edge"
  closeAt K q (← Build.act n out) edge.before.names edge.cleanup

def constructionNames (steps : List (Construction T L)) : List String :=
  steps.filterMap fun
    | .dropSaved .. | .unpack _ | .openPart .. | .closePart .. | .putPart .. => none
    | .exchange x .. | .borrowCall x .. | .invoke x .. | .save x .. | .record x .. | .variant x .. => some x

private def replaceAt (p tmp : String) (place : Place T L) (ty : CTy T L) (op : Operand T L)
    (dropFn : Option String) (rest : Body T L) : Build (Body T L) := do
  let rhs ← Build.act (coreAt p "core.check.replace") (RVal.replace place op)
  let endOld := Stmt.endE tmp rest
  let after ← match dropFn with
    | some target => call p target [.val (.move (.loc tmp))] [] [] endOld (tmp ++ ".drop")
    | none => pure endOld
  Build.act (coreAt p "core.check.assign") (.var tmp ty (.assign (.loc tmp) rhs after))

-- The equality fragment has two proof sources, a visible fact or
-- reflexivity. The selected term must still check in the entry context.
def equalityProof (K : Logic T L) (s : Search T L) (p rule : String) (flow : Flow T L)
    (goal : L) : Build T := do
  let fact := s.fact flow.logic goal
  let some value := fact <|> s.compute goal
    | if s.incomplete s.afterJoin flow.logic goal then
        return ← .blocked (lowerAt p rule) "equality search"
      else return ← .reject (lowerAt p rule)
  let .term t ← RuleSite.one .lower p "hole term" ⟨.candidate value fact.isSome,flow⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "hole term"
  Build.evidence (lowerAt p rule) (K.hasType flow.logic t goal) (.done t)

def returnProofs (K : Logic T L) (s : Search T L) (p : String) (h : Header)
    (flow : Flow T L) : Build (List (LArg T L)) := do
  let mut proofs := []
  for (x,y) in h.finalEquals do
    let some ⟨_,_,.whole v⟩ := flow.lookup x
      | return ← .blocked (lowerAt p "fn.contract.final") "unavailable output"
    let some goal := K.eqAt flow.logic v (K.var y)
      | return ← .blocked (lowerAt p "fn.contract.final") "final equality"
    proofs := LArg.term (← equalityProof K s p "fn.contract.final" flow goal) :: proofs
  return proofs.reverse

-- spec: elab.element core.check.element values.exclusive.elements
-- Use the saved operand at entry for both the bound and separation.
-- Fixed arrays cannot change length between capture and call.
def lowerArguments (K : Logic T L) (s : Search T L) (h : Header) (entry : Flow T L)
    (p : String) (args : List (CallOperand T L)) : Build (List (Arg T L) × List T) := do
  let mut operands := []
  let mut proofs := []
  let mut elements : List (String × Mode × String × T) := []
  for arg in args do
    match arg with
    | .ready a => operands := a :: operands
    | .element mode x slot index n literal =>
      let site := p ++ "." ++ slot
      if let some i := literal then
        RuleSite.check .lower site ["no counterexample"] ⟨.literalBound i n,entry⟩ (lowerRules K)
      let bound ← fill K s h entry site (.bound index n)
      let op ← operand site (.copy (.loc slot))
      let place ← Build.act (coreAt site "core.check.element") (Place.elem (.loc x) op bound)
      operands := (if mode == .mut then .mut place else .shr place) :: operands
      elements := (site,mode,x,index) :: elements
  -- Core asks for the proofs in this order: the first element against every
  -- later one, then the second, and so on.
  let mut rest := elements.reverse
  for _ in elements do
    let (_,m,y,i)::later := rest | break
    for (site,mode,x,index) in later do
      if x == y && (mode == .mut || m == .mut) then
        if i = index then return ← .reject (lowerAt site "values.exclusive.elements")
        let proof ← fill K s h entry (site ++ ".apart") (.apart i index)
        proofs := (← Build.act (coreAt site "core.check.apart") proof) :: proofs
    rest := later
  return (operands.reverse,proofs.reverse)

def constructAt (K : Logic T L) (s : Search T L) (h : Header) (p : String) (body : Body T L) : List (Construction T L) → Build (Body T L)
  | [] => pure body
  | step::steps => do
    let rest ← constructAt K s h p body steps
    let put := fun x ty rhs => Build.act (coreAt p "core.check.assign")
      (Stmt.var x ty (.assign (.loc x) rhs rest))
    match step with
    | .unpack x => Build.act (coreAt p "core.check.unpack") (.unpack (.loc x) rest)
    | .exchange x ty q value =>
      let op ← operand p value
      put x ty (← Build.act (coreAt p "core.check.replace") (.replace q op))
    | .dropSaved x target => call p target [.val (.move (.loc x))] [] [] rest (x ++ ".drop")
    | .openPart q => Build.act (coreAt p "core.check.unpack") (.unpack q rest)
    | .closePart q => Build.act (coreAt p "core.check.pack") (.pack q [] rest)
    | .putPart q ty value old =>
      let op ← operand p value
      match old with
      | some (tmp,dropFn) => replaceAt p tmp q ty op dropFn rest
      | none => Build.act (coreAt p "core.check.assign") (.assign q (.use op) rest)
    | .borrowCall x ty f pending entry needs posts =>
      let (args,apart) ← lowerArguments K s h entry p pending
      let mut proofs := []
      for q in needs do
        proofs := LArg.term (← equalityProof K s p "fn.contract.discharge" entry q) :: proofs
      put x ty (← Build.act (coreAt p "core.check.call") (.call {callee := .fn f} args proofs.reverse posts apart))
    | .invoke x ty f arg =>
      let op ← operand p arg
      put x ty (← Build.act (coreAt p "core.check.call") (.call {callee := .fn f} [.val op] [] [] []))
    | .save x ty o => put x ty (.use (← operand p o))
    | .record x ty order slots =>
      let some fs := order.mapM (fun f => (slots.lookup f).map (f,·))
        | return ← RuleSite.modelError .lower p "record field order"
      put x ty (← Build.act (coreAt p "core.check.construct") (.struct ty fs []))
    | .variant x ty tag slots =>
      put x ty (← Build.act (coreAt p "core.check.construct") (.variant ty tag slots []))

def endConstruction (steps : List (Construction T L)) (rest : Body T L) : Body T L :=
  (constructionNames steps).foldl (fun tail name => .endE name tail) rest

-- A prepared operand is consumed by the initial assignment of a binding,
-- call or saved return. A direct return already ends the frame.
def consumeAt (K : Logic T L) (s : Search T L) (h : Header) (p : String) (body : Body T L) (steps : List (Construction T L)) : Build (Body T L) :=
  match body with
  | .var x ty (.assign q rhs tail) =>
    constructAt K s h p (.var x ty (.assign q rhs (endConstruction steps tail))) steps
  | .ret .. => constructAt K s h p body steps
  | _ => RuleSite.modelError .lower p "expected a construction consumer"

mutual
def lowerWith (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L)
    (live : List String) : Plan T L → Build (Body T L)
  | .done => .done k
  | .prepare steps next =>
    Build.stage (lowerWith K s h edge p k (constructionNames steps ++ live) next) fun rest =>
    consumeAt K s h p rest steps
  | .transfer d => edge p d
  | .loop head exit body next => do
    let send := transferAt K p head exit
    let fall := p ++ ".fall"
    let back ← if (head.incoming.lookup fall).isSome then send fall .again else pure k
    let b ← lowerWith K {s with afterJoin := true} h send (p ++ ".body") back live body
    if exit.incoming.isEmpty then
      let dead ← Build.act (coreAt p "core.check.absurd") (cycleNoExit K p head b)
      return ← Build.act (coreAt p "core.check.loop") dead
    let rest ← lowerWith K {s with afterJoin := true} h edge (p ++ ".next") k live next
    Build.act (coreAt p "core.check.loop") (cycle p head exit b rest)
  | .ret o cs flow =>
    Build.stage (returnProofs K s p h flow) fun proofs =>
    Build.stage (operand p o) fun op =>
    if cs.isEmpty then
      Build.act (coreAt p "core.check.return") (.ret op proofs)
    else match op with
    | .const _ =>
      Build.stage (Build.act (coreAt p "core.check.return") (Stmt.ret op proofs)) fun ret =>
      closeAt K p ret live cs
    | _ =>
      let x := freshSlot live ("$return." ++ p)
      Build.stage (operand p (savedOperand x op)) fun saved =>
      Build.stage (Build.act (coreAt p "core.check.return") (Stmt.ret saved proofs)) fun ret =>
      Build.stage (closeAt K p ret (x::live) cs) fun rest =>
      Build.act (coreAt p "core.check.assign") (.var x h.result.core (.assign (.loc x) (.use op) rest))
  | .bind x ty o next =>
    Build.stage (bindSlot p live x) fun () =>
    Build.stage (operand p o) fun op =>
    Build.stage (lowerWith K s h edge (p ++ ".next") k (x::live) next) fun rest =>
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) (.use op) rest))
  | .declare x ty next => do
    bindSlot p live x
    let rest ← lowerWith K s h edge (p ++ ".next") k (x::live) next
    Build.act (coreAt p "core.check.assign") (.var x ty rest)
  | .store steps next => do
    let rest ← lowerWith K s h edge (p ++ ".next") k live next
    constructAt K s h p (endConstruction steps rest) steps
  | .bindCall x ty c o next =>
    let result := callResultName p x c.after
    Build.stage (bindSlot p live x) fun () =>
    Build.stage (bindSlot p (x::live) result) fun () =>
    Build.stage (operand p o) fun op =>
    Build.stage (Build.act (coreAt p "core.check.call")
      (RVal.call {callee := .fn c.target} [.val op] [] [] [])) fun rhs =>
    Build.stage (lowerWith K s h edge (p ++ ".next") k (result::x::live) next) fun rest =>
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) rhs rest))
  | .unpack x body =>
    Build.stage (lowerWith K s h edge p k live body) fun rest =>
    Build.act (coreAt p "core.check.unpack") (.unpack (.loc x) rest)
  | .prove flow goal next => do
    discard (equalityProof K s p "logic.prove" flow goal)
    lowerWith K s h edge (p ++ ".next") k live next
  | .call c o next =>
    Build.stage (operand p o) fun op =>
    Build.stage (lowerWith K s h edge (p ++ ".next") k live next) fun rest =>
    call p c.target [.val op] [] [] rest (freshSlot (live ++ c.before.names) "$tmp")
  | .result c o ty cs =>
    let name := freshSlot (live ++ c.before.names) "$value"
    Build.stage (operand p (.copy (.loc name))) fun val =>
    Build.stage (Build.act (coreAt p "core.check.return") (Stmt.ret val [])) fun ret =>
    Build.stage (closeAt K p ret (name::live) cs) fun rest =>
    Build.stage (operand p o) fun op =>
    Build.stage (Build.act (coreAt p "core.check.call")
      (RVal.call {callee := .fn c.target} [.val op] [] [] [])) fun rhs =>
    Build.act (coreAt p "core.check.assign") (.var name ty (.assign (.loc name) rhs rest))
  | .elements c x i j n next =>
    let after := live ++ indexedNames p c
    Build.stage (indexTerm K c.before (p ++ ".left") i) fun a =>
    Build.stage (indexTerm K c.before (p ++ ".right") j) fun b =>
    Build.stage (fill K s h c.before (p ++ ".left") (.bound a n)) fun first =>
    Build.stage (fill K s h c.before (p ++ ".right") (.bound b n)) fun second =>
    Build.stage (indexPair K c.before p i j) fun (leftIndex,rightIndex) =>
    Build.stage (fill K s h c.before (p ++ ".apart") (.apart leftIndex rightIndex)) fun distinct =>
    Build.stage (elementArgs p x i j first second) fun args =>
    Build.stage (Build.act (coreAt p "core.check.apart") [distinct]) fun apart =>
    Build.stage (lowerWith K s h edge (p ++ ".next") k after next) fun rest =>
    Build.stage (call p c.target args c.posts apart rest (freshSlot (after ++ c.before.names) "$tmp"))
      (Build.act (coreAt p "core.check.call.part"))
  | .matchPlace arm cleanup next => do
    let rest ← lowerWith K s h edge (p ++ ".next") k live next
    let ending ← closeAt K (p ++ ".arm") rest live cleanup
    lowerWith K s h edge (p ++ ".arm") ending live arm
  | .matchEnum value tag arms summary next => do
    let op ← operand p value
    let bodies ← lowerMatchArms K s h edge p k live summary arms
    let arms ← Build.act (coreAt p "core.check.case") (.case op tag bodies)
    match summary with
    | none => pure arms
    | some j =>
      let rest ← lowerWith K {s with afterJoin := true} h edge (p ++ ".next") k live next
      Build.act (coreAt p "core.check.join") (split p j arms rest)
  | .tail c a b => do
    let l ← lowerWith K s h edge (p ++ ".yes") k live a
    let r ← lowerWith K s h edge (p ++ ".no") k live b
    forkBody p c l r
  | .branch c j a b next => do
    let cleanup := fun tag => ((j.incoming.lookup tag).map Arrival.cleanup).getD []
    let jump := Stmt.jump ("$join" ++ p) []
    let l ← lowerWith K s h edge (p ++ ".yes") (← closeAt K p jump live (cleanup "true")) live a
    let r ← lowerWith K s h edge (p ++ ".no") (← closeAt K p jump live (cleanup "false")) live b
    let body ← lowerWith K {s with afterJoin := true} h edge (p ++ ".next") k live next
    let arms ← forkBody p c l r
    Build.act (coreAt p "core.check.join") (split p j arms body)
termination_by structural plan => plan

def lowerMatchArms (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L)
    (live : List String) (summary : Option (JoinSummary T L)) :
    List (String × Option (List String) × Plan T L) →
      Build (List (String × Option (List String) × Body T L))
  | [] => pure []
  | (variant,binds,body)::rest => do
    let names := binds.getD [] ++ live
    let arm := p ++ "." ++ variant
    let jump := Stmt.jump ("$join" ++ p) []
    let cleanup := (summary.bind (fun j => j.incoming.lookup variant)).map Arrival.cleanup
    let ending ← match cleanup with
      | some cs => closeAt K arm jump names cs
      | none => pure k
    let body ← lowerWith K s h edge arm ending names body
    return (variant,binds,body)::(← lowerMatchArms K s h edge p k live summary rest)
termination_by structural arms => arms
end

def lower (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L) :
    Plan T L → Build (Body T L) :=
  lowerWith K s h edge p k (headerNames h)

variable [DecidableEq L]

def assemble (K : Logic T L) (s : Search T L) (p : Input)
    (rules : SourceRules T L := sourceRules K) : Build (Body T L) := do
  let typed ← typing p
  let plan ← source K rules typed
  let out ← lower K s typed.header (fun q _ => .blocked (coreAt q "core.check.loop") "outside loop")
    "body" (.ret (.const .unit) []) plan
  .evidence (coreAt "body" "core.syntax.functions")
    (FnChecks K (declarations K typed.world) (typed.header.sig K) out) (.done out)

def programWith (K : Logic T L) (s : Search T L) (e : Enabled) (p : Input) : Work (Body T L) :=
  (assemble K s p).run e Work.done

def program (K : Logic T L) (s : Search T L) (p : Input) := programWith K s allRules p

def Pipeline (K : Logic T L) (s : Search T L) (e : Enabled) (p : Input) :=
  Work.Walk e (programWith K s e p)

theorem exactly_one (K : Logic T L) (s : Search T L) (e : Enabled) (p : Input) :
    ∃ r, Pipeline K s e p r ∧ ∀ t, Pipeline K s e p t → t = r :=
  Work.total e _

end Reference.Shared
