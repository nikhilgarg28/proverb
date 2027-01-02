import Reference.FinishSource
namespace Reference.Shared
open Proverb.CoreSpec
variable {T L : Type} [DecidableEq T] [Connectives L]

-- Each offered term must still typecheck under the supplied Logic.
-- None from linear is an unavailable solver, never evidence against a goal.
structure Search (T L : Type) where
  fact : List (String × L) → L → Option T
  compute : L → Option T
  linear : List (String × L) → L → Option T
  pendingConversion : L → L → Bool := fun _ _ => false
  pendingRule : List (String × L) → L → Option String := fun _ _ => none
  world : World := {}
  checks : World → List (String × L) → T → L → Bool
  counter : World → List (String × L) → L → Bool := fun _ _ _ => false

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
  | refute (counterexample : Bool)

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

def lowerAt (p id : String) := Node.at .lower p id
def coreAt (p id : String) := Node.at .core p id

-- spec: elab.hole
def elabHole : Rule (LowerInput T L) (LowerAnswer T) where
  id := "elab.hole"
  checkParts := ["no counterexample"]
  applies input := match input.node with | .refute .. => true | _ => false
  says input := match input.node with
    | .refute found => {checks := [("no counterexample",!found)]}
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
  [valuesExclusiveElements K, elabHole, logicHoleFact, logicHole, elabElement K, valuesDrop]

def checkHole (K : Logic T L) (flow : Flow T L) (p : String) (q : Goal T)
    (proof : T) (fromFact : Bool) : Build T := do
  let .term t ← RuleSite.one .lower p "hole term" ⟨.candidate proof fromFact,flow⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "hole term"
  Build.evidence (lowerAt p (if fromFact then "logic.hole.fact" else "logic.hole"))
    (K.hasType flow.logic t (q.prop K)) (.done t)

def fill (K : Logic T L) (s : Search T L) (_h : Header) (flow : Flow T L) (p : String)
    (q : Goal T) : Build T :=
  let a := q.prop K
  match s.fact flow.logic a with
  | some t => checkHole K flow p q t true
  | none => match s.compute a with
    | some t => checkHole K flow p q t false
    | none => match s.linear flow.logic a with
      | some t => checkHole K flow p q t false
      | none =>
        Build.stage (RuleSite.check .lower p ["no counterexample"] ⟨.refute (s.counter s.world flow.logic a),flow⟩ (lowerRules K))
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
  h.params.map Prod.fst ++ h.needs.zipIdx.map (fun (_,i) => h.needName i)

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
  | .unpack q :: cs =>
    Build.stage (closeAt K p k live cs) fun body =>
    Build.act (coreAt p "core.check.unpack") (.unpack q body)
  | .clear q :: cs =>
    Build.stage (closeAt K p k live cs) fun body =>
    Build.act (coreAt p "core.check.clear") (.clear q body)
  | .endLocal x :: cs =>
    Build.stage (closeAt K p k (live.filter (· != x)) cs) fun body =>
    Build.act (coreAt p "core.check.end") (.endE x body)
  | _ => .blocked (lowerAt p "elab.hold") "cleanup"

def forkBody (site c : String) (l r : Body T L) : Build (Body T L) := do
  let guard ← operand site (.copy (.loc c))
  Build.act (coreAt site "core.check.case") (.case guard ("$arm" ++ site) [("true",none,l),("false",none,r)])

def split (site : String) (j : JoinSummary T L) (arms k : Body T L) : Body T L :=
  .join ("$join" ++ site) j.listed j.params k arms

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
  .loop ("$loop" ++ p) head.listed head.params (head.argsFor "entry") exit.listed exit.params b k

-- A breakless loop's exit requires False (core.check.absurd). Neither
-- a synthetic result value nor an abort authority is needed.
def falseExitName (p : String) := "$never." ++ p

def falseExit (K : Logic T L) (site : String) : List (String × L) :=
  [(falseExitName site,K.falseProp)]

def cycleNoExit (K : Logic T L) (p : String) (head : JoinSummary T L) (b : Body T L) : Body T L :=
  .loop ("$loop" ++ p) head.listed head.params (head.argsFor "entry") [] (falseExit K p) b (.absurd (K.var (falseExitName p)))

def transferAt (K : Logic T L) (p : String) (head exit : JoinSummary T L) (q : String) (d : Direction) :
    Build (Body T L) := do
  let n := coreAt q "core.check.loop"
  let label := "$loop" ++ p
  let (j,out) := match d with
    | .again => (head,Stmt.continue label (head.argsFor q))
    | .leave => (exit,Stmt.break label (exit.argsFor q))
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

-- Search only proposes. An invalid proposal is a model error, while
-- an invalid term supplied by the program is a rejection.
def equalityProof (K : Logic T L) (s : Search T L) (p rule : String) (flow : Flow T L)
    (goal : L) : Build T := do
  let fact := s.fact flow.logic goal
  let some value := fact <|> s.compute goal <|> s.linear flow.logic goal
    | if let some pending := s.pendingRule flow.logic goal then
        return ← .blocked (lowerAt p rule) pending
      else if let some contradiction := s.fact flow.logic K.falseProp then
        if s.checks s.world flow.logic contradiction K.falseProp then
          return ← .reject (lowerAt p rule)
        else return ← RuleSite.modelError .lower p "invalid contradiction candidate"
      else if !s.counter s.world flow.logic goal then
        return ← .blocked (lowerAt p rule) "equality search"
      else return ← .reject (lowerAt p rule)
  let .term t ← RuleSite.one .lower p "hole term" ⟨.candidate value fact.isSome,flow⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower p "hole term"
  unless s.checks s.world flow.logic t goal do
    return ← RuleSite.modelError .lower p "invalid proof candidate"
  Build.evidence (lowerAt p rule) (K.hasType flow.logic t goal) (.done t)

def proofAt (K : Logic T L) (s : Search T L) (p rule : String) (flow : Flow T L)
    (goal : L) (name : Option String) : Build T := do
  let some x := name | return ← equalityProof K s p rule flow goal
  -- spec: logic.prove
  -- Explicit procedures may only use the selected procedure. A locally
  -- bound proof of the same name still goes through ordinary checking.
  if rule == "logic.prove" && !flow.names.contains x && (x == "compute" || x == "linear") then
    let some t := if x == "compute" then s.compute goal else s.linear flow.logic goal
      | if x == "linear" then return ← .blocked (lowerAt p rule) "linear"
        else return ← .reject (lowerAt p rule)
    unless s.checks s.world flow.logic t goal do
      return ← RuleSite.modelError .lower p "invalid proof candidate"
    return ← Build.evidence (lowerAt p rule) (K.hasType flow.logic t goal) (.done t)
  let t := K.var x
  unless s.checks s.world flow.logic t goal do
    if (flow.logic.lookup x).any (fun written => s.pendingConversion written goal) then
      return ← .blocked (lowerAt p rule) "bound conversion"
    return ← .reject (lowerAt p rule)
  Build.evidence (lowerAt p rule) (K.hasType flow.logic t goal) (.done t)

-- Exec.fresh is global within a function. A call binds its mutable
-- outputs in argument order and then its result, even when discarded.
-- Empty entries reserve those unused results, including drop glue.
private def cleanupSlots (cs : List (Cleanup T L)) : List String :=
  cs.filterMap fun | .drop .. => some "" | _ => none

private def stepSlots (steps : List (Construction T L)) : List String :=
  steps.flatMap fun
    | .borrowCall _ _ _ _ _ _ _ names => names
    | .invoke _ _ _ _ result => [result]
    | .dropSaved .. | .putPart _ _ _ (some (_,some _)) => [""]
    | _ => []

private def arrivalSlots (j : JoinSummary T L) (tag : String) :=
  ((j.incoming.lookup tag).map fun a => cleanupSlots a.cleanup).getD []

mutual
private def callSlots (edge : String → Direction → List String) (p : String) :
    Plan T L → List String
  | .done | .absurd .. => []
  | .transfer d => edge p d
  | .prepare steps k => stepSlots steps ++ callSlots edge p k
  | .store steps k => stepSlots steps ++ callSlots edge (p ++ ".next") k
  | .ret _ cs _ _ _ => cleanupSlots cs
  | .result _ _ _ cs => "" :: cleanupSlots cs
  | .unpack _ k => callSlots edge p k
  | .bind _ _ _ k | .declare _ _ k | .prove _ _ k _ _ => callSlots edge (p ++ ".next") k
  | .call _ _ k => "" :: callSlots edge (p ++ ".next") k
  | .bindCall x _ c _ k => callResultName p x c.after :: callSlots edge (p ++ ".next") k
  | .elements c _ _ _ _ k =>
    let (a,b) := indexedVersions c.before p
    a :: b :: "" :: callSlots edge (p ++ ".next") k
  | .tail _ a b => callSlots edge (p ++ ".yes") a ++ callSlots edge (p ++ ".no") b
  | .branch _ j a b k =>
    callSlots edge (p ++ ".yes") a ++ arrivalSlots j "true" ++
    callSlots edge (p ++ ".no") b ++ arrivalSlots j "false" ++ callSlots edge (p ++ ".next") k
  | .matchPlace arm cs k =>
    callSlots edge (p ++ ".arm") arm ++ cleanupSlots cs ++ callSlots edge (p ++ ".next") k
  | .matchEnum _ _ arms j k => armSlots edge p j arms ++ callSlots edge (p ++ ".next") k
  | .loop head exit body k =>
    let send := fun q d => arrivalSlots (match d with | .again => head | .leave => exit) q
    callSlots send (p ++ ".body") body ++ arrivalSlots head (p ++ ".fall") ++
      callSlots edge (p ++ ".next") k
termination_by structural plan => plan

private def armSlots (edge : String → Direction → List String) (p : String)
    (j : Option (JoinSummary T L)) : List (String × Option (List String) × Plan T L) → List String
  | [] => []
  | (v,_,arm)::rest => callSlots edge (p ++ "." ++ v) arm ++
      (j.map fun a => arrivalSlots a v).getD [] ++ armSlots edge p j rest
termination_by structural arms => arms
end

structure Emission (T L : Type) where
  term : T → T := id
  sort : L → L := id

def Emission.forPlan [JoinOps T L] (plan : Plan T L) : Emission T L :=
  let slots := callSlots (fun _ _ => []) "body" plan
  if slots.isEmpty then {} else
    let names := slots.zipIdx.filterMap fun (x,n) => if x.isEmpty then none else some (x,s!"%{n}")
    let rename := fun x => (names.lookup x).getD x
    ⟨JoinOps.renameTerm (L := L) rename,JoinOps.renameSort (T := T) rename⟩

def Emission.join (e : Emission T L) (j : JoinSummary T L) : JoinSummary T L :=
  {j with
    listed := j.listed.map fun v => {v with value := v.value.map e.term}
    params := j.params.map fun (x,a) => (x,e.sort a)
    edgeArgs := j.edgeArgs.map fun (tag,args) =>
      (tag,args.map fun | .term t => .term (e.term t))
    args := j.args.map fun | .term t => .term (e.term t)}

def returnProofs (emit : Emission T L) (K : Logic T L) (s : Search T L) (p : String) (h : Header)
    (flow : Flow T L) (v : T) (slots : Contract.Slots (Option String) := .omitted) :
    Build (List (LArg T L)) := do
  let supplied ← contractSlots (lowerAt p) ((h.sig K).gives.map Prod.fst) slots
  unless supplied.length == h.finalEquals.length + h.gives.length do
    return ← .blocked (lowerAt p "fn.contract.final") "unavailable postcondition type"
  let mut proofs := []
  for ((x,y),name) in h.finalEquals.zip supplied do
    let some ⟨_,_,.whole v⟩ := flow.lookup x
      | return ← .blocked (lowerAt p "fn.contract.final") "unavailable output"
    let some goal := K.eqAt flow.logic v (K.var y)
      | return ← .blocked (lowerAt p "fn.contract.final") "final equality"
    proofs := LArg.term (emit.term (← proofAt K s p "fn.contract.final" flow goal name.join)) :: proofs
  for ((_,q),name) in h.gives.zip (supplied.drop h.finalEquals.length) do
    let inst := ({} : Inst T L).bind h.resultName v
    let goal := K.subst inst (q.prop K ((h.resultName,.val,h.result)::h.params))
    proofs := LArg.term (emit.term (← proofAt K s p "fn.contract.return" flow goal name.join)) :: proofs
  return proofs.reverse

-- spec: elab.element core.check.element values.exclusive.elements
-- Use the saved operand at entry for both the bound and separation.
-- Fixed arrays cannot change length between capture and call.
def lowerArguments (emit : Emission T L) (K : Logic T L) (s : Search T L) (h : Header) (entry : Flow T L)
    (p : String) (args : List (CallOperand T L)) : Build (List (Arg T L) × List T) := do
  let mut operands := []
  let mut proofs := []
  let mut elements : List (String × Mode × String × T) := []
  for arg in args do
    match arg with
    | .ready a => operands := a :: operands
    | .element mode x slot index n _ =>
      let site := p ++ "." ++ slot
      let bound ← fill K s h entry site (.bound index n)
      let op ← operand site (.copy (.loc slot))
      let place ← Build.act (coreAt site "core.check.element") (Place.elem (.loc x) op (emit.term bound))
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
        proofs := (← Build.act (coreAt site "core.check.apart") (emit.term proof)) :: proofs
    rest := later
  return (operands.reverse,proofs.reverse)

def constructAt (emit : Emission T L) (K : Logic T L) (s : Search T L) (h : Header) (p : String) (body : Body T L) : List (Construction T L) → Build (Body T L)
  | [] => pure body
  | step::steps => do
    let rest ← constructAt emit K s h p body steps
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
    | .borrowCall x ty f pending entry needs posts _ =>
      let (args,apart) ← lowerArguments emit K s h entry p pending
      let mut proofs := []
      for (q,name) in needs do
        proofs := LArg.term (emit.term (← proofAt K s p "fn.contract.discharge" entry q name)) :: proofs
      put x ty (← Build.act (coreAt p "core.check.call") (.call {callee := .fn f} args proofs.reverse posts apart))
    | .invoke x ty f arg _ =>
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
def consumeAt (emit : Emission T L) (K : Logic T L) (s : Search T L) (h : Header) (p : String) (body : Body T L) (steps : List (Construction T L)) : Build (Body T L) :=
  match body with
  | .var x ty (.assign q rhs tail) =>
    constructAt emit K s h p (.var x ty (.assign q rhs (endConstruction steps tail))) steps
  | .ret .. => constructAt emit K s h p body steps
  | _ => RuleSite.modelError .lower p "expected a construction consumer"

mutual
def lowerWith (emit : Emission T L) (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L)
    (live : List String) : Plan T L → Build (Body T L)
  | .absurd flow name => do
    let t ← proofAt K s p "logic.unreachable" flow K.falseProp name
    Build.act (coreAt p "core.check.absurd") (.absurd (emit.term t))
  | .done => .done k
  | .prepare steps next =>
    Build.stage (lowerWith emit K s h edge p k (constructionNames steps ++ live) next) fun rest =>
    consumeAt emit K s h p rest steps
  | .transfer d => edge p d
  | .loop head exit body next => do
    let head := emit.join head
    let exit := emit.join exit
    let send := transferAt K p head exit
    let fall := p ++ ".fall"
    let back ← if (head.incoming.lookup fall).isSome then send fall .again else pure k
    let b ← lowerWith emit K s h send (p ++ ".body") back live body
    if exit.incoming.isEmpty then
      let dead ← Build.act (coreAt p "core.check.absurd") (cycleNoExit K p head b)
      return ← Build.act (coreAt p "core.check.loop") dead
    let rest ← lowerWith emit K s h edge (p ++ ".next") k live next
    Build.act (coreAt p "core.check.loop") (cycle p head exit b rest)
  | .ret o cs flow value slots =>
    Build.stage (returnProofs emit K s p h flow value slots) fun proofs =>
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
    Build.stage (lowerWith emit K s h edge (p ++ ".next") k (x::live) next) fun rest =>
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) (.use op) rest))
  | .declare x ty next => do
    bindSlot p live x
    let rest ← lowerWith emit K s h edge (p ++ ".next") k (x::live) next
    Build.act (coreAt p "core.check.assign") (.var x ty rest)
  | .store steps next => do
    let rest ← lowerWith emit K s h edge (p ++ ".next") k live next
    constructAt emit K s h p (endConstruction steps rest) steps
  | .bindCall x ty c o next =>
    let result := callResultName p x c.after
    Build.stage (bindSlot p live x) fun () =>
    Build.stage (bindSlot p (x::live) result) fun () =>
    Build.stage (operand p o) fun op =>
    Build.stage (Build.act (coreAt p "core.check.call")
      (RVal.call {callee := .fn c.target} [.val op] [] [] [])) fun rhs =>
    Build.stage (lowerWith emit K s h edge (p ++ ".next") k (result::x::live) next) fun rest =>
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) rhs rest))
  | .unpack x body =>
    Build.stage (lowerWith emit K s h edge p k live body) fun rest =>
    Build.act (coreAt p "core.check.unpack") (.unpack (.loc x) rest)
  | .prove flow goal next byName binder => do
    let proof ← proofAt K s p "logic.prove" flow goal byName
    let rest ← lowerWith emit K s h edge (p ++ ".next") k live next
    match binder with
    | none => return rest
    | some x => return .letE x (emit.sort goal) (emit.term proof) rest
  | .call c o next =>
    Build.stage (operand p o) fun op =>
    Build.stage (lowerWith emit K s h edge (p ++ ".next") k live next) fun rest =>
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
    Build.stage (elementArgs p x i j (emit.term first) (emit.term second)) fun args =>
    Build.stage (Build.act (coreAt p "core.check.apart") [emit.term distinct]) fun apart =>
    Build.stage (lowerWith emit K s h edge (p ++ ".next") k after next) fun rest =>
    Build.stage (call p c.target args c.posts apart rest (freshSlot (after ++ c.before.names) "$tmp"))
      (Build.act (coreAt p "core.check.call.part"))
  | .matchPlace arm cleanup next => do
    let rest ← lowerWith emit K s h edge (p ++ ".next") k live next
    let ending ← closeAt K (p ++ ".arm") rest live cleanup
    lowerWith emit K s h edge (p ++ ".arm") ending live arm
  | .matchEnum value tag arms summary next => do
    let op ← operand p value
    let summary := summary.map emit.join
    let bodies ← lowerMatchArms emit K s h edge p k live summary arms
    let arms ← Build.act (coreAt p "core.check.case") (.case op tag bodies)
    match summary with
    | none => pure arms
    | some j =>
      let rest ← lowerWith emit K s h edge (p ++ ".next") k live next
      Build.act (coreAt p "core.check.join") (split p j arms rest)
  | .tail c a b => do
    let l ← lowerWith emit K s h edge (p ++ ".yes") k live a
    let r ← lowerWith emit K s h edge (p ++ ".no") k live b
    forkBody p c l r
  | .branch c j a b next => do
    let j := emit.join j
    let cleanup := fun tag => ((j.incoming.lookup tag).map Arrival.cleanup).getD []
    let jump := fun tag => Stmt.jump ("$join" ++ p) (j.argsFor tag)
    let l ← lowerWith emit K s h edge (p ++ ".yes") (← closeAt K p (jump "true") live (cleanup "true")) live a
    let r ← lowerWith emit K s h edge (p ++ ".no") (← closeAt K p (jump "false") live (cleanup "false")) live b
    let body ← lowerWith emit K s h edge (p ++ ".next") k live next
    let arms ← forkBody p c l r
    Build.act (coreAt p "core.check.join") (split p j arms body)
termination_by structural plan => plan

def lowerMatchArms (emit : Emission T L) (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L)
    (live : List String) (summary : Option (JoinSummary T L)) :
    List (String × Option (List String) × Plan T L) →
      Build (List (String × Option (List String) × Body T L))
  | [] => pure []
  | (variant,binds,body)::rest => do
    let names := binds.getD [] ++ live
    let arm := p ++ "." ++ variant
    let jump := Stmt.jump ("$join" ++ p) ((summary.map (fun j => j.argsFor variant)).getD [])
    let cleanup := (summary.bind (fun j => j.incoming.lookup variant)).map Arrival.cleanup
    let ending ← match cleanup with
      | some cs => closeAt K arm jump names cs
      | none => pure k
    let body ← lowerWith emit K s h edge arm ending names body
    return (variant,binds,body)::(← lowerMatchArms emit K s h edge p k live summary rest)
termination_by structural arms => arms
end

def lower (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L) :
    Plan T L → Build (Body T L) :=
  lowerWith {} K s h edge p k (headerNames h)

variable [DecidableEq L]

variable [JoinOps T L]

def assemble (K : Logic T L) (s : Search T L) (p : Input)
    (rules : SourceRules T L := sourceRules K) : Build (Body T L) := do
  let typed ← typing p
  let plan ← source K rules typed
  let out ← lowerWith (Emission.forPlan plan) K {s with world := typed.world} typed.header (fun q _ => .blocked (coreAt q "core.check.loop") "outside loop")
    "body" (.ret (.const .unit) []) (headerNames typed.header) plan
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
