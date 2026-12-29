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

inductive Goal (T : Type) where
  | bound (x : T) (n : Nat)
  | apart (x y : T)
  | lt (x y : T)

inductive LowerSite (T : Type) where
  | pair (left right : String)
  | index (name : String)
  | drop (name : String)
  | candidate (term : T) (fromFact : Bool)
  | refute (goal : Goal T) (header : Header)

inductive LowerAnswer (T : Type) where
  | indices (left right : T)
  | term (value : T)
  | place (name : String)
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
    Goal.holds env (match a with
      | .bound x n => .bound (val x) n
      | .apart x y => .apart (val x) (val y)
      | .lt x y => .lt (val x) (val y))

def lowerAt (p id : String) := Node.at .lower p id
def coreAt (p id : String) := Node.at .core p id

-- spec: elab.hole
def elabHole (K : Logic T L) : Rule (LowerInput T L) (LowerAnswer T) where
  id := "elab.hole"
  checkParts := ["no counterexample"]
  applies input := match input.node with | .refute .. => true | _ => false
  says input := match input.node with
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

-- spec: values.drop
def valuesDrop : Rule (LowerInput T L) (LowerAnswer T) where
  id := "values.drop"
  applies i := match i.node with | .drop _ => true | _ => false
  says i := match i.node with
    | .drop x => match i.old.lookup x with
      | some ⟨_,.owned,.whole _⟩ => {answers := [("drop place",.place x)]}
      | _ => {}
    | _ => {}

def lowerRules (K : Logic T L) : List (Rule (LowerInput T L) (LowerAnswer T)) :=
  [valuesExclusiveElements K, elabHole K, logicHoleFact, logicHole, elabElement K, valuesDrop]

def fill (K : Logic T L) (s : Search T L) (h : Header) (flow : Flow T L) (p : String)
    (q : Goal T) : Build T := do
  let a := q.prop K
  let checked := fun hint fromFact => do
    let .term t ← RuleSite.one .lower p "hole term" ⟨.candidate hint fromFact,flow⟩ (lowerRules K)
      | return ← RuleSite.modelError .lower p "hole term"
    Build.evidence (lowerAt p (if fromFact then "logic.hole.fact" else "logic.hole"))
      (K.hasType flow.logic t a) (.done t)
  if let some t := s.fact flow.logic a then return ← checked t true
  if let some t := s.compute a then return ← checked t false
  if let some t := s.linear flow.logic a then return ← checked t false
  RuleSite.check .lower p ["no counterexample"] ⟨.refute q h,flow⟩ (lowerRules K)
  .blocked (lowerAt p "logic.hole") "linear"

abbrev Body := Stmt

-- The Core constructors below build the actual statement at the current
-- site. The end of the walk independently requires the chapter 13 proof.
def operand (p : String) (o : Operand T L) : Build (Operand T L) :=
  match o with
  | .copy q => Build.act (coreAt p "core.check.copy") (.copy q)
  | .move q => Build.act (coreAt p "core.check.move") (.move q)
  | .const c => Build.act (coreAt p "core.check.literal") (.const c)
  | _ => .blocked (coreAt p "core.syntax.places") "operand"

def call (p f : String) (args : List (Arg T L)) (posts : List String) (apart : List T)
    (rest : Body T L) : Build (Body T L) := do
  let rhs ← Build.act (coreAt p "core.check.call")
    (RVal.call {callee := .fn f} args [] posts apart)
  let endTmp ← Build.act (coreAt p "core.check.end") (Stmt.endE "$tmp" rest)
  Build.act (coreAt p "core.check.assign") (.var "$tmp" (.tuple []) (.assign (.loc "$tmp") rhs endTmp))

def closeAt (K : Logic T L) (p : String) (cs : List (Cleanup T L)) (k : Body T L) : Build (Body T L) :=
  cs.foldrM (fun c body => do
    match c with
    | .drop ⟨.loc x,[]⟩ chosen =>
      let .place name ← RuleSite.one .lower p "drop place" ⟨.drop x,chosen.before⟩ (lowerRules K)
        | return ← RuleSite.modelError .lower p "drop place"
      call p chosen.target [.val (← operand p (.move (.loc name)))] [] [] body
    | .endLocal x => Build.act (coreAt p "core.check.end") (.endE x body)
    | _ => .blocked (lowerAt p "elab.hold") "cleanup") k

def forkBody (site c : String) (l r : Body T L) : Build (Body T L) := do
  let guard ← operand site (.copy (.loc c))
  Build.act (coreAt site "core.check.case") (.case guard ("$arm" ++ site) [("true",none,l),("false",none,r)])

def split (site : String) (j : JoinSummary T L) (arms k : Body T L) : Body T L :=
  .join ("$join" ++ site) j.listed [] k arms

def indexTerm (K : Logic T L) (s : Flow T L) (site x : String) : Build T := do
  let .term t ← RuleSite.one .lower site "index model" ⟨.index x,s⟩ (lowerRules K)
    | return ← RuleSite.modelError .lower site "index model"
  return t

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
  closeAt K q edge.cleanup (← Build.act n out)

def lower (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L) : Plan T L → Build (Body T L)
  | .done => .done k
  | .transfer d => edge p d
  | .loop head exit body next => do
    let send := transferAt K p head exit
    let fall := p ++ ".fall"
    let back ← if (head.incoming.lookup fall).isSome then send fall .again else pure k
    let b ← lower K s h send (p ++ ".body") back body
    if exit.incoming.isEmpty then
      let dead ← Build.act (coreAt p "core.check.absurd") (cycleNoExit K p head b)
      return ← Build.act (coreAt p "core.check.loop") dead
    let rest ← lower K s h edge (p ++ ".next") k next
    Build.act (coreAt p "core.check.loop") (cycle p head exit b rest)
  | .ret o cs => do
    let op ← operand p o
    if cs.isEmpty then
      return ← Build.act (coreAt p "core.check.return") (Stmt.ret op [])
    if let .const _ := op then
      let ret ← Build.act (coreAt p "core.check.return") (Stmt.ret op [])
      return ← closeAt K p cs ret
    -- Evaluate the operand while its owner is available. The return
    -- temporary is outside the scopes whose cleanup follows.
    let x := "$return." ++ p
    let saved ← operand p (match op with | .copy _ => .copy (.loc x) | _ => .move (.loc x))
    let ret ← Build.act (coreAt p "core.check.return") (Stmt.ret saved [])
    let rest ← closeAt K p cs ret
    Build.act (coreAt p "core.check.assign") (.var x h.result.core (.assign (.loc x) (.use op) rest))
  | .bind x ty o next => do
    let op ← operand p o
    let rest ← lower K s h edge (p ++ ".next") k next
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) (.use op) rest))
  | .bindCall x ty c o next => do
    let op ← operand p o
    let rhs ← Build.act (coreAt p "core.check.call") (RVal.call {callee := .fn c.target} [.val op] [] [] [])
    let rest ← lower K s h edge (p ++ ".next") k next
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) rhs rest))
  | .unpack x body => do
    let rest ← lower K s h edge p k body
    Build.act (coreAt p "core.check.unpack") (.unpack (.loc x) rest)
  | .call c o next => do
    let op ← operand p o
    let rest ← lower K s h edge (p ++ ".next") k next
    call p c.target [.val op] [] [] rest
  | .result c o ty cs => do
    let val ← operand p (.copy (.loc "$value"))
    let ret ← Build.act (coreAt p "core.check.return") (Stmt.ret val [])
    let rest ← closeAt K p cs ret
    let rhs ← Build.act (coreAt p "core.check.call")
      (RVal.call {callee := .fn c.target} [.val (← operand p o)] [] [] [])
    Build.act (coreAt p "core.check.assign") (.var "$value" ty (.assign (.loc "$value") rhs rest))
  | .elements c x i j n next => do
    let a ← indexTerm K c.before (p ++ ".left") i
    let b ← indexTerm K c.before (p ++ ".right") j
    let first ← fill K s h c.before (p ++ ".left") (.bound a n)
    let second ← fill K s h c.before (p ++ ".right") (.bound b n)
    let .indices leftIndex rightIndex ← RuleSite.one .lower (p ++ ".apart") "separation obligation"
      ⟨.pair i j,c.before⟩ (lowerRules K)
      | return ← RuleSite.modelError .lower p "separation obligation"
    let d ← fill K s h c.before (p ++ ".apart") (.apart leftIndex rightIndex)
    let left ← Build.act (coreAt (p ++ ".left") "core.check.element")
      (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc i))) first))
    let right ← Build.act (coreAt (p ++ ".right") "core.check.element")
      (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc j))) second))
    let apart ← Build.act (coreAt p "core.check.apart") [d]
    let rest ← lower K s h edge (p ++ ".next") k next
    let body ← call p c.target [left,right] c.posts apart rest
    Build.act (coreAt p "core.check.call.part") body
  | .tail c a b => do
    let l ← lower K s h edge (p ++ ".yes") k a
    let r ← lower K s h edge (p ++ ".no") k b
    forkBody p c l r
  | .branch c j a b next => do
    let cleanup := fun tag => ((j.incoming.lookup tag).map Arrival.cleanup).getD []
    let jump := Stmt.jump ("$join" ++ p) []
    let l ← lower K s h edge (p ++ ".yes") (← closeAt K p (cleanup "true") jump) a
    let r ← lower K s h edge (p ++ ".no") (← closeAt K p (cleanup "false") jump) b
    let body ← lower K s h edge (p ++ ".next") k next
    let arms ← forkBody p c l r
    Build.act (coreAt p "core.check.join") (split p j arms body)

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
