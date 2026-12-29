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

-- spec: values.exclusive.elements
def valuesExclusiveElements [DecidableEq T] : Rule (T × T) (T × T) where
  id := "values.exclusive.elements"
  applies _ := true
  says := fun (a,b) =>
    {checks := [decide (a ≠ b)], answers := [("separation obligation", (a,b))]}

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

def lowerAt (p id : String) := Node.mk .lower p id
def coreAt (p id : String) := Node.mk .core p id

-- spec: logic.hole logic.hole.fact elab.hole
def fill (K : Logic T L) (s : Search T L) (h : Header) (flow : Flow T L) (p : String)
    (q : Goal T) : Build T := do
  let a := q.prop K
  let checked := fun (rule : String) t =>
    Build.evidence (lowerAt p rule) (K.hasType flow.logic t a) (.done t)
  if let some t := s.fact flow.logic a then return ← checked "logic.hole.fact" t
  if let some t := s.compute a then return ← checked "logic.hole" t
  if let some t := s.linear flow.logic a then return ← checked "logic.hole" t
  if counter K h q then .reject (lowerAt p "elab.hole")
  else .blocked (lowerAt p "logic.hole") "linear"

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

def closeAt (p : String) (cs : List (Cleanup T L)) (k : Body T L) : Build (Body T L) :=
  cs.foldrM (fun c body => do
    match c with
    | .drop ⟨.loc x,[]⟩ chosen =>
      let v ← Build.act (lowerAt p "values.drop") (Operand.move (.loc x))
      call p chosen.target [.val (← operand p v)] [] [] body
    | .endLocal x => Build.act (coreAt p "core.check.end") (.endE x body)
    | _ => .blocked (lowerAt p "elab.hold") "cleanup") k

def forkBody (site c : String) (l r : Body T L) : Build (Body T L) := do
  let guard ← operand site (.copy (.loc c))
  Build.act (coreAt site "core.check.case") (.case guard ("$arm" ++ site) [("true",none,l),("false",none,r)])

def split (site : String) (j : JoinSummary T L) (arms k : Body T L) : Body T L :=
  .join ("$join" ++ site) j.listed [] k arms

def indexTerm (K : Logic T L) (s : Flow T L) (site x : String) : Build T :=
  let n := lowerAt site "elab.element"
  match s.lookup x with
  | some ⟨_,_,.whole t⟩ => Build.act n (K.indexModel 64 t)
  | _ => .blocked n "unavailable index"

def cycle (p : String) (head exit : JoinSummary T L) (b k : Body T L) : Body T L :=
  .loop ("$loop" ++ p) head.listed [] [] exit.listed [] b k

def transferAt (p : String) (head exit : JoinSummary T L) (q : String) (d : Direction) :
    Build (Body T L) := do
  let n := coreAt q "core.check.loop"
  let label := "$loop" ++ p
  let (j,out) := match d with
    | .again => (head,Stmt.continue label [])
    | .leave => (exit,Stmt.break label [])
  let some edge := j.incoming.lookup q | return ← .blocked n "loop edge"
  closeAt q edge.cleanup (← Build.act n out)

def lower (K : Logic T L) (s : Search T L) (h : Header)
    (edge : String → Direction → Build (Body T L)) (p : String) (k : Body T L) : Plan T L → Build (Body T L)
  | .done => .done k
  | .transfer d => edge p d
  | .loop head exit body next => do
    let send := transferAt p head exit
    let fall := p ++ ".fall"
    let back ← if (head.incoming.lookup fall).isSome then send fall .again else pure k
    let b ← lower K s h send (p ++ ".body") back body
    let rest ← lower K s h edge (p ++ ".next") k next
    Build.act (coreAt p "core.check.loop") (cycle p head exit b rest)
  | .ret o cs => do
    let ret ← Build.act (coreAt p "core.check.return") (Stmt.ret (← operand p o) [])
    closeAt p cs ret
  | .bind x ty o next => do
    let op ← operand p o
    let rest ← lower K s h edge (p ++ ".next") k next
    Build.act (coreAt p "core.check.assign") (.var x ty (.assign (.loc x) (.use op) rest))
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
    let rest ← closeAt p cs ret
    let rhs ← Build.act (coreAt p "core.check.call")
      (RVal.call {callee := .fn c.target} [.val (← operand p o)] [] [] [])
    Build.act (coreAt p "core.check.assign") (.var "$value" ty (.assign (.loc "$value") rhs rest))
  | .elements c x i j n next => do
    let a ← indexTerm K c.before (p ++ ".left") i
    let b ← indexTerm K c.before (p ++ ".right") j
    let first ← fill K s h c.before (p ++ ".left") (.bound a n)
    let second ← fill K s h c.before (p ++ ".right") (.bound b n)
    let (leftIndex,rightIndex) ← RuleSite.one .lower (p ++ ".apart") "separation obligation"
      (a,b) [valuesExclusiveElements]
    let d ← fill K s h c.before (p ++ ".apart") (.apart leftIndex rightIndex)
    let left ← Build.act (coreAt (p ++ ".left") "core.check.element")
      (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc i))) first))
    let right ← Build.act (coreAt (p ++ ".right") "core.check.element")
      (Arg.mut (.elem (.loc x) (← operand p (.copy (.loc j))) second))
    let apart ← Build.act (coreAt p "core.check.apart") [d]
    let rest ← lower K s h edge (p ++ ".next") k next
    call p c.target [left,right] c.posts apart rest
  | .tail c a b => do
    let l ← lower K s h edge (p ++ ".yes") k a
    let r ← lower K s h edge (p ++ ".no") k b
    forkBody p c l r
  | .branch c j a b next => do
    let cleanup := fun tag => ((j.incoming.lookup tag).map Arrival.cleanup).getD []
    let jump ← Build.act (lowerAt p "elab.join") (Stmt.jump ("$join" ++ p) [])
    let l ← lower K s h edge (p ++ ".yes") (← closeAt p (cleanup "true") jump) a
    let r ← lower K s h edge (p ++ ".no") (← closeAt p (cleanup "false") jump) b
    let body ← lower K s h edge (p ++ ".next") k next
    let arms ← forkBody p c l r
    return split p j arms body

def assemble (K : Logic T L) (s : Search T L) (p : Input) : Build (Body T L) := do
  let typed ← typing p
  let plan ← source K typed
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
