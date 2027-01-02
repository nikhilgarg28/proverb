import Reference.FinishLower
import Proverb.CoreSpec.Exec

/-! A concrete instance for the tests, outside the judgments. No text
encoding of propositions. Only the represented terms have typing rules. -/
namespace Reference.Shared.Sample
open Proverb.CoreSpec

inductive Label where
  | lt | equal | ne | conj | disj | imp | neg | bot
  deriving DecidableEq

inductive Projection where
  | left | right | double | injLeft | injRight | consequent | denied
  deriving DecidableEq

inductive Step where
  | pair | apply | contra | denyLeft | denyRight | conflict | ruleLeft | ruleRight
  deriving DecidableEq

inductive Term where
  | intro (negative : Bool) (name : String) (annotation body : Term)
  | formula (op : Label) (a b : Term)
  | select (op : Projection) (proof annotation : Term)
  | combine (op : Step) (p q : Term)
  | var (x : String)
  | boundProof (i n : Nat)
  | apartProof (i j : Nat)
  | reflexivity (t : Term)
  | symmetry (proof : Term)
  | trans (first second : Term)
  | compared (op : CmpOp) (x y : Term)
  | guardFact (equation arm : Term)
  | clash (left right : Term)
  | contradiction (evidence : Term)
  | unfoldDef (name : String)
  | project (proof : Term) (field : String)
  | recordBase (name : String)
  | numeral (n : Nat)
  | value (c : Const)
  | field (base : Term) (f : String)
  | setField (base : Term) (f : String) (value : Term)
  | elem (base i : Term)
  | write (base i newValue : Term)
  | opaque
  deriving DecidableEq

def Term.readField (f : String) : Term → Term
  | .setField base name v => if f == name then v else base.readField f
  | t => .field t f

def Term.index : Term → Term
  | .value (.int (.ofNat n) _ false _) => .numeral n
  | t => t

inductive SortOf where
  | conj (a b : SortOf)
  | disj (a b : SortOf)
  | imp (a b : SortOf)
  | neg (a : SortOf)
  | falseProp
  | equal (x y : Term)
  | arbitrary (ty : Ty) | unknown (ty : Ty)
  | definition (ty : Ty) (rhs : Term)
  | snap (ty : Ty) | lt (i j : Term) | ne (i j : Term) | arm (cond : Term) (tag : String) | unavailable
  deriving DecidableEq

instance : Connectives SortOf := ⟨.conj,.disj,.imp,.neg⟩

def SortOf.mapTerms (sub : Term → Term) : SortOf → SortOf
  | .conj a b => .conj (a.mapTerms sub) (b.mapTerms sub)
  | .disj a b => .disj (a.mapTerms sub) (b.mapTerms sub)
  | .imp a b => .imp (a.mapTerms sub) (b.mapTerms sub)
  | .neg a => .neg (a.mapTerms sub)
  | .definition ty t => .definition ty (sub t)
  | .arm t tag => .arm (sub t) tag
  | .equal a b => .equal (sub a) (sub b)
  | .lt a b => .lt (sub a).index (sub b).index
  | .ne a b => .ne (sub a).index (sub b).index
  | other => other

-- An annotation describes the missing side of an introduction. It never
-- supplies evidence on its own.
private def encode : SortOf → Option Term
  | .falseProp => some (.formula .bot .opaque .opaque)
  | .lt a b => some (.formula .lt a b)
  | .ne a b => some (.formula .ne a b)
  | .equal a b => some (.formula .equal a b)
  | .conj a b => do return .formula .conj (← encode a) (← encode b)
  | .disj a b => do return .formula .disj (← encode a) (← encode b)
  | .imp a b => do return .formula .imp (← encode a) (← encode b)
  | .neg a => do return .formula .neg (← encode a) .opaque
  | _ => none

private def decode : Term → Option SortOf
  | .formula .bot _ _ => some .falseProp
  | .formula .lt a b => some (.lt a b)
  | .formula .ne a b => some (.ne a b)
  | .formula .equal a b => some (.equal a b)
  | .formula .conj a b => do return .conj (← decode a) (← decode b)
  | .formula .disj a b => do return .disj (← decode a) (← decode b)
  | .formula .imp a b => do return .imp (← decode a) (← decode b)
  | .formula .neg a _ => do return .neg (← decode a)
  | _ => none

private def decidableAtom : SortOf → Bool
  | .lt .. | .ne .. | .equal .. => true
  | _ => false

private def projectFact (op : Projection) (ann : Term) (p : SortOf) : Option SortOf := do
  match op,p with
  | .left,.conj a _ => return a
  | .right,.conj _ b => return b
  | .left,.neg (.disj a _) => return .neg a
  | .right,.neg (.disj _ b) | .right,.neg (.imp _ b) => return .neg b
  | .left,.neg (.imp a _) | .double,.neg (.neg a) =>
    guard (decidableAtom a)
    return a
  | .injLeft,a => return .disj a (← decode ann)
  | .injRight,b => return .disj (← decode ann) b
  | .consequent,b => return .imp (← decode ann) b
  | .denied,.neg a => return .imp a (← decode ann)
  | _,_ => none

private def combineFact (op : Step) (p q : SortOf) : Option SortOf := do
  match op,p,q with
  | .pair,a,b => return .conj a b
  | .apply,.imp a b,c => guard (a = c); return b
  | .contra,.imp a b,.neg c => guard (b = c); return .neg a
  | .denyLeft,.neg (.conj a b),c => guard (b = c); return .neg a
  | .denyRight,.neg (.conj a b),c => guard (a = c); return .neg b
  | .conflict,a,.neg c => guard (a = c); return .falseProp
  | .ruleLeft,.disj a b,.neg c => guard (a = c); return b
  | .ruleRight,.disj a b,.neg c => guard (b = c); return a
  | _,_,_ => none

def inferIn (world : World) (ctx : List (String × SortOf)) : Term → Option SortOf
  | .var x => (ctx.lookup x).map fun
    | .arbitrary ty | .unknown ty | .definition ty _ => .snap ty
    | ty => ty
  | .value (.int _ w s z) => some (.snap (.int w s z))
  | .value (.bool _) => some (.snap .bool)
  | .value _ => some (.snap .unit)
  | .recordBase name => some (.snap (.record name))
  | .field base f => do
    let .snap (.record name) ← inferIn world ctx base | none
    let owner ← world.records.lookup name
    return .snap (← owner.fields.lookup f)
  | .setField base _ _ => do
    let .snap (.record name) ← inferIn world ctx base | none
    return .snap (.record name)
  | .project p f => do
    let .equal a b ← inferIn world ctx p | none
    return .equal (a.readField f) (b.readField f)
  | .unfoldDef x => do
    let .definition _ t ← ctx.lookup x | none
    return .equal (.var x) t
  | .boundProof i n => if i < n then some (.lt (.numeral i) (.numeral n)) else none
  | .apartProof i j => if i ≠ j then some (.ne (.numeral i) (.numeral j)) else none
  | .reflexivity t => some (.equal t t)
  | .symmetry p => do
    match ← inferIn world ctx p with
    | .ne i j => return .ne j i
    | .equal i j => return .equal j i
    | _ => none
  | .intro negative name ann body => do
    let a ← decode ann
    let b ← inferIn world ((name,a)::ctx) body
    if negative then
      guard (b = .falseProp)
      return .neg a
    return .imp a b
  | .select op p ann => do projectFact op ann (← inferIn world ctx p)
  | .combine op p q => do
    match ← inferIn world ctx p, ← inferIn world ctx q with
    | a,b => combineFact op a b
  | .compared op p q => do
    match ← inferIn world ctx p, ← inferIn world ctx q with
    | .snap .bool, .snap .bool =>
      if op = .eq ∨ op = .ne then some (.snap .bool) else none
    | .snap (.int i false a), .snap (.int j false b) =>
      if i = j ∧ a = b then some (.snap .bool) else none
    | _, _ => none
  | .guardFact p q => do
    match ← inferIn world ctx p, ← inferIn world ctx q with
    | .equal (.var x) (.compared op a b), .arm (.var y) tag =>
      guard (x = y ∧ (tag = "true" ∨ tag = "false"))
      let yes := tag == "true"
      match op with
      | .eq | .ne =>
        if yes == (op == .eq) then return .equal a b
        return .ne a.index b.index
      | .lt | .ge =>
        let q := SortOf.lt a.index b.index
        return if yes == (op == .lt) then q else .neg q
      | .gt | .le =>
        let q := SortOf.lt b.index a.index
        return if yes == (op == .gt) then q else .neg q
    | _, _ => none
  | .clash p q => do
    match ← inferIn world ctx p, ← inferIn world ctx q with
    | .equal a b, .ne c d =>
      if a.index = c ∧ b.index = d then some .falseProp else none
    | .lt a b, .neg (.lt c d) =>
      if a = c ∧ b = d then some .falseProp else none
    | .arm (.var a) l, .arm (.var b) r =>
      if a = b ∧ l ≠ r then some .falseProp else none
    | _, _ => none
  | .trans p q => do
    match ← inferIn world ctx p, ← inferIn world ctx q with
    | .equal a b, .equal c d => if b = c then some (.equal a d) else none
    | .equal a b, .lt c d => if b.index = c then some (.lt a.index d) else none
    | .lt a b, .equal c d => if b = c.index then some (.lt a d.index) else none
    | _, _ => none
  | .contradiction evidence => do
    match ← inferIn world ctx evidence with
    | .lt x y =>
      if x = y then return .falseProp
      let .numeral a := x | none
      let .numeral b := y | none
      guard (b ≤ a)
      return .falseProp
    | .equal x y =>
      let .numeral a := x.index | none
      let .numeral b := y.index | none
      guard (a ≠ b)
      return .falseProp
    | _ => none
  | _ => none

abbrev infer := inferIn {}

def lookup (ctx : List (String × SortOf)) (q : SortOf) : Option Term :=
  (ctx.find? fun p => decide (p.2 = q)).map (fun p => .var p.1)

-- A partial interpretation. Missing inputs request a choice from the
-- search. Unsupported syntax has no interpretation in this fragment.
namespace Counter
inductive Key where
  | var (name : String)
  | field (owner : Nat) (name : String)
  | elem (owner index : Nat)
  deriving DecidableEq

abbrev Env := List (Key × Nat)
abbrev Eval := Except (Option Key)

def read (env : Env) (key : Key) : Eval Nat :=
  match env.lookup key with
  | some n => .ok n
  | none => .error (some key)

-- Composite values only identify projection owners. They cannot be
-- compared directly, since equal fields would force equal records.
def fits (ty : Ty) (n : Nat) : Bool :=
  match ty with
  | .bool => n <= 1
  | .int w signed _ => n < 2^(if signed then w-1 else w)
  | .record _ | .array .. => true
  | _ => false

abbrev Ctx := List (String × SortOf)

def assigned (env : Env) (key : Key) (ty : Ty) : Eval (Ty × Nat) := do
  let n ← read env key
  if !fits ty n then throw none
  return (ty,n)

def value (w : World) (ctx : Ctx) (env : Env) : Term → Eval (Ty × Nat)
  | .var x => match ctx.lookup x with
    | some (.snap ty) | some (.arbitrary ty) | some (.definition ty _) => assigned env (.var x) ty
    | _ => .error none
  | .numeral n => .ok (Ty.word,n)
  | .value (.int (.ofNat n) bits s z) =>
    let t := Ty.int bits s z
    if fits t n then .ok (t,n) else .error none
  | .value (.bool b) => .ok (.bool,if b then 1 else 0)
  | .compared op t u => do
    let (a,i) ← value w ctx env t
    let (b,j) ← value w ctx env u
    unless a == b && (a == .bool || (a matches .int _ false _)) do throw none
    let test : Bool := match op with
      | .eq => i == j
      | .ne => i != j
      | .lt => decide (i < j)
      | .gt => decide (i > j)
      | .le => decide (i ≤ j)
      | .ge => decide (i ≥ j)
    return (.bool, if test then 1 else 0)
  | .field t f => do
    let (.record name,id) ← value w ctx env t | throw none
    let some record := w.records.lookup name | throw none
    let some ty := record.fields.lookup f | throw none
    assigned env (.field id f) ty
  | .elem t i => do
    let (.array elem len,id) ← value w ctx env t | throw none
    let (.int ..,idx) ← value w ctx env i | throw none
    if idx >= len then throw none
    assigned env (.elem id idx) elem
  | _ => .error none

def scalar (w : World) (ctx : Ctx) (env : Env) (t : Term) : Eval Nat := do
  match ← value w ctx env t with
  | (.int ..,n) | (.bool,n) => return n
  | _ => throw none

def holds (w : World) (ctx : Ctx) (env : Env) : SortOf → Eval Bool
  | .conj a b => do return (← holds w ctx env a) && (← holds w ctx env b)
  | .disj a b => do return (← holds w ctx env a) || (← holds w ctx env b)
  | .imp a b => do return !(← holds w ctx env a) || (← holds w ctx env b)
  | .neg a => do return !(← holds w ctx env a)
  | .falseProp => .ok false
  | .snap _ | .arbitrary _ => .ok true
  | .equal a b => do return (← scalar w ctx env a) == (← scalar w ctx env b)
  | .ne a b => do return (← scalar w ctx env a) != (← scalar w ctx env b)
  | .lt a b => do return decide ((← scalar w ctx env a) < (← scalar w ctx env b))
  | .arm t tag => do
    if tag != "true" && tag != "false" then throw none
    let (.bool,b) ← value w ctx env t | throw none
    return b == (if tag == "true" then 1 else 0)
  | .definition .. | .unknown _ | .unavailable => .error none

def constraint (entry : String × SortOf) : SortOf :=
  match entry.2 with
  | .definition _ t => .equal (.var entry.1) t
  | fact => fact

def satisfies (w : World) (env : Env) (ctx : List (String × SortOf)) : Eval Bool :=
  ctx.allM fun entry =>
    match entry.2, env.lookup (.var entry.1) with
    | .snap ty, some n | .arbitrary ty, some n => .ok (fits ty n)
    | _, _ => holds w ctx env (constraint entry)

def check (w : World) (env : Env) (ctx : List (String × SortOf)) (goal : SortOf) : Eval Bool := do
  if ← satisfies w env ctx then return !(← holds w ctx env goal)
  return false

def Follows (w : World) (ctx : List (String × SortOf)) (goal : SortOf) : Prop :=
  ∀ env, satisfies w env ctx = .ok true → holds w ctx env goal = .ok true

theorem refutes {w env ctx goal} (ok : check w env ctx goal = .ok true) :
    ¬ Follows w ctx goal := by
  intro entails
  cases h : satisfies w env ctx with
  | error => simp [check,h,bind,Except.bind] at ok
  | ok b =>
    cases b with
    | false => simp [check,h,bind,Except.bind,pure,Except.pure] at ok
    | true => simp [check,h,entails env h,bind,Except.bind,pure,Except.pure] at ok

def literals : Term → List Nat
  | .numeral n | .value (.int (.ofNat n) ..) => [n,n+1,n-1]
  | .field a _ => literals a
  | .elem a b => literals a ++ literals b
  | _ => []

def choices : SortOf → List Nat
  | .conj a b | .disj a b | .imp a b => choices a ++ choices b
  | .neg a => choices a
  | .equal a b | .lt a b | .ne a b => literals a ++ literals b
  | _ => []

-- Stop after a bounded number of partial assignments, even for a
-- contradictory context. Only a successful evaluation licenses refusal.
def find (ctx : Ctx) (goal : SortOf) (w : World := {}) : Bool := Id.run do
  let ns := ([0,1] ++ choices goal ++ ctx.flatMap (fun (pair : String × SortOf) => choices (constraint pair))).eraseDups
  let mut todo : List Env := [[]]
  for _ in [:256] do
    let env :: rest := todo | break
    todo := rest
    match check w env ctx goal with
    | .ok true => return true
    | .error (some k) => todo := (ns.filter (· < 2^64)).map (fun n => (k,n)::env) ++ rest
    | _ => pure ()
  return false

end Counter

-- Explore the equivalence class of the requested left side. Each newly
-- reached term carries its derivation. At most one edge per equality
-- is needed on a simple path.
def equalityChain (ctx : List (String × SortOf)) (x y : Term) : Option Term := Id.run do
  if x = y then return none -- compute supplies reflexivity
  let edges := ctx.flatMap fun (entry : String × SortOf) =>
    let proof := match entry.2 with
      | .definition .. => Term.unfoldDef entry.1
      | _ => Term.var entry.1
    match Counter.constraint entry with
    | .equal a b =>
      let fields := [x,y].filterMap fun t => match t with
        | .field _ f => some f
        | _ => none
      let pairs := (a,b,proof) :: fields.map fun f => (a.readField f,b.readField f,Term.project proof f)
      pairs.flatMap fun (l,r,p) => [(l,r,p),(r,l,Term.symmetry p)]
    | _ => []
  let mut reached := [(x,Term.reflexivity x)]
  for _ in [:ctx.length] do
    let count := reached.length
    for (a,b,proof) in edges do
      let some path := reached.lookup a | continue
      if (reached.lookup b).isSome then continue
      let next := if a = x then proof else Term.trans path proof
      if b = y then return some next
      reached := (b,next)::reached
    if reached.length == count then break
  return none

-- Transport a bound along a chain of local definitions.
def boundFromDef (ctx : List (String × SortOf)) (n : Term) : Nat → Term → Option Term
  | 0, _ => none
  | fuel+1, .var x => do
    let .definition _ rhs ← ctx.lookup x | none
    let i := rhs.index
    let prior ← lookup ctx (.lt i n) <|> boundFromDef ctx n fuel i
    return .trans (.unfoldDef x) prior
  | _, .numeral i => do
    let .numeral len := n | none
    guard (i < len)
    return .boundProof i len
  | _, _ => none

-- A common assignment at a join gives the upper endpoint a definition.
-- Prove the bound on the RHS, then transport it back to the listed variable.
private def boundToDef (ctx : Counter.Ctx) (x : Term) : Nat → Term → Option Term
  | 0, _ => none
  | fuel+1, .var y => do
    let .definition _ rhs ← ctx.lookup y | none
    let n := rhs.index
    let prior ← lookup ctx (.lt x n) <|> boundFromDef ctx n (ctx.length+1) x <|>
      boundToDef ctx x fuel n
    return .trans prior (.symmetry (.unfoldDef y))
  | _, _ => none

-- A literal index forgets its width. Recover the actual endpoint
-- from the equation before composing any proofs of scalar equality.
private def indexChain (ctx : Counter.Ctx) (x y : Term) : Option Term := do
  let endpoints := ctx.flatMap fun e => match Counter.constraint e with
    | .equal a b => [a,b]
    | _ => []
  let left ← endpoints.find? (fun a => decide (a.index = x))
  (endpoints.filter (fun b => decide (b.index = y))).findSome? (equalityChain ctx left)

private def branchFacts (ctx : Counter.Ctx) : List (Term × SortOf) :=
  ctx.filterMap fun (name,q) => do
    let .arm (.var x) _ := q | none
    let proof := Term.guardFact (.unfoldDef x) (.var name)
    return (proof,← infer ctx proof)

-- spec: logic.hole.equal
private def rewriteBound (ctx : Counter.Ctx) (x y : Term) : Option Term :=
  ((ctx.map fun e => (Term.var e.1,e.2)) ++ branchFacts ctx).findSome? fun (p,q) => do
    let .lt a b := q | none
    let proof ← if x = a then some p
      else some (.trans (← indexChain ctx x a) p)
    if b = y then return proof
    return .trans proof (← indexChain ctx b y)

-- spec: logic.hole.fact
-- RFC 0202. Only False can use an existing contradiction. Each candidate
-- carries the offending comparison or equation for independent checking.
private def contradictionProof (ctx : Counter.Ctx) : Option Term := do
  for (proof,q) in (ctx.map fun e => (Term.var e.1,e.2)) ++ branchFacts ctx do
    if let .ne a b := q then
      if let some eq := indexChain ctx a b then return .clash eq proof
      for (eq,fact) in branchFacts ctx do
        if let .equal x y := fact then
          if x.index = a ∧ y.index = b then return .clash eq proof
          if x.index = b ∧ y.index = a then return .clash (.symmetry eq) proof
    if let .neg (.lt a b) := q then
      if let some pos := rewriteBound ctx a b then return .clash pos proof
  let literals := ctx.flatMap fun e => match Counter.constraint e with
    | .equal x y => [x,y].filter fun t => (t.index matches .numeral _)
    | _ => []
  let known := fun (x : Term) => literals.findSome? fun t => do
    let proof ← indexChain ctx x t.index
    return (t.index,proof)
  for (name,q) in ctx do
    if let .arm (.var a) l := q then
      for (other,fact) in ctx do
        if let .arm (.var b) r := fact then
          if a = b ∧ l ≠ r then return .clash (.var name) (.var other)
    if let .lt x y := q then
      if x = y then return .contradiction (.var name)
      if let some eq := indexChain ctx y x then
        return .contradiction (.trans (.var name) eq)
      let (a,lower) := match known x with
        | some (a,eq) => (a,Term.trans (.symmetry eq) (.var name))
        | none => (x,Term.var name)
      let (b,proof) := match known y with
        | some (b,eq) => (b,Term.trans lower eq)
        | none => (y,lower)
      if let (.numeral i,.numeral j) := (a,b) then
        if j ≤ i then return .contradiction proof
  for a in literals do
    for b in literals do
      if a.index != b.index then
        if let some proof := equalityChain ctx a b then return .contradiction proof
  none

private abbrev Facts := List (SortOf × Term)

private def byForm (facts : Facts) (goal : SortOf) : Option Term :=
  facts.lookup goal <|> (match goal with
    | .conj a b => do return .combine .pair (← byForm facts a) (← byForm facts b)
    | .disj a b =>
      (do return .select .injLeft (← byForm facts a) (← encode b)) <|>
      (do return .select .injRight (← byForm facts b) (← encode a))
    | .imp a b => do
      if let some p := facts.lookup (.neg a) then return .select .denied p (← encode b)
      return .select .consequent (← byForm facts b) (← encode a)
    | _ => none)

private def consequences (facts : Facts) : Facts := Id.run do
  let mut out := facts
  for (q,t) in facts do
    for op in [Projection.left,.right,.double] do
      if let some a := projectFact op .opaque q then
        unless (out.lookup a).isSome do out := (a,.select op t .opaque)::out
    let premises : List (Step × SortOf) := [(.conflict,.neg q)] ++ (match q with
      | .imp a b => [(.apply,a),(.contra,.neg b)]
      | .neg (.conj a b) => [(.denyLeft,b),(.denyRight,a)]
      | _ => [])
    for (op,r) in premises do
      if let some a := combineFact op q r then
        unless (out.lookup a).isSome do
          if let some p := byForm facts r then out := (a,.combine op t p)::out
  return out

private def saturate : Nat → Facts → Facts
  | 0,fs => fs
  | fuel+1,fs =>
    let next := consequences fs
    if next.length == fs.length then fs else saturate fuel next

-- Only a contradiction introduced by this assumption can refute it.
private def refute (facts : Facts) (name : String) (a : SortOf) : Option Term := do
  guard ((facts.lookup .falseProp).isNone)
  let extended := saturate 64 ((a,.var name)::facts)
  return .intro true name (← encode a) (← extended.lookup .falseProp)

-- Try each side against the remaining facts. A proof is retained only
-- for a ruled-out side. Never prove the goal separately in two cases.
private def ruledOut (facts : Facts) (depth : Nat) : Facts := Id.run do
  let mut out := facts
  for (q,t) in facts do
    if let .disj a b := q then
      let others := facts.filter fun e => e.1 != q
      for (op,side,result) in [(Step.ruleLeft,a,b),(.ruleRight,b,a)] do
        unless (out.lookup result).isSome do
          if let some p := refute others ("$case." ++ toString depth) side then
            out := (result,.combine op t p)::out
  return out

private def closeForms (depth : Nat) : Nat → Facts → Facts
  | 0,fs => fs
  | fuel+1,fs =>
    let known := saturate 64 fs
    if (known.lookup .falseProp).isSome then known else
      let next := ruledOut known depth
      if next.length == known.length then known else closeForms depth fuel next

private def proveForm (base : Facts) (allowRule : Bool) (depth : Nat) (goal : SortOf) : Option Term :=
  let facts := if allowRule then closeForms depth 64 base else saturate 64 base
  byForm facts goal <|> (match goal with
    | .imp a b => do
      let name := "$premise." ++ toString depth
      return .intro false name (← encode a)
        (← proveForm ((a,.var name)::facts) allowRule (depth+1) b)
    | .neg a => do
      guard allowRule
      refute facts ("$premise." ++ toString depth) a
    | .conj a b => do
      return .combine .pair (← proveForm facts allowRule depth a) (← proveForm facts allowRule depth b)
    | .disj a b =>
      (do return .select .injLeft (← proveForm facts allowRule depth a) (← encode b)) <|>
      (do return .select .injRight (← proveForm facts allowRule depth b) (← encode a))
    | _ => none)
termination_by structural goal

-- spec: logic.hole.fact, logic.hole.goal, logic.hole.ruled-out
private def formProof (ctx : Counter.Ctx) (goal : SortOf) : Option Term := do
  let compound := fun (a : SortOf) => a matches .conj .. | .disj .. | .imp .. | .neg ..
  guard (compound goal || ctx.any fun e => compound e.2)
  let start := ctx.map (fun (x,q) => (q,Term.var x)) ++ (branchFacts ctx).map Prod.swap
  let facts := saturate 64 start
  let allowRule := (facts.lookup .falseProp).isNone && (contradictionProof ctx).isNone
  proveForm facts allowRule 0 goal

-- A known literal permits computation followed by transport. No
-- inequality is weakened, and both transports carry equality evidence.
private def knownBound (ctx : Counter.Ctx) (x y : Term) : Option Term := do
  let literals := ctx.flatMap fun e => match Counter.constraint e with
    | .equal a b => [a.index,b.index].filter fun t => (t matches .numeral _)
    | _ => []
  for a in x :: literals do
    for b in y :: literals do
      if let (.numeral i,.numeral j) := (a,b) then
        if i < j && (a != x || b != y) then
          let some p := if x = a then some (Term.boundProof i j)
            else (indexChain ctx x a).map fun h => .trans h (.boundProof i j) | continue
          if y = b then return p
          if let some eq := indexChain ctx b y then return .trans p eq
  none

-- Until the ruling on inconsistent scopes, distinguish a direct denial
-- of one disjunct from a contradiction found by assuming that disjunct.
private def pendingDisjunction (ctx : Counter.Ctx) (goal : SortOf) : Option String := do
  guard (ctx.any fun e => e.2 matches .disj .. | .conj ..)
  let start := ctx.map (fun (x,q) => (q,Term.var x)) ++ (branchFacts ctx).map Prod.swap
  let facts := saturate 64 start
  guard ((facts.lookup .falseProp).isSome || (contradictionProof ctx).isSome)
  guard (facts.any fun (q,_) => match q with
    | .disj a b => (a == goal && (byForm facts (.neg b)).isSome) ||
                   (b == goal && (byForm facts (.neg a)).isSome)
    | _ => false)
  return "logic.hole.ruled-out in an inconsistent scope"

private def guardedEquality (ctx : Counter.Ctx) (q : SortOf) : Option Term := do
  let reverse ← match q with
    | .equal x y => some (SortOf.equal y x)
    | .ne x y => some (SortOf.ne y x)
    | _ => none
  (branchFacts ctx).findSome? fun (proof,fact) =>
    if fact == q then some proof else if fact == reverse then some (.symmetry proof) else none

def search : Search Term SortOf where
  -- Conversion of adjacent inclusive and strict bounds is pending.
  -- Do not substitute a different proof when the caller wrote a name.
  pendingConversion
    | .lt (.numeral n) x, .neg (.lt y (.numeral m))
    | .neg (.lt y (.numeral m)), .lt (.numeral n) x
    | .lt x (.numeral m), .neg (.lt (.numeral n) y)
    | .neg (.lt (.numeral n) y), .lt x (.numeral m) => x == y && m == n + 1
    | _,_ => false
  pendingRule := pendingDisjunction
  checks w ctx t goal := decide (inferIn w ctx t = some goal)
  fact ctx q := lookup ctx q <|> guardedEquality ctx q <|> formProof ctx q <|> (match q with
    | .lt x n =>
      boundFromDef ctx n (ctx.length+1) x <|> boundToDef ctx x (ctx.length+1) n <|>
        rewriteBound ctx x n <|> knownBound ctx x n
    | .equal x y => equalityChain ctx x y
    | .ne i j => (lookup ctx (.ne j i)).map Term.symmetry
    | .falseProp => contradictionProof ctx
    | _ => none)
  compute
    | .lt (.numeral i) (.numeral n) => if i < n then some (.boundProof i n) else none
    | .ne (.numeral i) (.numeral j) => if i ≠ j then some (.apartProof i j) else none
    | .equal x y => if x = y then some (.reflexivity x) else none
    | _ => none
  linear _ _ := none
  counter w ctx q := Counter.find ctx q w

def snapTy : CTy Term SortOf → Ty
  | .int w s z => .int w s z
  | .bool => .bool
  | .named name .. => .record name
  | .array t (.lit n) => .array (snapTy t) n
  | _ => .unit

-- Traverse supported data constructors. A variable may expand to a
-- definition, so the number of declarations bounds the expansion depth.
def Term.mapVars (resolve : String → Option Term) : Term → Option Term
  | .var x => resolve x
  | .compared op t u => do return .compared op (← t.mapVars resolve) (← u.mapVars resolve)
  | .field t f => (t.mapVars resolve).map (Term.readField f)
  | .setField t f v => do return .setField (← t.mapVars resolve) f (← v.mapVars resolve)
  | .elem t i => do return .elem (← t.mapVars resolve) (← i.mapVars resolve)
  | .write t i v => do return .write (← t.mapVars resolve) (← i.mapVars resolve) (← v.mapVars resolve)
  | t@(.recordBase _) | t@(.value _) | t@(.numeral _) => some t
  | _ => none

def expand (keep : String → Bool) (ctx : Counter.Ctx) : Nat → Term → Option Term
  | 0, _ => none
  | fuel+1, t => t.mapVars fun x =>
    if keep x then some (.var x) else
    match ctx.lookup x with
    | some (.definition _ rhs) => expand keep ctx fuel rhs
    | _ => none

-- Rename proof references as well as data. In particular, unfoldDef
-- carries its binder as a name rather than as a variable subterm.
def Term.rename (f : String → String) : Term → Term
  | .var x => .var (f x)
  | .unfoldDef x => .unfoldDef (f x)
  | .reflexivity t => .reflexivity (t.rename f)
  | .symmetry t => .symmetry (t.rename f)
  | .intro neg x ann body => .intro neg (f x) (ann.rename f) (body.rename f)
  | .formula op a b => .formula op (a.rename f) (b.rename f)
  | .select op a b => .select op (a.rename f) (b.rename f)
  | .combine op a b => .combine op (a.rename f) (b.rename f)
  | .compared op t u => .compared op (t.rename f) (u.rename f)
  | .guardFact t u => .guardFact (t.rename f) (u.rename f)
  | .clash t u => .clash (t.rename f) (u.rename f)
  | .trans t u => .trans (t.rename f) (u.rename f)
  | .contradiction t => .contradiction (t.rename f)
  | .project t x => .project (t.rename f) x
  | .field t x => .field (t.rename f) x
  | .setField t x u => .setField (t.rename f) x (u.rename f)
  | .elem t i => .elem (t.rename f) (i.rename f)
  | .write t i u => .write (t.rename f) (i.rename f) (u.rename f)
  | t => t

instance : JoinOps Term SortOf where
  exitEvidence base edge names :=
    -- Calls and statement proofs end with their block. Only arm facts
    -- and propositions carried by earlier joins are candidates.
    let localFacts := edge.filterMap fun (name,q) => match q with
      | .arm (.var _) _ => some (Term.var name,q)
      | _ => if name.startsWith "$exitFact." then some (Term.var name,q) else none
    let visible : Term → Bool := fun t => match t with
      | .var x => (base.lookup x).isSome
      | .numeral _ | .value _ => true
      | _ => false
    -- A copy can witness both the original subject and any listed
    -- place whose whole value on this edge is that same snapshot.
    let subjects := fun t =>
      (if visible t then [t] else []) ++ names.filterMap fun (value,x) =>
        if value == t then some (Term.var x) else none
    let pairs := fun (form : Term → Term → SortOf) a b =>
      (subjects a).flatMap fun x => (subjects b).map (form x)
    (localFacts ++ branchFacts edge).flatMap fun (proof,q) =>
      let negative := match proof with
        | .guardFact _ (.var arm) => (edge.lookup arm matches some (.arm _ "false"))
        | .var name => name.startsWith "$exitFact.neg."
        | _ => false
      let goals := match q with
        | .arm a tag => (subjects a).map (SortOf.arm · tag)
        | .equal a b => pairs .equal a b
        | .ne a b => pairs .ne a b
        | .lt a b => pairs .lt a b
        | .neg (.lt a b) => pairs (fun x y => .neg (.lt x y)) a b
        | _ => []
      goals.map fun goal => (proof,negative,goal)
  renameTerm := Term.rename
  renameSort f := SortOf.mapTerms (Term.rename f)
  scope base edge t :=
    let visible := fun x => (base.lookup x).isSome
    let keep := fun x => match edge.lookup x with
      | none | some (.unknown _) => false
      | some (.arbitrary _) => true
      | some _ => visible x
    match expand keep edge (edge.length+1) t with
    | none => .unknown
    | some u =>
      match u.mapVars (fun x => if visible x then some (.var x) else none) with
      | some v => .known v
      | none => .arbitrary
  inferable w ctx t := match inferIn w ctx t with | some (.snap _) => true | _ => false
  refl := Term.reflexivity
  arbitrary := fun | .snap ty => .arbitrary ty | a => a
  unknown := fun | .snap ty => .unknown ty | _ => .unavailable

def sameValue (ctx : Counter.Ctx) (a b : Term) : Bool :=
  let norm := expand (fun x => match ctx.lookup x with
    | some (.definition ..) => false
    | _ => true) ctx (ctx.length+1)
  decide (a = b) || match norm a, norm b with
    | some x, some y => decide (x = y)
    | _, _ => false

def logicFor (w : World) : Logic Term SortOf where
  var := .var
  same ctx a b := sameValue ctx a b = true
  hasType ctx t A := inferIn w ctx t = some A
  snap t := .snap (snapTy t)
  eqAt _ x y := some (.equal x y)
  subst σ A :=
    let sub := fun t => (Term.mapVars (fun x => some ((σ.terms.lookup x).getD (.var x))) t).getD t
    A.mapTerms sub
  substTm σ t := (t.mapVars (fun x => some ((σ.terms.lookup x).getD (.var x)))).getD t
  mentionsFinal _ := false
  occurs _ _ := false
  occursTm x t := decide (t = .var x)
  typeVarContext _ _ := []
  conv _ _ A B := A = B
  convTy _ _ A B := A = B
  const := .value
  fnAddr _ := .opaque
  part
    | t, .field f => t.readField f
    | t, .elem i => .elem t i
    | _, _ => .opaque
  withPart
    | _, t, .field f, g => .setField t f (g (t.readField f))
    | _, t, .elem i, g => .write t i (g (.elem t i))
    | _, _, _, _ => .opaque
  len _ _ := .opaque
  textBytes _ := .opaque
  count _ _ := .opaque
  lenOf
    | .lit n => .numeral n
    | .param x => .var x
  elem _ t i _ := .elem t i
  widthEq _ _ := .unavailable
  fixed _ _ _ _ := .opaque
  range _ _ _ _ _ := .opaque
  indexFits _ _ := .opaque
  struct ty fields :=
    let start := match ty with | .named name .. => Term.recordBase name | _ => .opaque
    fields.foldl (fun base (name,v) => .setField base name v) start
  variant _ _ _ := .opaque
  tuple _ _ := .opaque
  array _ _ := .opaque
  repeated _ _ _ := .opaque
  constParam := .var
  isVariant _ _ _ := .unavailable
  variantEq _ t v _ := .arm t v
  falseProp := .falseProp
  indexModel _ i := i.index
  primValue
    | .cmp op, [], [(x,.bool),(y,.bool)], .bool, [] =>
      if op = .eq ∨ op = .ne then some (.compared op (.var x) (.var y)) else none
    | .cmp op, [], [(x,.int i false a),(y,.int j false b)], .bool, [] =>
      if i = j ∧ a = b then some (.compared op (.var x) (.var y)) else none
    | _, _, _, _, _ => none
  defined A t := match A with | .snap ty => .definition ty t | _ => A
  inBounds := .lt
  rangeIn _ _ _ := .unavailable
  ne := .ne
  outside _ _ _ := .unavailable
  rangesApart _ _ _ _ := .unavailable

abbrev logic := logicFor {}

private theorem lookup_visible (hidden : List String) (ctx : List (String × SortOf)) (x : String)
    (found : (ctx.filter fun (name,_) => name ∉ hidden).lookup x = some ty) :
    ctx.lookup x = some ty := by
  have visible : x ∉ hidden := by
    obtain ⟨before,after,shape,_⟩ := List.lookup_eq_some_iff.mp found
    have member : (x,ty) ∈ ctx.filter (fun (name,_) => name ∉ hidden) := by
      rw [shape]
      simp
    exact of_decide_eq_true (List.mem_filter.mp member).2
  induction ctx with
  | nil => exact found
  | cons head rest ih =>
    obtain ⟨name,kind⟩ := head
    by_cases matchName : x = name
    · subst name
      simpa [visible] using found
    · have differs : (x == name) = false := beq_eq_false_iff_ne.mpr matchName
      by_cases excluded : name ∈ hidden
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded] using found)
      · simpa [List.lookup_cons,differs] using ih (by simpa [excluded,List.lookup_cons,differs] using found)

private theorem infer_extends (w : World) (proof : Term) {small ctx : Counter.Ctx}
    (keep : ∀ x k, small.lookup x = some k → ctx.lookup x = some k)
    (found : inferIn w small proof = some ty) :
    inferIn w ctx proof = some ty := by
  induction proof generalizing small ctx ty with
  | var x =>
    unfold inferIn at found ⊢
    cases hv : small.lookup x with
    | none => rw [hv] at found; cases found
    | some kind =>
      rw [hv] at found
      rw [keep x _ hv]
      exact found
  | value c => cases c <;> exact found
  | unfoldDef x =>
    unfold inferIn at found ⊢
    cases hv : small.lookup x with
    | none => rw [hv] at found; cases found
    | some kind =>
      rw [hv] at found
      rw [keep x _ hv]
      exact found
  | boundProof i n => exact found
  | apartProof i j => exact found
  | intro neg x ann body _ ih =>
    unfold inferIn at found ⊢
    cases ha : decode ann with
    | none => rw [ha] at found; cases found
    | some a =>
      rw [ha] at found
      simp only [Option.bind_eq_bind, Option.bind_some] at found ⊢
      have extended : ∀ y k, ((x,a)::small).lookup y = some k → ((x,a)::ctx).lookup y = some k := by
        intro y k
        simp only [List.lookup_cons]
        split
        · exact id
        · exact keep y k
      cases hb : inferIn w ((x,a)::small) body with
      | none => rw [hb] at found; cases found
      | some b =>
        rw [hb] at found
        rw [ih extended hb]
        exact found
  | reflexivity t => exact found
  | recordBase _ => exact found
  | field prior _ ih | project prior _ ih | setField prior _ _ ih _ | symmetry prior ih
  | select _ prior _ ih _ | contradiction prior ih =>
    unfold inferIn at found ⊢
    cases premise : inferIn w small prior with
    | none =>
      rw [premise] at found
      cases found
    | some kind =>
      rw [premise] at found
      rw [ih keep premise]
      exact found
  | combine _ p q ihp ihq | guardFact p q ihp ihq | compared _ p q ihp ihq | clash p q ihp ihq | trans p q ihp ihq =>
    unfold inferIn at found ⊢
    cases hp : inferIn w small p with
    | none => rw [hp] at found; cases found
    | some a =>
      rw [hp] at found
      rw [ihp keep hp]
      cases hq : inferIn w small q with
      | none =>
        rw [hq] at found
        cases a <;> cases found
      | some b =>
        rw [hq] at found
        rw [ihq keep hq]
        exact found
  | _ => cases found

private theorem infer_visible (w : World) (hidden : List String) (ctx : List (String × SortOf)) (proof : Term)
    (found : inferIn w (ctx.filter fun (name,_) => name ∉ hidden) proof = some ty) :
    inferIn w ctx proof = some ty := by
  exact infer_extends w proof (fun x _ => lookup_visible hidden ctx x) found

theorem worldLogicLaws (w : World) : LogicLaws (logicFor w) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro σ ty
    induction ty using Ty.rec (motive_2 := fun ts =>
      CTy.substAll σ.types ((logicFor w).substTm σ) ((logicFor w).subst σ) ((logicFor w).substEv σ) (Ty.coreFields ts)
        = Ty.coreFields ts) with
    | array elem n ih =>
      change CTy.array ((logicFor w).substTy σ elem.core) (.lit n) = .array elem.core (.lit n)
      rw [ih]
    | tuple ts ih =>
      change CTy.tuple (CTy.substAll σ.types ((logicFor w).substTm σ) ((logicFor w).subst σ) ((logicFor w).substEv σ)
        (Ty.coreFields ts)) = CTy.tuple (Ty.coreFields ts)
      rw [ih]
    | cons t ts elem rest =>
      change (logicFor w).substTy σ t.core ::
        CTy.substAll σ.types ((logicFor w).substTm σ) ((logicFor w).subst σ) ((logicFor w).substEv σ)
          (Ty.coreFields ts) = t.core :: Ty.coreFields ts
      rw [elem, rest]
    | _ => rfl
  · exact fun hidden ctx proof _ => infer_visible w hidden ctx proof

theorem fragmentLogicLaws : LogicLaws logic := worldLogicLaws {}

-- The executable oracle for this concrete logic and these declarations.
-- This check is separate from the kernel-checked corpus certificates.
def oracle (w : World) : Oracle Term SortOf where
  memberBounds _ _ := true
  writtenLevelsOk _ _ := true
  levelsOk _ _ _ := true
  proofType _ := fun | .snap _ | .definition .. | .arbitrary _ | .unknown _ => false | _ => true
  hasType ctx t A := decide (inferIn w ctx t = some A)
  conv _ _ a b := decide (a = b)
  convTy _ _ a b := a == b
  same := sameValue
  implements _ _ := false
  proves _ _ _ _ := false
  copy := w.copies
  plain t := !w.nonPlain t
  droppable := w.cleanup
  dependedOn _ _ := false
  destructible _ _ := true
  dropImpl := w.hasDrop
  complete _ := true
  erasable _ := false
  var := some ∘ Term.var

def checkedCore (p : Input) (task : Work (Body Term SortOf)) : Status := Id.run do
  match task.result with
  | .accept body =>
    let K := logicFor p.world
    match checkFn K (declarations K p.world) (oracle p.world) (p.header.sig K) body with
    | .ok _ => return none
    | .error e => return some (.modelError s!"Core at {e.path}: {e}")
  | out => return status out

-- spec: logic.unreachable.logic
-- Logical empty elimination has an expected type but no runtime statement.
inductive LogicalTarget where
  | nat | bool | proof (prop : SortOf)

structure LogicalAbsurd where
  context : List (String × SortOf)
  expected : LogicalTarget
  proof : Option String

structure EmptyMatch where
  expected : LogicalTarget
  scrutinee : Term

def LogicalAbsurd.check (body : LogicalAbsurd) : Build EmptyMatch := do
  let t ← proofAt logic search "body" "logic.unreachable.logic"
    {logic := body.context} .falseProp body.proof
  return ⟨body.expected,t⟩

def checkedStatus (p : Input) : Status := checkedCore p (program (logicFor p.world) search p)

def verdict (ps : List Input) : Status := ps.findSome? checkedStatus

end Reference.Shared.Sample
