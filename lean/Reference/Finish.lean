import Reference.Shared
import Reference.RuleSite

namespace Reference.Shared
open Proverb.CoreSpec

inductive Problem where
  | reject (id : String)
  | rejectMany (ids : List String)
  | invalidCandidate (site reason : String)
  | modelError (reason : String)
  | gap (why : String)
  | silent (part : String)
  | conflict (part left right : String)
  deriving DecidableEq, Repr

abbrev Names := List (String × Ty)

def Ty.fieldTypes (w : World) : Ty → Option (List (String × Ty))
  | .record t => (w.records.lookup t).map Record.fields
  | .tuple ts => some (ts.zipIdx.map fun (t,n) => (toString n,t))
  | _ => none

def LetPlacePattern.written : LetPlacePattern → List (String × Option String)
  | .wildcard => []
  | .record _ fields _ => fields
  | .tuple positions => positions.zipIdx.map fun (b,n) => (toString n,b)

def LetPlacePattern.bindings (pat : LetPlacePattern) : List (String × String) :=
  pat.written.filterMap fun (field,b) => b.map (fun name => (field,name))

def LetPlacePattern.matches (w : World) (pat : LetPlacePattern) (ty : Ty) : Bool :=
  match pat,ty with
  | .wildcard,_ => true
  | .record name written rest,.record t =>
    name == t && (w.records.lookup t).any (fun decl =>
      let fields := written.map Prod.fst
      decide fields.Nodup && fields.all (fun f => (decl.fields.lookup f).isSome) &&
        (rest || fields.length == decl.fields.length))
  | .tuple positions,.tuple ts => positions.length == ts.length
  | _,_ => false

def LetPlacePattern.boundTypes (w : World) (pat : LetPlacePattern) (ty : Ty) : Names :=
  let fields := (ty.fieldTypes w).getD []
  pat.bindings.filterMap fun (field,name) => (fields.lookup field).map (fun t => (name,t))

def atomType (w : World) (env : Names) : Atom → Option Ty
  | .writeIndex _ _ result => atomType w env result
  | .absurd .. | .integer .. | .annotated .. => none
  | .unit | .proofInput .. | .prove .. | .proveEq .. => some .unit
  | .negativeUnsigned _ bits => some (.int bits false)
  | .applied f _ | .callValue f _ | .passing f .. => (w.functions.lookup f).map Header.result
  | .num _ n s size => some (.int n s size)
  | .bool _ => some .bool
  | .localVar x => env.lookup x
  | .nested x path => do
    path.foldlM (fun t f => do (← t.fieldTypes w).lookup f) (← env.lookup x)
  | .field x f => do
    let fields ← (← env.lookup x).fieldTypes w
    fields.lookup f
  | .record t _ => some (.record t)
  | .variant t .. => some (.enumType t)
  | .element x _ | .indexed x _ => do
    let .array t _ ← env.lookup x | none
    return t

def fits (v : Int) (w : Nat) (s : Bool) : Bool :=
  if s then decide (0 < w ∧ -(2 ^ (w-1)) ≤ v ∧ v < 2 ^ (w-1))
  else decide (0 ≤ v ∧ v < 2 ^ w)

def scalar : Ty → Bool
  | .int .. | .bool | .unit => true
  | _ => false

abbrev Status := Option Problem
def status : Work.Outcome α → Status
  | .accept _ => none
  | .invalidCandidate n why => some (.invalidCandidate n.site why)
  | .reject n => some (if n.otherRules.isEmpty then .reject n.rule else .rejectMany (n.rule::n.otherRules))
  | .unspecified _ (.unmodelled why) | .unspecified _ (.disabled why) => some (.gap why)
  | .unspecified _ (.modelError why) => some (.modelError why)
  | .unspecified _ (.silent part) => some (.silent part)
  | .unspecified _ (.conflict part left right) => some (.conflict part left right)

abbrev WrittenPlaces := List (String × List String)

-- None means that no path arrives. The empty list is a reachable
-- destination to which no path writes anything.
structure Paths where
  fall : Option WrittenPlaces := none
  back : Option WrittenPlaces := none
  leave : Option WrittenPlaces := none

def combineWrites : Option WrittenPlaces → Option WrittenPlaces → Option WrittenPlaces
  | some a, some b => some (a ++ b)
  | a,b => a <|> b

def Paths.either (a b : Paths) : Paths :=
  ⟨combineWrites a.fall b.fall, combineWrites a.back b.back, combineWrites a.leave b.leave⟩

def Paths.prepend (a : Paths) (ws : WrittenPlaces) : Paths :=
  ⟨a.fall.map (ws ++ ·), a.back.map (ws ++ ·), a.leave.map (ws ++ ·)⟩

def Paths.seq (a b : Paths) : Paths :=
  match a.fall with
  | none => a
  | some ws => {a with fall := none : Paths}.either (b.prepend ws)

def Paths.top (a : Paths) : WrittenPlaces := (combineWrites a.back a.fall).getD []
def Paths.exit (a : Paths) : Option WrittenPlaces := a.leave.map (a.top ++ ·)

-- One structural traversal supplies child continuations to node-local
-- algebras. A continuation receives its own state, never the sibling's.
inductive Layer (α : Type u) where
  | done
  | implicitReturn
  | afterTerminal (terminal following : α)
  | ret (a : Atom) (proofs : Contract.Slots (Option String) := .omitted)
  | bind (x : String) (a : Atom) (k : α) (mutable : Bool := false)
  | letPlace (pat : LetPlacePattern) (root : String) (k : α)
  | matchPlace (pat : LetPlacePattern) (root : String) (arm next : α)
  | call (f x : String) (k : α)
  | elements (f x i j : String) (k : α)
  | branch (c : String) (l r k : α)
  | loop (written : Paths) (body next : α)
  | transfer (way : Direction)
  | tailIf (c : String) (l r : α)
  | matchEnum (root : String) (arms : List (EnumPattern × α)) (next : α)
  | statement (a : Atom) (k : α)
  | pending (x : String) (ty : Option Ty) (mutable : Bool) (k : α)
  | assign (x : String) (a : Atom) (k : α) (fields : List String := [])
  | valueIf (c : String) (a b : Atom) (discard : Bool) (k : α)

-- Keep field paths rooted at binding IDs when collecting loop writes.
def Atom.placePath : Atom → Option (String × List String)
  | .localVar x | .indexed x _ => some (x,[])
  | .field x f => some (x,[f])
  | .nested x fs => some (x,fs)
  | _ => none

def writtenArguments (ms : List Mode) (args : List Atom) : WrittenPlaces :=
  (ms.zip args).filterMap fun (m,a) =>
    if m == .mut then a.placePath else none

mutual
-- Every place that evaluating an expression lends by `&mut`, however deep
-- the call is.
def Atom.written : Atom → WrittenPlaces
  | .passing _ ms args _ => writtenArguments ms args ++ Atom.writtenArgs args
  | .callValue _ a | .annotated a _ => a.written
  | .writeIndex x _ a => (x,[]) :: a.written
  | .record _ fs => Atom.writtenFields fs
  | .variant _ _ args => Atom.writtenArgs args
  | _ => []
termination_by structural a => a

def Atom.writtenArgs : List Atom → WrittenPlaces
  | [] => []
  | a::xs => a.written ++ writtenArgs xs
termination_by structural children => children

def Atom.writtenFields : List (String × Atom) → WrittenPlaces
  | [] => []
  | (_,a)::fs => a.written ++ writtenFields fs
termination_by structural children => children
end

mutual
def Tree.written : Tree → Paths
  | .elements _ x _ _ k => k.written.prepend [(x,[])]
  | .branch _ a b k => (a.written.either b.written).seq k.written
  | .loop body k => Paths.seq {fall := body.written.exit} k.written
  | .tailIf _ a b => a.written.either b.written
  | .matchPlace _ _ a b => a.written.seq b.written
  | .matchEnum _ arms k => (Tree.writtenArms arms).seq k.written
  | .assign x a k fs => k.written.prepend ((x,fs) :: a.written)
  | .bind _ a k _ | .statement a k => k.written.prepend a.written
  | .valueIf _ a b _ k => k.written.prepend (a.written ++ b.written)
  | .letPlace _ _ k | .call _ _ k | .pending _ _ _ k => k.written
  | .afterTerminal t _ => t.written
  | .transfer .again => {back := some []}
  | .transfer .leave => {leave := some []}
  | .done => {fall := some []}
  | .ret .. | .implicitReturn => {}

def Tree.writtenArms : List (EnumPattern × Tree) → Paths
  | [] => {}
  | (_,body)::rest => body.written.either (Tree.writtenArms rest)
end

mutual
def Tree.fold (alg : String → Layer α → α) (p : String) : Tree → α
  | .transfer d => alg p (.transfer d)
  | .loop body k => alg p (.loop body.written (body.fold alg (p ++ ".body")) (k.fold alg (p ++ ".next")))
  | .done => alg p .done
  | .implicitReturn => alg p .implicitReturn
  | .afterTerminal t k => alg p (.afterTerminal (t.fold alg (p ++ ".end")) (k.fold alg (p ++ ".next")))
  | .ret a proofs => alg p (.ret a proofs)
  | .bind x a k m => alg p (.bind x a (k.fold alg (p ++ ".next")) m)
  | .letPlace pat root k => alg p (.letPlace pat root (k.fold alg (p ++ ".next")))
  | .matchPlace pat root arm k =>
    alg p (.matchPlace pat root (arm.fold alg (p ++ ".arm")) (k.fold alg (p ++ ".next")))
  | .call f x k => alg p (.call f x (k.fold alg (p ++ ".next")))
  | .elements f x i j k => alg p (.elements f x i j (k.fold alg (p ++ ".next")))
  | .branch c l r k => alg p (.branch c (l.fold alg (p ++ ".yes")) (r.fold alg (p ++ ".no"))
      (k.fold alg (p ++ ".next")))
  | .tailIf c l r => alg p (.tailIf c (l.fold alg (p ++ ".yes")) (r.fold alg (p ++ ".no")))
  | .matchEnum root arms k =>
    alg p (.matchEnum root (Tree.foldArms alg p arms) (k.fold alg (p ++ ".next")))
  | .statement a k => alg p (.statement a (k.fold alg (p ++ ".next")))
  | .pending x t m k => alg p (.pending x t m (k.fold alg (p ++ ".next")))
  | .assign x a k fields => alg p (.assign x a (k.fold alg (p ++ ".next")) fields)
  | .valueIf c a b d k => alg p (.valueIf c a b d (k.fold alg (p ++ ".next")))

def Tree.foldArms (alg : String → Layer α → α) (p : String) :
    List (EnumPattern × Tree) → List (EnumPattern × α)
  | [] => []
  | (pat,body)::rest =>
    (pat,body.fold alg (p ++ "." ++ pat.variant)) :: Tree.foldArms alg p rest
end

abbrev Bindings := List (String × String)

structure ResolveScope where
  names : Bindings
  proofs : List String
  result : String

def Header.bindings (h : Header) : ResolveScope :=
  let proofs := h.needNames.filterMap id
  ⟨(h.params.map Prod.fst ++ proofs).map (fun x => (x,x)),proofs,h.resultName⟩

private def ResolveScope.extend (s : ResolveScope) (locals : Bindings) (proofs : Bindings := []) :=
  {s with names := proofs ++ locals ++ s.names, proofs := proofs.map Prod.snd ++ s.proofs}

-- The inputs see the old scope. Only the continuation sees the new proof names.
def Atom.bindOutputs (fresh : String → String) : Atom → Atom × Bindings
  | .passing f ms xs a =>
    (.passing f ms xs {a with gives := a.gives.map fresh},
      a.gives.values.map fun x => (x,fresh x))
  | .annotated a t =>
    let (a',bs) := a.bindOutputs fresh
    (.annotated a' t,bs)
  | a => (a,[])

def Need.rename (name : String → String) : Need → Need
  | .conj a b => .conj (a.rename name) (b.rename name)
  | .disj a b => .disj (a.rename name) (b.rename name)
  | .imp a b => .imp (a.rename name) (b.rename name)
  | .neg a => .neg (a.rename name)
  | .above x n => .above (name x) n
  | .equal x n => .equal (name x) n
  | .equalU32 x n => .equalU32 (name x) n
  | .same x y => .same (name x) (name y)
  | .bound x n => .bound (name x) n
  | .apart x y => .apart (name x) (name y)
  | .lt x y => .lt (name x) (name y)
  | .falseProp => .falseProp

mutual
def Atom.rename (name : String → String) : Atom → Atom
  | .localVar x => .localVar (name x)
  | .nested x fs => .nested (name x) fs
  | .field x f => .field (name x) f
  | .applied f x => .applied f (name x)
  | .passing f ms xs proofs => .passing f ms (renameArgs name xs) {proofs with needs := proofs.needs.rename name}
  | .prove q h => .prove (q.rename name) (h.map name)
  | .absurd h => .absurd (h.map name)
  | .proofInput h => .proofInput (h.map name)
  | .callValue f a => .callValue f (a.rename name)
  | .proveEq x f rhs => .proveEq (name x) f (match rhs with
    | .localVar y => .localVar (name y)
    | .literal n => .literal n
    | .u32Literal n => .u32Literal n)
  | .writeIndex x n result => .writeIndex (name x) n (result.rename name)
  | .indexed x (.localVar i) => .indexed (name x) (.localVar (name i))
  | .indexed x (.literal n) => .indexed (name x) (.literal n)
  | .element x i => .element (name x) i
  | .annotated a t => .annotated (a.rename name) t
  | .record t fs => .record t (renameFields name fs)
  | .variant t v xs => .variant t v (renameArgs name xs)
  | a => a
termination_by structural a => a

def Atom.renameFields (name : String → String) : List (String × Atom) → List (String × Atom)
  | [] => []
  | (f,a)::fs => (f,a.rename name)::renameFields name fs
termination_by structural children => children

def Atom.renameArgs (name : String → String) : List Atom → List Atom
  | [] => []
  | a::xs => a.rename name :: renameArgs name xs
termination_by structural children => children
end

-- Branch calls bind their outputs at the join. Freshen them together
-- in the continuation, never in either arm or its call arguments.
private def resolveTail (p : String) (env : Bindings) (arm : Tree) : Tree × Bindings :=
  match arm with
  | .assign dst (.passing f ms xs args) .done [] =>
    match args.tail with
    | none => (arm,[])
    | some (order,slots) =>
      let fresh := fun y => if (env.lookup y).isSome then "$tailProof." ++ p ++ "." ++ y else y
      let args := {args with tail := some (order,slots.map fresh)}
      (.assign dst (.passing f ms xs args) .done,slots.values.map fun x => (x,fresh x))
  | _ => (arm,[])

-- Resolve the initializer before introducing the new binder.
def resolve (p : String) (layer : Layer (ResolveScope → Tree)) (scope : ResolveScope) : Tree :=
  let env := scope.names
  let name := fun x => (env.lookup x).getD (if x == scope.result then "$unboundResult" else x)
  let fresh := fun x => if (env.lookup x).isSome then "$local." ++ p else x
  let use := Atom.rename name
  match layer with
  | .transfer d => .transfer d
  | .loop _ b k => .loop (b scope) (k scope)
  | .done => .done
  | .implicitReturn => .implicitReturn
  | .afterTerminal t k => .afterTerminal (t scope) (k scope)
  | .ret a proofs => .ret (use a) (proofs.rename name)
  | .bind x a k m =>
    let proofName := fun y => if (env.lookup y).isSome then "$proof." ++ p ++ "." ++ y else y
    let (value,bs) := (use a).bindOutputs proofName
    -- A mutable proof has no runtime local. Distinguish assignments to its
    -- resolved binder from ordinary copies, including after shadowing.
    let binder := match value with
      | .prove .. => if m then "$keptVar." ++ p else fresh x
      | _ => fresh x
    -- Copy evidence at the binding site. A later refresh of the source
    -- must not retarget the copy to the new proof.
    let value := match value with
      | .localVar y => if scope.proofs.contains y then Atom.proofInput (some y) else value
      | _ => value
    let next := match value with
      | .prove .. | .proofInput .. => scope.extend [] [(x,binder)]
      | _ => scope.extend [(x,binder)] bs
    .bind binder value (k next) m
  | .letPlace pat root k =>
    let binder := fun x => if (env.lookup x).isSome then "$local." ++ p ++ "." ++ x else x
    let names := pat.bindings.map fun (_,x) => (x,binder x)
    .letPlace (pat.rename binder) (name root) (k (scope.extend names))
  | .matchPlace pat root arm k =>
    let binder := fun x => if (env.lookup x).isSome then "$local." ++ p ++ "." ++ x else x
    let names := pat.bindings.map fun (_,x) => (x,binder x)
    .matchPlace (pat.rename binder) (name root) (arm (scope.extend names)) (k scope)
  | .pending x t m k => .pending (fresh x) t m (k (scope.extend [(x,fresh x)]))
  | .assign x a k fields =>
    let rhs := match use a with
      | .localVar y => if (name x).startsWith "$keptVar." && fields.isEmpty then
          Atom.proofInput (some y) else .localVar y
      | other => other
    .assign (name x) rhs (k scope) fields
  | .statement a k => .statement (use a) (k scope)
  | .call f x k => .call f (name x) (k scope)
  | .elements f x i j k => .elements f (name x) (name i) (name j) (k scope)
  | .branch c a b k =>
    let (l,ls) := resolveTail p env (a scope)
    let (r,rs) := resolveTail p env (b scope)
    .branch (name c) l r (k (scope.extend [] (if ls.isEmpty then rs else ls)))
  | .tailIf c a b => .tailIf (name c) (a scope) (b scope)
  | .matchEnum root arms k =>
    let cases := arms.map fun (pat,body) =>
      let renamed := fun x => if (env.lookup x).isSome then "$local." ++ p ++ "." ++ pat.variant ++ "." ++ x else x
      ((pat.renamed renamed),body (scope.extend (pat.names.map fun x => (x,renamed x))))
    let tails := cases.map fun (pat,body) => (pat,resolveTail p env body)
    let bs := tails.findSome? fun (_,_,bs) => if bs.isEmpty then none else some bs
    .matchEnum (name root) (tails.map fun (pat,t,_) => (pat,t)) (k (scope.extend [] (bs.getD [])))
  | .valueIf c a b d k => .valueIf (name c) (use a) (use b) d (k scope)

def atType (p rule : String) := Node.at .typing p rule

namespace IntegerTyping

def defaultInt : Ty := .int 32 true

-- spec: types.primitive. This predicate checks a proposed type without
-- describing how it was found. Other integer forms can extend it later.
def validType (t : Ty) (fixed : List Ty) : Bool :=
  match t with
  | .int _ _ true => t == Ty.word && !fixed.isEmpty && fixed.all (· == t)
  | .int _ _ false =>
    (fixed.isEmpty && t == defaultInt) || (!fixed.isEmpty && fixed.all (· == t))
  | _ => false

end IntegerTyping

inductive TypeSite where
  | statement (node : Layer Unit)
  | atom (a : Atom)
  | expect (actual expected : Option Ty)
  | integerChoice (fixed : List Ty) (chosen : Ty)
  | call (fn : String) (args : List (Mode × Option Ty))
  | ignored (result : Ty) (conditional : Bool)
  | array (base : String)
  | record (name : String)
  | enumDecl (name : String)
  | patternCount (entries parts : Nat) (rest : Bool)
  | ignoredParts (types : List Ty)
  | enumMatch (typeName : String) (pats : List EnumPattern)
  | declarations
  | need (q : Need)

structure TypeInput where
  node : TypeSite
  world : World
  locals : Names := []
  reachable : Bool := true

-- spec: ops.reachable
def opsReachable : Rule TypeInput Ty where
  id := "ops.reachable"
  checkParts := ["statement reachable"]
  applies input := match input.node with
    | .statement .done | .statement .implicitReturn | .statement (.afterTerminal ..) => false
    | .statement _ => true
    | _ => false
  says input := {checks := [("statement reachable",input.reachable)]}

-- spec: types.primitive
def typesPrimitive : Rule TypeInput Ty where
  id := "types.primitive"
  checkParts := ["type agreement", "contract operand types", "integer type choice"]
  applies input := match input.node with
    | .atom .unit | .atom (.bool _) | .atom (.num ..) | .expect .. | .need _ | .integerChoice .. => true
    | _ => false
  says input := match input.node with
    | .atom a => {answers := (atomType input.world input.locals a).toList.map ("expression type", ·)}
    | .expect actual expected => {checks := [("type agreement",decide (actual = expected))]}
    | .integerChoice fixed chosen =>
      {checks := [("integer type choice",IntegerTyping.validType chosen fixed)],
       answers := [("literal type",chosen)]}
    | .need q =>
      let word := fun x => decide (input.locals.lookup x = some Ty.word)
      {checks := [("contract operand types", match q with
        | .conj .. | .disj .. | .imp .. | .neg .. => false
        | .falseProp => true
        | .above x n => (input.locals.lookup x).any fun
          | .int bits false _ => decide (n < 2^bits)
          | _ => false
        | .same x y => (input.locals.lookup x).any fun t => scalar t && input.locals.lookup y == some t
        -- types.logical.model: both unsigned models are Nat. The suffix
        -- still fixes the range of the literal, even beside a usize.
        | .equalU32 x n => (word x || input.locals.lookup x == some (.int 32 false)) && decide (n < 2^32)
        | .equal x n => decide (input.locals.lookup x = some (.int 32 false) ∧ n < 2^32) ||
          (word x && decide (n < 2^64))
        | .bound x n => (input.locals.lookup x).any fun
          | .int bits false _ => decide (n < 2^bits)
          | _ => false
        | .apart x y => (input.locals.lookup x).any fun t => scalar t && input.locals.lookup y == some t
        | .lt x y => (input.locals.lookup x).any fun t =>
          (t matches .int _ false _) && input.locals.lookup y == some t)]}
    | _ => {}

-- spec: types.literal.range
def typesLiteralRange : Rule TypeInput Ty where
  id := "types.literal.range"
  checkParts := ["literal fits"]
  applies input := match input.node with | .atom (.num ..) => true | _ => false
  says input := match input.node with
    | .atom (.num n b s _) => {checks := [("literal fits",fits n b s)]}
    | _ => {}

-- spec: ops.int.neg
def opsIntNeg : Rule TypeInput Ty where
  id := "ops.int.neg"
  checkParts := ["signed negation"]
  applies input := match input.node with | .atom (.negativeUnsigned ..) => true | _ => false
  says _ := {checks := [("signed negation",false)]}

-- spec: values.place
def valuesPlace : Rule TypeInput Ty where
  id := "values.place"
  applies input := match input.node with | .atom (.localVar _) | .atom (.field ..) | .atom (.nested ..) => true | _ => false
  says input := match input.node with
    | .atom a => {answers := (atomType input.world input.locals a).toList.map ("expression type", ·)}
    | _ => {}

-- spec: values.modes.call-site
def valuesModesCallSite : Rule TypeInput Ty where
  id := "values.modes.call-site"
  checkParts := ["argument modes and types"]
  applies input := match input.node with | .call .. => true | _ => false
  says input := match input.node with
    | .call f args => match input.world.functions.lookup f with
      | none => {}
      | some h =>
        {checks := [("argument modes and types",decide (h.params.map (fun (_,m,t) => (m,some t)) = args))]
         answers := [("call result type",h.result)]}
    | _ => {}

-- spec: types.struct.literal
def typesStructLiteral : Rule TypeInput Ty where
  id := "types.struct.literal"
  checkParts := ["literal fields"]
  applies input := match input.node with | .atom (.record ..) => true | _ => false
  says input := match input.node with
    | .atom (.record t fs) => match input.world.records.lookup t with
      | none => {}
      | some d =>
        let names := fs.map Prod.fst
        {checks := [("literal fields",d.fields.length == names.length &&
          d.fields.all (names.contains ·.1) && names.eraseDups.length == names.length)]}
    | _ => {}

-- spec: values.element.move
def valuesElementMove : Rule TypeInput Ty where
  id := "values.element.move"
  checkParts := ["element can be copied"]
  applies input := match input.node with | .atom (.element ..) => true | _ => false
  says input := match input.node with
    | .atom a => {checks := [("element can be copied",(atomType input.world input.locals a).any input.world.copyTy)]}
    | _ => {}

-- spec: types.array
def typesArray : Rule TypeInput Ty where
  id := "types.array"
  checkParts := ["array element type"]
  applies input := match input.node with | .array _ => true | _ => false
  says input := match input.node with
    | .array x => match input.locals.lookup x with
      | some (.array elem _) => {answers := [("array element type",elem)]}
      | _ => {checks := [("array element type",false)]}
    | _ => {}

-- spec: ops.statement.value
def opsStatementValue : Rule TypeInput Ty where
  id := "ops.statement.value"
  checkParts := ["statement result"]
  applies input := match input.node with | .ignored _ false => true | _ => false
  says input := match input.node with
    | .ignored t _ => {checks := [("statement result",t == .unit)]}
    | _ => {}

-- spec: ops.statement.result
def opsStatementResult : Rule TypeInput Ty where
  id := "ops.statement.result"
  checkParts := ["statement result"]
  applies input := match input.node with | .ignored _ true => true | _ => false
  says input := match input.node with
    | .ignored t _ => {checks := [("statement result",t == .unit)]}
    | _ => {}

-- spec: types.class.copy
def typesClassCopy : Rule TypeInput Ty where
  id := "types.class.copy"
  checkParts := ["Copy declaration"]
  applies input := match input.node with | .record _ | .enumDecl _ => true | _ => false
  says input := match input.node with
    | .record x => match input.world.records.lookup x with
      | some d => {checks := [("Copy declaration",!d.copy || (!d.drop && d.fields.all (input.world.copyTy ·.2)))]}
      | none => {}
    | .enumDecl x => match input.world.enums.lookup x with
      | some d => {checks := [("Copy declaration",!d.copy ||
          (!d.drop && d.variants.all (fun (_,ts) => ts.all input.world.copyTy)))]}
      | none => {}
    | _ => {}

def uniqueNames (names : List String) := names.eraseDups.length == names.length

-- spec: mod.names.collision
def modNamesCollision : Rule TypeInput Ty where
  id := "mod.names.collision"
  checkParts := ["distinct declarations"]
  applies i := match i.node with | .declarations => true | _ => false
  says i := {checks := [("distinct declarations",
    uniqueNames (i.world.functions.map Prod.fst) &&
    uniqueNames ((i.world.records.map Prod.fst) ++ i.world.enums.map Prod.fst) &&
    i.world.functions.all (fun (_,h) => uniqueNames (h.params.map Prod.fst)) &&
    i.world.records.all (fun (_,r) => uniqueNames (r.fields.map Prod.fst)) &&
    i.world.enums.all (fun (_,r) => uniqueNames (r.variants.map Prod.fst)))]}

def finiteRecord (w : World) : Nat → List String → String → Bool
  | 0, _, _ => false
  | n+1, path, x =>
    !path.contains x && ((w.memberTypes x).map fun fields =>
      (Ty.inlineFieldNames fields).all (finiteRecord w n (x::path))).getD true

-- spec: types.decl.finite
def typesDeclFinite : Rule TypeInput Ty where
  id := "types.decl.finite"
  checkParts := ["finite inline records"]
  applies i := match i.node with | .declarations => true | _ => false
  says i :=
    let names := i.world.records.map Prod.fst ++ i.world.enums.map Prod.fst
    {checks := [("finite inline records", names.all (finiteRecord i.world (names.length + 1) []))]}

def knownType (w : World) (t : Ty) : Bool :=
  t.inlineNames.all fun x => (w.memberTypes x).isSome

def knownDeclarations (w : World) : Bool :=
  w.records.all (fun (_,r) => r.fields.all fun (_,t) => knownType w t) &&
  w.enums.all (fun (_,d) => d.variants.all (fun (_,ts) => ts.all (knownType w))) &&
  w.functions.all (fun (_,h) => knownType w h.result && h.params.all fun (_,_,t) => knownType w t)

def EnumPattern.payload (w : World) (p : EnumPattern) : Option (List Ty) := do
  (← w.enums.lookup p.typeName).variants.lookup p.variant

def EnumPattern.boundTypes (w : World) (p : EnumPattern) : Names :=
  (p.positions.zip ((p.payload w).getD [])).filterMap (fun (n,t) => n.map (·,t))

-- spec: ops.match.unreachable
def opsMatchUnreachable : Rule TypeInput Ty where
  id := "ops.match.unreachable"
  checkParts := ["distinct variant arms"]
  applies i := match i.node with | .enumMatch .. => true | _ => false
  says i := match i.node with
    | .enumMatch _ ps => {checks := [("distinct variant arms", decide (ps.map EnumPattern.variant).Nodup)]}
    | _ => {}

-- spec: ops.match.exhaustive
def opsMatchExhaustive : Rule TypeInput Ty where
  id := "ops.match.exhaustive"
  checkParts := ["all variants covered"]
  applies i := match i.node with | .enumMatch .. => true | _ => false
  says i := match i.node with
    | .enumMatch ty ps =>
      let variants := (i.world.enums.lookup ty).map (·.variants.map Prod.fst)
      {checks := [("all variants covered",variants.any fun vs =>
        vs.all (fun v => ps.any (·.variant == v)))]}
    | _ => {}

-- spec: ops.pat.forms
def opsPatForms : Rule TypeInput Ty where
  id := "ops.pat.forms"
  checkParts := ["pattern count"]
  applies i := match i.node with | .patternCount .. => true | _ => false
  says i := match i.node with
    | .patternCount n m rest =>
      {checks := [("pattern count",if rest then decide (n ≤ m) else n == m)]}
    | _ => {}

-- spec: types.enum
def typesEnum : Rule TypeInput Ty where
  id := "types.enum"
  checkParts := ["payload count"]
  applies i := match i.node with | .atom (.variant ..) => true | _ => false
  says i := match i.node with
    | .atom (.variant t tag args) =>
      let ts := (i.world.enums.lookup t).bind (·.variants.lookup tag)
      {checks := [("payload count",ts.any fun fields => fields.length == args.length)]}
    | _ => {}

-- spec: ops.pat.linear
def opsPatLinear : Rule TypeInput Ty where
  id := "ops.pat.linear"
  checkParts := ["discardable parts"]
  applies i := match i.node with | .ignoredParts _ => true | _ => false
  says i := match i.node with
    | .ignoredParts types =>
      {checks := [("discardable parts",(Ty.inlineFieldNames types).all (!i.world.linearNames.contains ·))]}
    | _ => {}

def typingRules : List (Rule TypeInput Ty) :=
  [opsReachable, typesPrimitive, typesLiteralRange, opsIntNeg, valuesPlace, valuesModesCallSite,
   typesStructLiteral, valuesElementMove, typesArray, opsStatementValue, opsStatementResult, typesClassCopy,
   modNamesCollision, typesDeclFinite, opsMatchUnreachable, opsMatchExhaustive, opsPatLinear, opsPatForms, typesEnum]

def typeCheck (p : String) (input : TypeInput) (parts : List String)
    (rules := typingRules) : Build Unit :=
  RuleSite.check .typing p parts input rules

def checkNeed (p : String) (q : Need) (w : World) (env : Names) (rules := typingRules) :
    Build Unit := do
  match q with
  | .conj a b | .disj a b | .imp a b =>
    checkNeed p a w env rules
    return ← checkNeed p b w env rules
  | .neg a => return ← checkNeed p a w env rules
  | .above x n | .bound x n =>
    if let some (.int bits false _) := env.lookup x then
      if n ≥ 2^bits then return ← .blocked (atType p "types.primitive") "threshold outside snapshot range"
    if let some (.int _ true _) := env.lookup x then
      return ← .blocked (atType p "types.primitive") "signed positivity"
  | .same x _ | .apart x _ =>
    if (env.lookup x).any (fun t => !scalar t) then
      return ← .blocked (atType p "types.primitive") "non-scalar equality"
  | _ => pure ()
  typeCheck p ⟨.need q,w,env,true⟩ ["contract operand types"] rules

def typeAnswer (p : String) (input : TypeInput) (part : String) (checks : List String := []) : Build Ty :=
  Build.stage (RuleSite.run .typing p (part::checks) input typingRules) fun ans =>
    match ans.lookup part with
    | some t => pure t
    | none => RuleSite.silent .typing p part

def typeCall (w : World) (p f : String) (args : List (Mode × Option Ty)) : Build Ty :=
  match w.functions.lookup f with
  | none => .blocked (atType p "mod.names.lookup") "mod.names.lookup"
  | some sig =>
    Build.stage (typeAnswer p ⟨.call f args,w,[],true⟩ "call result type" ["argument modes and types"])
      fun result =>
        if sig.needs.isEmpty then pure result
        else .blocked (atType p "fn.contract.discharge") "fn.contract.discharge"

def typeValueCall (w : World) (p f : String) (arg : Option Ty) : Build Ty :=
  if arg.isNone then .blocked (atType p "mod.names.lookup") "mod.names.lookup"
  else if (w.functions.lookup f).any (fun sig => !sig.finalEquals.isEmpty || !sig.gives.isEmpty) then
    .blocked (atType p "fn.contract.final") "by-value call gives outside fragment"
  else
    typeCall w p f [(.val,arg)]

mutual
def typeAtom (w : World) (env : Names) (p : String) (a : Atom) : Build Ty := do
  let here : TypeInput := {node := .atom a, world := w, locals := env}
  match a with
  | .unit | .bool _ => typeAnswer p here "expression type"
  | .negativeUnsigned .. =>
    typeCheck p here ["signed negation"]
    RuleSite.modelError .typing p "unsigned negation permitted"
  | .integer .. | .annotated .. => RuleSite.modelError .typing p "unresolved expression type"
  | .num .. => typeAnswer p here "expression type" ["literal fits"]
  | .localVar x =>
    if (atomType w env a).isNone then
      if x == "$unboundResult" then .reject (atType p "fn.contract.scope")
      else .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    else typeAnswer p here "expression type"
  | .field .. | .nested .. =>
    if (atomType w env a).isNone then .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    else typeAnswer p here "expression type"
  | .applied f x => typeValueCall w p f (env.lookup x)
  | .passing f ms xs _ =>
    let some h := w.functions.lookup f
      | return ← .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    unless ms.length == xs.length do return ← RuleSite.modelError .typing p "argument count"
    typeArgs w env p (h.params.map (·.2.2)) xs
    let args := ms.zip (xs.map (atomType w env))
    typeAnswer p ⟨.call f args,w,[],true⟩ "call result type" ["argument modes and types"]
  | .absurd _ => .blocked (atType p "logic.unreachable") "non-tail unreachable"
  | .proofInput _ => return .unit
  | .prove q _ =>
    checkNeed p q w env
    return .unit
  | .proveEq x none (.localVar y) =>
    checkNeed p (.same x y) w env
    return .unit
  | .proveEq x f rhs =>
    let lhs := f.elim (Atom.localVar x) (Atom.field x)
    let actual := atomType w env lhs
    let ty := if actual == some Ty.word then Ty.word else Ty.int 32 false
    typeCheck p {here with node := .expect actual (some ty)} ["type agreement"]
    match rhs with
    | .u32Literal n =>
      typeCheck p {here with node := .atom (.num n 32 false)} ["literal fits"]
    | .literal n =>
      let atom := if ty == Ty.word then Atom.num n 64 false true else .num n 32 false
      typeCheck p {here with node := .atom atom} ["literal fits"]
    | .localVar y => typeCheck p {here with node := .expect (env.lookup y) (some ty)} ["type agreement"]
    return .unit
  | .callValue f value => typeValueCall w p f (some (← typeAtom w env (p ++ ".argument") value))
  | .record t fs =>
    let some decl := w.records.lookup t
      | return ← .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    typeCheck p here ["literal fields"]
    typeFields w env p decl.fields fs
    return .record t
  | .variant t tag args =>
    let some ts := (w.enums.lookup t).bind (·.variants.lookup tag)
      | return ← .blocked (atType p "mod.names.lookup") "mod.names.lookup"
    typeCheck p here ["payload count"]
    typeArgs w env p ts args
    return .enumType t
  | .writeIndex x n result =>
    typeCheck p {here with node := .expect (env.lookup x) (some Ty.word)} ["type agreement"]
    typeCheck p {here with node := .atom (.num n 64 false)} ["literal fits"]
    typeAtom w env p result
  | .indexed x i =>
    match i with
    | .literal n =>
      typeCheck p {here with node := .atom (.num n 64 false)} ["literal fits"]
    | .localVar i =>
      typeCheck p {here with node := .expect (env.lookup i) (some Ty.word)} ["type agreement"]
    typeAnswer p {here with node := .array x} "array element type"
  | .element .. =>
    typeCheck p here ["element can be copied"]
    .blocked (atType p "core.check.element") "by-value element"
termination_by structural a

def typeFields (w : World) (env : Names) (p : String) (decl : Names) :
    List (String × Atom) → Build Unit
  | [] => pure ()
  | (f,a)::fs => do
    let t ← typeAtom w env (p ++ "." ++ f) a
    typeCheck p {node := .expect (some t) (decl.lookup f),world := w} ["type agreement"]
    typeFields w env p decl fs
termination_by structural children => children

def typeArgs (w : World) (env : Names) (p : String) (ts : List Ty) : List Atom → Build Unit
  | [] => pure ()
  | a::xs => do
    let t ← typeAtom w env (p ++ ".arg") a
    typeCheck p {node := .expect (some t) ts.head?,world := w} ["type agreement"]
    typeArgs w env (p ++ ".next") ts.tail xs
termination_by structural children => children
end

abbrev Typing := Names → Build Unit

def typeNode (implicit : List String) (w : World) (r : Ty) (p : String) (layer : Layer Typing) :
    Typing := fun env => do
  let site := fun n => ({node := n,world := w,locals := env} : TypeInput)
  let check := fun a b => typeCheck p (site (.expect a b)) ["type agreement"]
  let ignored := fun t cond => typeCheck p (site (.ignored t cond)) ["statement result"]
  match layer with
  | .transfer _ | .done => pure ()
  | .loop _ b k => b env; k env
  | .implicitReturn => if implicit.contains p then check (some .unit) (some r) else pure ()
  | .afterTerminal t k => t env; k env
  | .ret (.absurd _) .omitted => pure ()
  | .ret a _ => Build.stage (typeAtom w env p a) fun t => check (some t) (some r)
  | .bind x a k _ => Build.stage (typeAtom w env p a) fun t => k ((x,t)::env)
  | .letPlace pat root k =>
    let ty ← typeAtom w env p (.localVar root)
    if let (.tuple ps,.tuple ts) := (pat,ty) then
      typeCheck p (site (.patternCount ps.length ts.length false)) ["pattern count"]
    unless pat.matches w ty do
      return ← .blocked (atType p "ops.pat.let-place") "pattern shape outside owned-place fragment"
    -- A place keeps its unbound fields even when another field moves.
    k (pat.boundTypes w ty ++ env)
  | .matchPlace pat root arm k =>
    let ty ← typeAtom w env p (.localVar root)
    if let (.tuple ps,.tuple ts) := (pat,ty) then
      typeCheck p (site (.patternCount ps.length ts.length false)) ["pattern count"]
    unless pat.matches w ty do
      return ← .blocked (atType p "ops.pat.forms") "irrefutable match pattern outside fragment"
    -- A place keeps its unbound fields even when another field moves.
    arm (pat.boundTypes w ty ++ env)
    k env
  | .call f x k =>
    Build.stage (typeValueCall w p f (env.lookup x)) fun t =>
    Build.stage (ignored t false) fun () =>
    k env
  | .elements f x i j k =>
    check (env.lookup i) (some Ty.word)
    check (env.lookup j) (some Ty.word)
    let elem ← typeAnswer p (site (.array x)) "array element type"
    -- A header with final equalities here represents the one installed
    -- swap instance. Other instantiations need generic calls.
    if (w.functions.lookup f).any (fun h => !h.finalEquals.isEmpty) && elem != .int 32 false then
      return ← .blocked (atType p "values.modes.call-site") "swap element instantiation"
    ignored (← typeCall w p f [(.mut,some elem),(.mut,some elem)]) false
    k env
  | .branch c l b k =>
    check (env.lookup c) (some .bool)
    l env; b env; k env
  | .tailIf c l b =>
    check (env.lookup c) (some .bool)
    l env; b env
  | .matchEnum root arms k =>
    let .enumType name ← typeAtom w env p (.localVar root)
      | return ← .blocked (atType p "ops.pat.forms") "match on non-enum place"
    let pats := arms.map Prod.fst
    for pat in pats do
      let some ts := if pat.typeName == name then pat.payload w else none
        | return ← .blocked (atType p "ops.pat.forms") "variant or payload pattern outside fragment"
      typeCheck p (site (.patternCount pat.positions.length ts.length false)) ["pattern count"]
      -- A tag test leaves the enum intact. A payload move loses its siblings.
      if (pat.boundTypes w).any (fun (_,t) => !w.copyTy t) then
        let ignored := (ts.zip pat.positions).filterMap fun (t,b) =>
          if b.isNone then some t else none
        typeCheck p (site (.ignoredParts ignored)) ["discardable parts"]
    typeCheck p (site (.enumMatch name pats)) ["distinct variant arms","all variants covered"]
    for (pat,arm) in arms do arm (pat.boundTypes w ++ env)
    k env
  | .statement a k =>
    ignored (← typeAtom w env p a) false
    k env
  | .pending x (some t) _ k => k ((x,t)::env)
  | .pending _ none _ _ => .blocked (atType p "values.local") "deferred local type inference"
  | .assign x a k fs =>
    let t ← typeAtom w env p a
    let place ← match fs with
      | [] => pure (env.lookup x)
      | [f] => some <$> typeAtom w env p (.field x f)
      | _ => some <$> typeAtom w env p (.nested x fs)
    check (some t) place
    k env
  | .valueIf c a b discardResult k =>
    check (env.lookup c) (some .bool)
    let left ← typeAtom w env (p ++ ".yes") a
    check (some left) (some (← typeAtom w env (p ++ ".no") b))
    if discardResult then
      return ← .blocked (atType p "ops.statement.result") "discarded conditional result"
    ignored left true
    k env

def Layer.syntax : Layer α → Layer Unit
  | .done => .done
  | .implicitReturn => .implicitReturn
  | .afterTerminal .. => .afterTerminal () ()
  | .ret a proofs => .ret a proofs
  | .bind x a _ m => .bind x a () m
  | .letPlace pat root _ => .letPlace pat root ()
  | .matchPlace pat root _ _ => .matchPlace pat root () ()
  | .call f x _ => .call f x ()
  | .elements f x i j _ => .elements f x i j ()
  | .branch c .. => .branch c () () ()
  | .loop w .. => .loop w () ()
  | .transfer d => .transfer d
  | .tailIf c .. => .tailIf c () ()
  | .matchEnum root arms _ => .matchEnum root (arms.map fun (p,_) => (p,())) ()
  | .statement a _ => .statement a ()
  | .pending x t m _ => .pending x t m ()
  | .assign x a _ fields => .assign x a () fields
  | .valueIf c a b d _ => .valueIf c a b d ()

structure Reach where
  finishes : Bool := true
  breaksHere : Bool := false
  check : Bool → Build Unit := fun _ => pure ()
  implicit : List String := []

-- Written control flow, independent of values and proof search. A block
-- consumes its inner loop's breaks. The implicit unit return isn't a statement.
def Reach.thenBlock (a b : Reach) : Reach :=
  ⟨a.finishes && b.finishes, a.breaksHere || (a.finishes && b.breaksHere), fun canEnter => do
    a.check canEnter
    b.check (canEnter && a.finishes), a.implicit ++ if a.finishes then b.implicit else []⟩

def reachNode (w : World) (p : String) (node : Layer Reach) : Reach :=
  let check := fun r =>
    RuleSite.check .typing p ["statement reachable"] {node := .statement node.syntax, world := w, reachable := r}
      typingRules
  let statement : Reach := {check}
  match node with
  | .done => {}
  | .implicitReturn => {implicit := [p]}
  | .afterTerminal a b => a.thenBlock b
  | .ret .. => { statement with finishes := false }
  | .transfer d => { statement with finishes := false, breaksHere := d == .leave }
  | .loop _ body next =>
    (⟨body.breaksHere,false,fun r => check r *> body.check r,body.implicit⟩ : Reach).thenBlock next
  | .branch _ yes no next =>
    (⟨yes.finishes || no.finishes, yes.breaksHere || no.breaksHere,
      fun r => check r *> yes.check r *> no.check r,yes.implicit ++ no.implicit⟩ : Reach).thenBlock next
  | .matchPlace _ _ arm k => (statement.thenBlock arm).thenBlock k
  | .matchEnum _ arms k =>
    let cases := arms.map Prod.snd
    (⟨cases.any Reach.finishes,cases.any Reach.breaksHere,
      fun r => check r *> cases.forM (fun arm => arm.check r),cases.flatMap Reach.implicit⟩ : Reach).thenBlock k
  | .tailIf _ yes no =>
    ⟨false, yes.breaksHere || no.breaksHere,fun r => check r *> yes.check r *> no.check r,yes.implicit ++ no.implicit⟩
  | .bind _ _ k _ | .letPlace _ _ k | .call _ _ k | .elements _ _ _ _ k | .statement _ k
  | .pending _ _ _ k | .assign _ _ k _ | .valueIf _ _ _ _ k => statement.thenBlock k


namespace IntegerTyping

inductive Slot where
  | known (ty : Ty)
  | numeral (site : String)
  | deferred (site : String)
  | unknown
  deriving DecidableEq

structure Use where
  left : Slot
  right : Slot
  annotation : Bool := false

abbrev Env := List (String × Slot)

def localSlot (env : Env) (x : String) := (env.lookup x).getD .unknown

def knownLocals (env : Env) : Names :=
  env.filterMap fun | (x, .known t) => some (x,t) | _ => none

def slot (w : World) (env : Env) (p : String) : Atom → Slot
  | .integer _ _ (some t) => .known t
  | .integer _ _ none => .numeral p
  | .localVar x => localSlot env x
  | .annotated a _ | .writeIndex _ _ a => slot w env p a
  | a => ((atomType w (knownLocals env) a).map Slot.known).getD .unknown

-- The same child paths identify integer choices in inference, replay and
-- candidate validation. A child gets only its own declared field type.
mutual
def childUses (w : World) (env : Env) (p : String) : Atom → List Use
  | .record t fs => fieldUses w env p ((w.records.lookup t).map (·.fields) |>.getD []) fs
  | .writeIndex x _ a => ⟨localSlot env x,.known Ty.word,false⟩ :: childUses w env p a
  | .indexed _ (.localVar i) => [⟨localSlot env i,.known Ty.word,false⟩]
  | .passing f _ xs _ => argUses w env p (((w.functions.lookup f).map Header.params).getD [] |>.map (·.2.2)) xs
  | .variant t tag xs =>
    argUses w env p (((w.enums.lookup t).bind (·.variants.lookup tag)).getD []) xs
  | .applied f x => match (w.functions.lookup f).map Header.params with
    | some [(_, .val, t)] => [⟨localSlot env x,.known t,false⟩]
    | _ => []
  | .callValue f a =>
    let q := p ++ ".argument"
    match (w.functions.lookup f).map Header.params with
    | some [(_, .val, t)] => ⟨slot w env q a,.known t,false⟩ :: childUses w env q a
    | _ => []
  | _ => []
termination_by structural a => a

def fieldUses (w : World) (env : Env) (p : String) (decl : Names) : List (String × Atom) → List Use
  | [] => []
  | (f,a)::fs =>
    let q := p ++ "." ++ f
    let own := (decl.lookup f).toList.map fun t => Use.mk (slot w env q a) (.known t) false
    own ++ childUses w env q a ++ fieldUses w env p decl fs
termination_by structural children => children

def argUses (w : World) (env : Env) (p : String) (ts : List Ty) : List Atom → List Use
  | [] => []
  | a::xs =>
    let q := p ++ ".arg"
    let own := ts.head?.toList.map fun t => Use.mk (slot w env q a) (.known t) false
    own ++ childUses w env q a ++ argUses w env (p ++ ".next") ts.tail xs
termination_by structural children => children
end

def uses (w : World) (r : Ty) (p : String) (node : Layer (Env → List Use)) (env : Env) :
    List Use :=
  let op := slot w env p
  let lookup := localSlot env
  let need := fun x t => Use.mk (lookup x) (.known t) false
  let passed := fun f x => match (w.functions.lookup f).map Header.params with
    | some [(_, .val, t)] => [need x t]
    | _ => []
  let arg := childUses w env p
  match node with
  | .ret a _ => ⟨op a,.known r,false⟩ :: arg a
  | .bind x (.annotated a t) k _ =>
    ⟨op a,.known t,true⟩ :: arg a ++ k ((x,op a)::env)
  | .bind x a k _ => arg a ++ k ((x,op a)::env)
  | .matchEnum _ arms k =>
    (arms.flatMap fun (pat,arm) =>
      arm ((pat.boundTypes w).map (fun (x,t) => (x,Slot.known t)) ++ env)) ++ k env
  | .letPlace pat root k =>
    let bound := match lookup root with
      | .known ty => (pat.boundTypes w ty).map fun (x,t) => (x,Slot.known t)
      | _ => []
    k (bound ++ env)
  | .matchPlace pat root arm k =>
    let bound := match lookup root with
      | .known ty => (pat.boundTypes w ty).map fun (x,t) => (x,Slot.known t)
      | _ => []
    arm (bound ++ env) ++ k env
  | .call f x k => passed f x ++ k env
  | .elements _ _ i j k => need i Ty.word :: need j Ty.word :: k env
  | .branch c a b k => need c .bool :: a env ++ b env ++ k env
  | .tailIf c a b => need c .bool :: a env ++ b env
  | .valueIf c a b _ k =>
    [need c .bool,⟨slot w env (p ++ ".yes") a,slot w env (p ++ ".no") b,false⟩] ++
      arg a ++ arg b ++ k env
  | .loop _ a k | .afterTerminal a k => a env ++ k env
  | .pending x t _ k => k ((x,t.map Slot.known |>.getD (.deferred p))::env)
  | .assign x a k fs =>
    let dest := match fs with
      | [f] => slot w env (p ++ ".field") (.field x f)
      | [] => lookup x
      | _ => slot w env (p ++ ".field") (.nested x fs)
    ⟨op a,dest,false⟩ :: arg a ++ k env
  | .statement a k => arg a ++ k env
  | .done | .implicitReturn | .transfer _ => []

-- A written type constrains just the numerals reachable through type
-- equations. Two independent numerals of the same fixed type do not
-- create a constraint between the places that use them.
def site : Slot → Option String
  | .numeral p | .deferred p => some p
  | _ => none

def connected (edges : List Use) (origin : String) : List String :=
  (List.range edges.length).foldl (fun seen _ =>
    edges.foldl (fun seen u => match site u.left,site u.right with
      | some a,some b =>
        if seen.contains a then if seen.contains b then seen else b::seen
        else if seen.contains b then a::seen else seen
      | _,_ => seen) seen) [origin]

def fixedUses (edges : List Use) (p : String) : List Ty :=
  let sites := connected edges p
  (edges.filterMap fun u => match u.left,u.right with
    | a,.known t | .known t,a => if (site a).any sites.contains then some t else none
    | _,_ => none).eraseDups

def deferredType (edges : List Use) (p : String) : Option Ty :=
  match fixedUses edges p with
  | [t] => some t
  | [] =>
    let related := connected edges p
    let numeral := fun | Slot.numeral q => related.contains q | _ => false
    if edges.any (fun u => numeral u.left || numeral u.right) then some defaultInt else none
  | _ => none

def chooseType (p : String) (fixed : List Ty) (candidate : Ty)
    (rejectAs : RuleSite.RejectAs := .gap "integer inference") : Build Ty := do
  let answers ← RuleSite.run .typing p ["literal type","integer type choice"]
    {node := .integerChoice fixed candidate,world := {}} typingRules rejectAs
  let some t := answers.lookup "literal type" | return ← RuleSite.silent .typing p "literal type"
  return t

def proposedType (fixed : List Ty) : Ty :=
  match fixed.head? with
  | some (.int w s size) => .int w s size
  | _ => defaultInt

def findType (p : String) (fixed : List Ty) : Build Ty :=
  chooseType p fixed (proposedType fixed)

def resolveSlot (edges : List Use) : Slot → Build (Option Ty)
  | .known t => pure (some t)
  | .numeral p => some <$> findType p (fixedUses edges p)
  | .deferred p => pure (deferredType edges p)
  | .unknown => pure none

def spellInteger (n : Nat) (neg : Bool) (t : Ty) : Option Atom := do
  let .int bits signed size := t | none
  guard (!size || t == Ty.word)
  return if neg && !signed then .negativeUnsigned n bits
    else .num (if neg then -(Int.ofNat n) else Int.ofNat n) bits signed size

mutual
def resolveAtom (choose : String → List Ty → Build Ty) (edges : List Use) (p : String) :
    Atom → Build Atom
  | .integer n neg written => do
    let t ← match written with
      | some t => pure t
      | none => choose p (fixedUses edges p)
    let some a := spellInteger n neg t
      | return ← .blocked (atType p "types.primitive") "target-sized integer literal"
    return a
  | .writeIndex x n a => .writeIndex x n <$> resolveAtom choose edges p a
  | .annotated a _ => resolveAtom choose edges p a
  | .callValue f value => .callValue f <$> resolveAtom choose edges (p ++ ".argument") value
  | .record t fs => .record t <$> resolveFields choose edges p fs
  | .passing f ms xs proofs => return .passing f ms (← resolveArgs choose edges p xs) proofs
  | .variant t tag xs => .variant t tag <$> resolveArgs choose edges p xs
  | a => pure a
termination_by structural a => a

def resolveFields (choose : String → List Ty → Build Ty) (edges : List Use) (p : String) :
    List (String × Atom) → Build (List (String × Atom))
  | [] => pure []
  | (f,a)::fs => do
    return (f,← resolveAtom choose edges (p ++ "." ++ f) a)::(← resolveFields choose edges p fs)
termination_by structural children => children

def resolveArgs (choose : String → List Ty → Build Ty) (edges : List Use) (p : String) :
    List Atom → Build (List Atom)
  | [] => pure []
  | a::xs => do
    return (← resolveAtom choose edges (p ++ ".arg") a)::(← resolveArgs choose edges (p ++ ".next") xs)
termination_by structural children => children
end

def retype (choose : String → List Ty → Build Ty) (edges : List Use) (p : String) :
    Layer (Build Tree) → Build Tree
  | .done => pure .done
  | .implicitReturn => pure .implicitReturn
  | .transfer d => pure (.transfer d)
  | .ret a proofs => return .ret (← resolveAtom choose edges p a) proofs
  | .bind x a k m => return .bind x (← resolveAtom choose edges p a) (← k) m
  | .letPlace pat root k => .letPlace pat root <$> k
  | .matchPlace pat root arm k => return .matchPlace pat root (← arm) (← k)
  | .statement a k => return .statement (← resolveAtom choose edges p a) (← k)
  | .assign x a k fs => return .assign x (← resolveAtom choose edges p a) (← k) fs
  | .pending x t m k => .pending x (t <|> deferredType edges p) m <$> k
  | .call f x k => .call f x <$> k
  | .elements f x i j k => .elements f x i j <$> k
  | .loop _ b k => return .loop (← b) (← k)
  | .branch c a b k => return .branch c (← a) (← b) (← k)
  | .tailIf c a b => return .tailIf c (← a) (← b)
  | .matchEnum root arms k => do
    let cases ← arms.mapM fun (pat,arm) => return (pat,← arm)
    return .matchEnum root cases (← k)
  | .afterTerminal a b => return .afterTerminal (← a) (← b)
  | .valueIf c a b d k =>
    return .valueIf c (← resolveAtom choose edges (p ++ ".yes") a) (← resolveAtom choose edges (p ++ ".no") b) d (← k)

def resolve (p : Input) (env : Names) : Build Tree := do
  let edges := p.body.fold (uses p.world p.header.result) "body" (env.map fun (x,t) => (x,.known t))
  for u in edges.filter (·.annotation) do
    let some actual ← resolveSlot edges u.left
      | return ← .blocked (atType "body" "types.primitive") "initializer type"
    let some expected ← resolveSlot edges u.right
      | return ← .blocked (atType "body" "types.primitive") "initializer annotation"
    typeCheck "body" {node := .expect (some actual) (some expected), world := p.world} ["type agreement"]
  p.body.fold (retype findType edges) "body"

end IntegerTyping

-- Array lengths in this target-sized fragment must fit its word type.
def representableLengths : Ty → Bool
  | .array elem n => decide (n < 2^64) && representableLengths elem
  | _ => true

def Header.validFinals (h : Header) : Bool :=
  h.finalEquals.all (fun (x,y) =>
      h.params.lookup x == some (.mut,.int 32 false) &&
      (h.params.lookup y).any (·.2 == .int 32 false))

def functionHeader (h : Header) : Build Unit :=
  if h.validFinals then pure ()
  else .blocked (atType "declarations" "fn.contract.final") "function gives outside fragment"

def dropHeader (h : Header) : Build Unit :=
  if !h.dropDef then pure ()
  else match h.params, h.result with
    | [(_, .mut, .record _)], .unit => pure ()
    | _, _ => .blocked (atType "declarations" "core.check.drop-def") "Drop receiver outside fragment"

-- spec: ops.deref.star
-- A written step on a parameter denotes its existing borrowed place.
-- A non-reference record needs trait selection, outside this fragment.
def writtenDeref (h : Header) (x : String) : Build Unit := do
  let site := atType x "ops.deref.star"
  match h.params.lookup x with
  | some (.shr, _) | some (.mut, _) => Build.act site ()
  | some (.val, .record _) | some (.val, .enumType _) =>
    .blocked site "ops.deref.trait"
  | some (.val, _) => .reject site
  | none => .blocked site "dereference outside parameter fragment"

def typingDeclarations (p : Input) (rules := typingRules) : Build Unit := Build.stage (functionHeader p.header) fun () => do
  for x in p.header.writtenStars do writtenDeref p.header x
  dropHeader p.header
  if p.header.dropDef then
    match p.body with
    | .implicitReturn | .ret .unit _ => pure ()
    | _ => return ← .blocked (atType "body" "core.check.drop-def") "Drop method body outside fragment"
  typeCheck "declarations" {node := .declarations,world := p.world} ["distinct declarations","finite inline records"] rules
  if p.world.glueSigs.any (fun (name,_) => (p.world.functions.lookup name).isSome) then
    return ← .blocked (atType "declarations" "mod.names.collision") "generated drop name already declared"
  if !knownDeclarations p.world || !knownType p.world p.header.result ||
      !(p.header.params.all fun (_,_,t) => knownType p.world t) then
    return ← .blocked (atType "declarations" "mod.names.lookup") "mod.names.lookup"
  let types := p.header.result :: p.header.params.map (·.2.2) ++
    p.world.records.flatMap (fun (_,r) => r.fields.map Prod.snd) ++
    p.world.enums.flatMap (fun (_,d) => d.variants.flatMap Prod.snd) ++
    p.world.functions.flatMap (fun (_,h) => h.result :: h.params.map (·.2.2))
  unless types.all representableLengths do
    return ← .blocked (atType "declarations" "types.array") "array length outside target"
  let env := p.header.params.map fun (x,_,t) => (x,t)
  for (x,_) in p.world.records do
    typeCheck x ⟨.record x,p.world,env,true⟩ ["Copy declaration"] rules
  for (x,_) in p.world.enums do
    typeCheck x ⟨.enumDecl x,p.world,env,true⟩ ["Copy declaration"] rules
  let resultEnv := (p.header.resultName,p.header.result)::env
  for (_,q) in p.header.gives do
    checkNeed "gives" q p.world resultEnv rules
  for q in p.header.needs do
    checkNeed "needs" q p.world env rules

-- The shared fragment can transfer a linear parameter intact after
-- observations. Partial linear moves still need source-level tracking of
-- the enclosing obligation. This guard only limits coverage. Ordinary
-- typing, source selection and the Core checker still check every use.
private def observesThenReturns (w : World) (x : String) (ty : Ty) : Tree → Bool
  | .ret (.localVar y) _ => x == y
  | .letPlace pat root k =>
    root == x && (pat.boundTypes w ty).all (fun (y,t) => y != x && w.copyTy t) &&
      observesThenReturns w x ty k
  | .matchPlace pat root .done k =>
    root == x && (pat.boundTypes w ty).all (fun (_,t) => w.copyTy t) &&
      observesThenReturns w x ty k
  | .matchEnum root arms k =>
    root == x && arms.all (fun (pat,a) => pat.names.isEmpty && match a with
      | .done => true
      | _ => false) && observesThenReturns w x ty k
  | _ => false

private def intactTransfer (p : Input) (candidate : Tree) : Bool :=
  match p.header.params with
  | [(x,.val,ty)] => ty.inlineNames.any p.world.linearNames.contains &&
    !p.world.copyTy ty && observesThenReturns p.world x ty candidate
  | _ => false

-- Whole linear enums have no record fields to move piecemeal. Keep
-- non-enum declarations and assignment/loop obligations outside this
-- extension. Source cleanup checks the payloads and Core checks joins.
private def linearEnumFragment (w : World) (candidate : Tree) : Bool :=
  w.linearNames.all (fun name => (w.enums.lookup name).any fun e => !e.drop && !e.copy) &&
    candidate.fold (fun _ layer => match layer with
      | .done | .implicitReturn | .ret .. => true
      | .call _ _ k | .letPlace (.tuple _) _ k | .bind _ (.localVar _) k false => k
      | .matchEnum _ arms k => k && arms.all Prod.snd
      | .branch _ l r k => l && r && k
      | _ => false) "body"

def checkTypedBody (p : Input) (candidate : Tree) : Build Unit :=
  let reach := candidate.fold (reachNode p.world) "body"
  let env := p.header.params.map fun (x,_,t) => (x,t)
  Build.stage (reach.check true) fun () =>
    Build.stage (candidate.fold (typeNode reach.implicit p.world p.header.result) "body" env) fun () =>
      if p.world.linearNames.isEmpty || intactTransfer p candidate ||
          linearEnumFragment p.world candidate then pure ()
      else .blocked (atType "body" "types.class.discard") "linear obligations"

namespace TypingCandidate

def name (bindings : Bindings) (x : String) : String :=
  (bindings.lookup x).getD x

def requireShape (site : String) (same : Bool) : Build Unit :=
  if same then pure () else .invalidCandidate (atType site "") "candidate changed the syntax"

def checkIntegerType (site : String) (fixed : List Ty) (candidate : Ty) : Build Ty :=
  let policy := if IntegerTyping.validType (IntegerTyping.proposedType fixed) fixed then
    RuleSite.RejectAs.invalidCandidate "inconsistent integer type"
  else
    .gap "integer inference"
  IntegerTyping.chooseType site fixed candidate policy

-- Compound expressions are checked recursively below. Compare only
-- leaves here so kernel reduction never needs a derived nested BEq.
def sameLeaf : Atom → Atom → Bool
  | .unit, .unit => true
  | .bool x, .bool y => x == y
  | .num n w s a, .num m v t b => n == m && w == v && s == t && a == b
  | .negativeUnsigned n w, .negativeUnsigned m v => n == m && w == v
  | .localVar x, .localVar y => x == y
  | .nested x fs, .nested y gs => x == y && fs == gs
  | .field x f, .field y g | .applied x f, .applied y g => x == y && f == g
  | .absurd a, .absurd b | .proofInput a, .proofInput b => a == b
  | .prove q a, .prove r b => q == r && a == b
  | .proveEq x f i, .proveEq y g j => x == y && f == g && i == j
  | .indexed x i, .indexed y j => x == y && i == j
  | .element x i, .element y j => x == y && i == j
  | _, _ => false

mutual
def atom (w : World) (edges : List IntegerTyping.Use) (env : Names)
    (bindings : Bindings) (site : String) (candidate : Atom) : Atom → Build Unit
  | .annotated value t => do
    atom w edges env bindings site candidate value
    let actual ← typeAtom w env site candidate
    typeCheck site {node := .expect (some actual) (some t),world := w} ["type agreement"]
  | .integer n neg written => do
    let t ← match written,candidate with
      | some t,_ => pure t
      | none,.num _ width signed size =>
        checkIntegerType site (IntegerTyping.fixedUses edges site) (.int width signed size)
      | none,.negativeUnsigned _ width =>
        checkIntegerType site (IntegerTyping.fixedUses edges site) (.int width false)
      | _,_ => .invalidCandidate (atType site "") "expected an integer literal"
    let some expected := IntegerTyping.spellInteger n neg t
      | return ← .blocked (atType site "types.primitive") "target-sized integer literal"
    requireShape site (sameLeaf expected candidate)
  | .writeIndex x n a => do
    let .writeIndex y m b := candidate | return ← requireShape site false
    requireShape site (name bindings x == y && n == m)
    atom w edges env bindings site b a
  | .callValue f a => do
    let .callValue g b := candidate
      | return ← .invalidCandidate (atType site "") "expected a value call"
    requireShape site (f == g)
    atom w edges env bindings (site ++ ".argument") b a
  | .record t fs => do
    let .record u gs := candidate | return ← requireShape site false
    requireShape site (t == u)
    fields w edges env bindings site gs fs
  | .passing f ms xs proofs => do
    let .passing g ns ys offered := candidate | return ← requireShape site false
    requireShape site (f == g && ms == ns && proofs == offered)
    args w edges env bindings site ys xs
  | .variant t v xs => do
    let .variant u z ys := candidate | return ← requireShape site false
    requireShape site (t == u && v == z)
    args w edges env bindings site ys xs
  | a => requireShape site (sameLeaf (a.rename (name bindings)) candidate)
termination_by structural a => a

def fields (w : World) (edges : List IntegerTyping.Use) (env : Names)
    (bindings : Bindings) (p : String) (gs : List (String × Atom)) : List (String × Atom) → Build Unit
  | [] => requireShape p gs.isEmpty
  | (f,a)::fs => do
    let (g,b)::rest := gs | return ← requireShape p false
    requireShape p (f == g)
    atom w edges env bindings (p ++ "." ++ f) b a
    fields w edges env bindings p rest fs
termination_by structural children => children

def args (w : World) (edges : List IntegerTyping.Use) (env : Names)
    (bindings : Bindings) (p : String) (ys : List Atom) : List Atom → Build Unit
  | [] => requireShape p ys.isEmpty
  | a::xs => do
    let b::rest := ys | return ← requireShape p false
    atom w edges env bindings (p ++ ".arg") b a
    args w edges env bindings (p ++ ".next") rest xs
termination_by structural children => children
end

mutual
def shape (w : World) (edges : List IntegerTyping.Use) (env : Names) (bindings : Bindings) (p : String) :
    Tree → Tree → Build Unit
  | .done,.done | .implicitReturn,.implicitReturn => pure ()
  | .transfer a,.transfer b => requireShape p (a == b)
  | .ret a x,.ret b y => do
    requireShape p (x == y)
    atom w edges env bindings p b a
  | .bind x a k m,.bind y b rest n => do
    requireShape p (!(env.any (·.1 == y)) && m == n)
    atom w edges env bindings p b a
    let t ← typeAtom w env p b
    shape w edges ((y,t)::env) ((x,y)::bindings) (p ++ ".next") k rest
  | .letPlace a x k,.letPlace b y rest => do
    let names := (a.bindings.map Prod.snd).zip (b.bindings.map Prod.snd)
    let binders := names.map Prod.snd
    let renameBinder := fun z => (names.lookup z).getD z
    requireShape p (name bindings x == y && a.rename renameBinder == b &&
      decide binders.Nodup && binders.all (fun z => !(env.any (·.1 == z))))
    let ty ← typeAtom w env p (.localVar y)
    shape w edges (b.boundTypes w ty ++ env) (names ++ bindings) (p ++ ".next") k rest
  | .call f x k,.call g y rest => do
    requireShape p (f == g && name bindings x == y)
    shape w edges env bindings (p ++ ".next") k rest
  | .elements f x i j k,.elements g y a b rest => do
    requireShape p (f == g && name bindings x == y && name bindings i == a && name bindings j == b)
    shape w edges env bindings (p ++ ".next") k rest
  | .statement a k,.statement b rest => do
    atom w edges env bindings p b a
    shape w edges env bindings (p ++ ".next") k rest
  | .loop a k,.loop b rest => do
    shape w edges env bindings (p ++ ".body") a b
    shape w edges env bindings (p ++ ".next") k rest
  | .afterTerminal a k,.afterTerminal b rest => do
    shape w edges env bindings (p ++ ".end") a b
    shape w edges env bindings (p ++ ".next") k rest
  | .tailIf c a b,.tailIf d x y => do
    requireShape p (name bindings c == d)
    shape w edges env bindings (p ++ ".yes") a x
    shape w edges env bindings (p ++ ".no") b y
  | .matchPlace a x body k,.matchPlace b y checked rest => do
    let names := (a.bindings.map Prod.snd).zip (b.bindings.map Prod.snd)
    let binders := names.map Prod.snd
    requireShape p (name bindings x == y && a.rename (fun z => (names.lookup z).getD z) == b &&
      decide binders.Nodup && binders.all (fun z => !(env.any (·.1 == z))))
    let ty ← typeAtom w env p (.localVar y)
    shape w edges (b.boundTypes w ty ++ env) (names ++ bindings) (p ++ ".arm") body checked
    shape w edges env bindings (p ++ ".next") k rest
  | .matchEnum x a k,.matchEnum y b rest => do
    requireShape p (name bindings x == y && a.length == b.length)
    shapeArms w edges env bindings p a b
    shape w edges env bindings (p ++ ".next") k rest
  | .branch c a b k,.branch d x y rest => do
    requireShape p (name bindings c == d)
    shape w edges env bindings (p ++ ".yes") a x
    shape w edges env bindings (p ++ ".no") b y
    shape w edges env bindings (p ++ ".next") k rest
  | .valueIf c a b discardResult k,.valueIf d x y ignored rest => do
    requireShape p (name bindings c == d && discardResult == ignored)
    atom w edges env bindings (p ++ ".yes") x a
    atom w edges env bindings (p ++ ".no") y b
    shape w edges env bindings (p ++ ".next") k rest
  | .pending x t m k,.pending y u n rest => do
    requireShape p ((t <|> IntegerTyping.deferredType edges p) == u && m == n && !(env.any (·.1 == y)))
    let some ty := u | return ← .blocked (atType p "values.local") "deferred local type inference"
    shape w edges ((y,ty)::env) ((x,y)::bindings) (p ++ ".next") k rest
  | .assign x a k fs,.assign y b rest gs => do
    requireShape p (name bindings x == y && fs == gs)
    atom w edges env bindings p b a
    shape w edges env bindings (p ++ ".next") k rest
  | _,_ => requireShape p false
termination_by structural tree _ => tree

def shapeArms (w : World) (edges : List IntegerTyping.Use) (env : Names) (bindings : Bindings) (p : String) :
    List (EnumPattern × Tree) → List (EnumPattern × Tree) → Build Unit
  | (pat,body)::a,(cand,checked)::b => do
    let renamed := pat.names.zip cand.names
    requireShape p (pat.renamed (fun z => (renamed.lookup z).getD z) == cand &&
      decide cand.names.Nodup && cand.names.all (fun z => !(env.any (·.1 == z))))
    shape w edges (cand.boundTypes w ++ env) (renamed ++ bindings)
      (p ++ "." ++ pat.variant) body checked
    shapeArms w edges env bindings p a b
  | _,_ => pure ()
termination_by structural arms _ => arms
end

def checkBody (p : Input) (candidate : Tree) : Build Unit :=
  let env := p.header.params.map fun (x,_,t) => (x,t)
  let slots := env.map fun (x,t) => (x,IntegerTyping.Slot.known t)
  let uses := p.body.fold (IntegerTyping.uses p.world p.header.result) "body" slots
  Build.stage (shape p.world uses env (env.map fun (x,_) => (x,x)) "body" p.body candidate)
    (fun () => checkTypedBody p candidate)

def check (p : Input) (candidate : Tree) (rules := typingRules) : Build Unit :=
  Build.stage (typingDeclarations p rules) (fun _ => checkBody p candidate)

/-- Propose the obvious choices for verdict tests. The proposal never runs
the rules for type agreement, literal choice, or literal range. Those sites
belong to the candidate check. -/
def propose (p : Input) : Build Tree :=
  let env := p.header.params.map fun (x,_,t) => (x,IntegerTyping.Slot.known t)
  let uses := p.body.fold (IntegerTyping.uses p.world p.header.result) "body" env
  p.body.fold (IntegerTyping.retype (fun _ fixed => pure (IntegerTyping.proposedType fixed))
    uses) "body"

end TypingCandidate

def typing (p : Input) : Build Input :=
  Build.stage (typingDeclarations p) fun _ =>
    Build.stage (IntegerTyping.resolve p (p.header.params.map fun (x,_,t) => (x,t))) fun typed =>
      Build.stage (TypingCandidate.checkBody p typed) fun _ => pure {p with body := typed}

end Reference.Shared
