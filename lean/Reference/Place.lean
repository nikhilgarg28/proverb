/-
The reference for placing a macro's typed template at its uses (RFC 0016,
`macro.use.expansion`): the fixed expression subset, adapted from #174.

Type checking types a macro's template once, as the body of a function
whose parameters stand for the macro's code parameters, and types a use as
a call of that function. Placement turns each such call into the template:
a copy of the typed body in which

- each type parameter of the macro is the use's type argument,
- each bound of the macro is met as the use met it,
- each local of the template is a fresh local of the user,
- each syntax node is the node of the use, and
- each read of a parameter is the argument's code, which may bind locals of
  its own: every copy after the first binds fresh ones.

The compiler's trees name their types, paths and terms by their place in
the declaration's tables. Here a tree has no tables: every type, path and
term is written out where it is named, so placement is substitution and
nothing else. A tree is read as the compiler writes it for this
comparison, each part marked with what it is:

- `{"s": name, "f": {..}}`, a struct and its fields;
- `{"n": name, "v": x}`, a named reference (`TyId`, `PathId`, `TermId`,
  `LocalId`, `NodeId`);
- `{"e": enum, "c": variant}` with `"v"` (one part), `"t"` (parts in
  order) or `"f"` (named parts).

Placement knows the few forms it acts on and copies every other form part
by part, so a form added to the typed tree needs nothing here unless
placement treats it specially.
-/
import Lean.Data.Json

open Lean

namespace Reference.Place

/-- Evidence slots for a macro parameter. Preserve the written prefix and
append each distinct instantiated supertrait at its first visit. The caller
must supply ordinary evidence for every slot before placement. -/
def evidenceSlots {α : Type} [BEq α] (parents : α → List α) (written : Array α)
    (limit := 256) : Option (Array α) := Id.run do
  let mut slots := written
  for i in [:limit] do
    let some b := slots[i]? | return some slots
    for parent in parents b do
      unless slots.contains parent do slots := slots.push parent
  return if slots.size ≤ limit then some slots else none

def field (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok v => v
  | .error _ => .null

def items (j : Json) : Array Json :=
  match j with
  | .arr xs => xs
  | _ => #[]

def text (j : Json) : String :=
  match j with
  | .str s => s
  | _ => ""

/-- What a named reference holds. -/
def reference? (j : Json) (name : String) : Option Json :=
  if field j "n" == .str name then some (field j "v") else none

def idOf? (j : Json) (name : String) : Option Nat :=
  (reference? j name).bind fun v => v.getNat?.toOption

/-- The variant of a value of an enum. -/
def variant? (j : Json) (enum : String) : Option String :=
  if field j "e" == .str enum then some (text (field j "c")) else none

/-- The fields of a struct. -/
def fieldsOf (j : Json) : Json := field j "f"

def parts (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.foldl (fun acc k v => (k, v) :: acc) []
  | _ => []

/-- A tree with each of its parts through `f`. -/
def eachPart {m : Type → Type} [Monad m] (f : Json → m Json) (j : Json) : m Json :=
  match j with
  | .arr xs => Json.arr <$> xs.mapM f
  | .obj _ => do
    let mut out := []
    for (k, v) in parts j do
      out := (k, ← f v) :: out
    return Json.mkObj out
  | j => pure j

/-- A struct with some of its fields replaced. -/
def withFields (j : Json) (changed : List (String × Json)) : Json :=
  let fields := changed.foldl (fun f (k, v) => f.setObjVal! k v) (fieldsOf j)
  j.setObjVal! "f" fields

/-! ## Trees without tables -/

structure Tables where
  paths : Array Json
  tys : Array Json
  terms : Array Json

/-- The tree with every type, path and term written out where it is
named. -/
partial def written (t : Tables) (j : Json) : Json :=
  match idOf? j "TyId" with
  | some i => written t (t.tys[i]?.getD .null)
  | none =>
    match idOf? j "TermId" with
    | some i => written t (t.terms[i]?.getD .null)
    | none =>
      match idOf? j "PathId" with
      | some i => Json.mkObj [("n", "PathId"), ("v", t.paths[i]?.getD .null)]
      | none => Id.run (eachPart (fun c => pure (written t c)) j)

def tablesOf (decl : Json) : Tables :=
  let f := fieldsOf decl
  { paths := items (field f "paths"), tys := items (field f "tys"), terms := items (field f "terms") }

/-- The path a written-out reference names. -/
def pathOf (j : Json) : String := text (field j "v")

/-! ## Placement -/

/-- How one piece of code is copied. -/
structure Copy where
  /-- the code is a macro's template, not the user's own -/
  template : Bool := false
  /-- the code is a second or later copy of an argument -/
  again : Bool := false
  /-- the template's locals, by their number -/
  declared : Array Json := #[]
  /-- the local each local of the code is in the copy -/
  locals : List (Nat × Nat) := []
  /-- the template's parameters, each with the argument's code -/
  arguments : List (Nat × Json) := []
  /-- how many times each argument has been placed -/
  placed : List (Nat × Nat) := []
  /-- the macro's type parameters, each with the use's type argument -/
  types : List (String × Json) := []
  /-- what meets each bound of the macro at the use -/
  impls : List (String × Json × Json) := []
  /-- Exit targets in this piece, innermost first. Only loops accept implicit exits. -/
  labels : List (Json × String × Bool) := []
  /-- the node of the use -/
  node : Option Json := none

structure Env where
  /-- the typed template of each macro, by its path, written out -/
  macros : List (String × Json)

structure St where
  /-- the user's locals, and after them the ones placement adds -/
  locals : Array Json
  /-- Optional work limit for a comparison run. Exhaustion reports an
  incomplete comparison, with no verdict on the program. -/
  fuel : Option Nat := none
  /-- An outer use pays for every copied expression in its expansion.
  The surrounding function and sibling uses have independent costs. -/
  useLimit : Nat := 1048576
  remaining : Nat := 0
  /-- the macros being placed, innermost first -/
  opened : List String := []
  /-- Depth in the output, including any enclosing template loops. -/
  depth : Nat := 0
  cur : Copy := {}

abbrev M := StateT St (Except String)

def localRef (n : Nat) : Json := Json.mkObj [("n", "LocalId"), ("v", n)]

/-- The locals a piece of code binds: every local it names that is not a
read of one (`ExprKind::Local`, `ExprKind::Final`). -/
partial def binders (j : Json) : List Nat :=
  match variant? j "ExprKind" with
  | some "local" | some "final" | some "continued" => []
  | _ =>
    match idOf? j "LocalId" with
    | some l => [l]
    | none =>
      match j with
      | .arr xs => xs.toList.flatMap binders
      | .obj _ => (parts j).flatMap fun (_, v) => binders v
      | _ => []

mutual

/-- The local that a local of the code is in the copy. -/
partial def localOf (env : Env) (l : Nat) : M Nat := do
  let c := (← get).cur
  if let some to := c.locals.lookup l then return to
  if !c.template then return l
  if (c.arguments.lookup l).isSome then
    throw "an argument of a macro used as a place, not read"
  let some decl := c.declared[l]? | throw "a template that names a local it does not declare"
  -- its type in the user's terms, its node the use
  let decl ← walk env decl
  let to := (← get).locals.size
  modify fun s =>
    { s with locals := s.locals.push decl, cur := { s.cur with locals := (l, to) :: s.cur.locals } }
  return to

partial def walk (env : Env) (j : Json) : M Json := do
  let c := (← get).cur
  if (reference? j "NodeId").isSome then return c.node.getD j
  if let some l := idOf? j "LocalId" then return localRef (← localOf env l)
  if c.template then
    -- The argument path below visits the caller's reads with its own
    -- environment. Only template moves can change under substitution.
    if !c.types.isEmpty && variant? j "UseMode" == some "move" then
      return Json.mkObj [("e", "UseMode"), ("c", "placed")]
    match variant? j "Ty" with
    | some "param" =>
      -- a type parameter of the macro is the use's type argument
      if let some to := c.types.lookup (text (field j "v")) then return to
    | some "array" =>
      let len := field (fieldsOf j) "len"
      if variant? len "LenKey" == some "param" && (c.types.lookup (text (field len "v"))).isSome then
        throw "a length that is a parameter of the macro"
    | some "closure" => throw "a closure in the template of a macro"
    | _ => pure ()
    if variant? j "ImplRef" == some "bound" then
      let both := items (field j "t")
      let bound := both[0]?.getD .null
      let ty := both[1]?.getD .null
      if variant? ty "Ty" == some "param" then
        let name := text (field ty "v")
        if (c.types.lookup name).isSome then
          -- a bound of the macro: met as the use met it
          match c.impls.find? (fun (p, b, _) => p == name && b == bound) with
          | some (_, _, met) => return met
          | none => throw "a template that relies on what a bound of the macro implies"
  if field j "s" == .str "Expr" then return ← expr env j
  eachPart (walk env) j

partial def expr (env : Env) (j : Json) : M Json := do
  unless (← get).opened.isEmpty do
    if (← get).remaining == 0 then throw "placement work budget exhausted"
    modify fun s => { s with remaining := s.remaining - 1 }
  if let some left := (← get).fuel then
    if left == 0 then throw "comparison budget exhausted"
    modify fun s => { s with fuel := some (left - 1) }
  let c := (← get).cur
  let f := fieldsOf j
  let kind := field f "kind"
  match variant? kind "ExprKind" with
  | some "local" =>
    -- A proposition parameter denotes the caller's assertion directly.
    -- Its typed read has no runtime use operation.
    if c.template && variant? (field f "role") "Role" == some "prop" then
      if let some l := idOf? (field kind "v") "LocalId" then
        if let some argument := c.arguments.lookup l then
          unless variant? (field (fieldsOf argument) "role") "Role" == some "prop" do
            throw "a proposition splice without a proposition"
          let times := (c.placed.lookup l).getD 0 + 1
          modify fun s => { s with cur := { s.cur with placed := (l, times) :: s.cur.placed } }
          return ← argumentCode env (times > 1) argument
  | some "use" =>
    let place := field (fieldsOf kind) "place"
    let placeKind := field (fieldsOf place) "kind"
    if c.template && variant? placeKind "ExprKind" == some "local" then
      if let some l := idOf? (field placeKind "v") "LocalId" then
        if let some argument := c.arguments.lookup l then
          -- a read of a parameter of the template is the argument
          let times := (c.placed.lookup l).getD 0 + 1
          modify fun s => { s with cur := { s.cur with placed := (l, times) :: s.cur.placed } }
          return ← argumentCode env (times > 1) argument
  | some "borrow" =>
    -- A splice is checked as a value before we know whether its caller
    -- lends it. Only a direct read exposes a location through the loan.
    let kf := fieldsOf kind
    let operand := field (fieldsOf (field kf "place")) "kind"
    let splice := match variant? operand "ExprKind" with
      | some "call" => true
      | some "use" =>
        let root := field (fieldsOf (field (fieldsOf operand) "place")) "kind"
        variant? root "ExprKind" == some "local" &&
          ((idOf? (field root "v") "LocalId").bind fun l => c.arguments.lookup l).isSome
      | _ => false
    let out ← eachPart (walk env) j
    let loan := field (fieldsOf out) "kind"
    let placed := field (fieldsOf (field (fieldsOf loan) "place")) "kind"
    if splice && variant? (field kf "mode") "Mode" == some "shr" &&
        variant? placed "ExprKind" == some "use" then
      let loc := field (fieldsOf placed) "place"
      return withFields out [("kind", withFields loan [("place", loc)])]
    return out
  | some "loop" | some "for" | some "while" | some "whileLet" | some "tryBlock" =>
    -- Only the body is in the scope of the new binder. The condition,
    -- iterator and else block are in the enclosing scope.
    let kf := fieldsOf kind
    let old := field kf "label"
    let depth := (← get).depth
    let implicitExit := variant? kind "ExprKind" != some "tryBlock"
    let label := if implicitExit then s!"$macro_loop_{depth}" else s!"$macro_try_{depth}"
    let rest ← eachPart (walk env) (withFields j [("kind", withFields kind [("body", .null)])])
    modify fun s => { s with depth := depth + 1, cur := { s.cur with labels := (old, label, implicitExit) :: c.labels } }
    let body ← walk env (field kf "body")
    modify fun s => { s with depth, cur := { s.cur with labels := c.labels } }
    let out := withFields (field (fieldsOf rest) "kind") [("label", .str label), ("body", body)]
    return withFields rest [("kind", out)]
  | some "break" | some "continue" =>
    let old := field (fieldsOf kind) "label"
    if let some (_, label, _) := c.labels.find? (fun (l, _, implicitExit) => if old.isNull then implicitExit else old == l) then
      return ← eachPart (walk env) (withFields j [("kind", withFields kind [("label", .str label)])])
    -- A splice has already resolved any exit to an outer caller loop.
    -- Never let a remaining unbound jump pick up a new target.
    if old.isNull && (← get).depth > 0 then throw "a caller exit under a template loop"
  | some "return" => if c.template then throw "`return` in the template of a macro"
  | some "try" => if c.template then throw "`?` in the template of a macro"
  | some "closure" => if c.template || c.again then throw "a closure in code a macro places"
  | some "call" =>
    let cf := fieldsOf kind
    let callee ← walk env (field cf "callee")
    let args ← (items (field cf "args")).mapM (walk env)
    let needs ← (items (field cf "needs")).mapM (walk env)
    let node ← walk env (field f "node")
    let ty ← walk env (field f "ty")
    match env.macros.lookup (pathOf (field (fieldsOf callee) "item")) with
    | some m => return ← place env m callee args needs node ty (field f "role")
    | none =>
      let cf := [("callee", callee), ("args", Json.arr args)] ++
        (if (field cf "needs").isNull then [] else [("needs", Json.arr needs)])
      let kind := kind.setObjVal! "f" (cf.foldl (fun o (k, v) => o.setObjVal! k v) (fieldsOf kind))
      return withFields j [("node", node), ("ty", ty), ("kind", kind)]
  | _ => pure ()
  eachPart (walk env) j

/-- An argument where its parameter is read. It is the user's code, and
stays as it is, but that a copy after the first binds locals of its own. -/
partial def argumentCode (env : Env) (again : Bool) (argument : Json) : M Json := do
  let outer := (← get).cur
  let mut fresh := []
  if again then
    for l in (binders argument).eraseDups do
      let s ← get
      let some decl := s.locals[l]? | throw "an argument that binds a local its function does not declare"
      fresh := (l, s.locals.size) :: fresh
      set { s with locals := s.locals.push decl }
  modify fun s => { s with cur := { again, locals := fresh } }
  -- The binder table is complete before we traverse dependent types.
  for (_, to) in fresh do
    let decl ← walk env (← get).locals[to]!
    modify fun s => { s with locals := s.locals.set! to decl }
  let out ← walk env argument
  modify fun s => { s with cur := outer }
  return out

/-- The template of the macro `m` in place of a use of it. -/
partial def place (env : Env) (m callee : Json) (args needs : Array Json) (node ty role : Json) :
    M Json := do
  let mf := fieldsOf m
  let name := pathOf (field mf "path")
  if (← get).opened.contains name then throw "a macro whose template uses the macro itself"
  -- These tables on current main need their own merge when nodes
  -- move. They cannot disappear even when the body still looks right.
  for key in ["opened_bodies", "strategies", "type_impls", "langs"] do
    unless (items (field mf key)).isEmpty do
      throw s!"a template with entries in {key}"
  let kind := field mf "kind"
  unless variant? kind "DeclKind" == some "fn" || variant? kind "DeclKind" == some "logicFn" do
    throw "a macro that is not one template"
  let f := fieldsOf (field kind "v")
  let body := field f "body"
  if body.isNull then throw "a macro with no body"
  let cf := fieldsOf callee
  for key in ["outputs", "agree"] do
    unless (items (field cf key)).isEmpty do
      throw s!"a call with {key}"
  if !(items (field f "generic")).isEmpty || !(items (field cf "logical")).isEmpty then
    throw "a macro with logical parameters"
  if !(items (field f "needs")).isEmpty || !(items (field f "gives")).isEmpty || !needs.isEmpty then
    throw "a macro with `needs` or `gives`"
  let params := items (field f "params")
  let typeParams := items (field f "type_params")
  let given := items (field cf "types")
  if params.size != args.size || typeParams.size != given.size then
    throw "a use with a different number of arguments"
  let bounds := typeParams.flatMap fun p =>
    (items (field (fieldsOf p) "bounds")).map fun b => (text (field (fieldsOf p) "name"), b)
  let met := items (field cf "impls")
  if !(items (field f "wheres")).isEmpty || bounds.size != met.size then
    throw "a macro with a `where` clause"
  let outer := (← get).cur
  let copy : Copy := {
    template := true
    declared := items (field f "locals")
    node := some node
    types := (typeParams.zip given).toList.map fun (p, t) => (text (field (fieldsOf p) "name"), t)
    impls := (bounds.zip met).toList.map fun ((p, b), i) => (p, b, i)
    arguments := (params.zip args).toList.filterMap fun (p, a) =>
      (idOf? (field (fieldsOf p) "local") "LocalId").map fun l => (l, a) }
  modify fun s =>
    { s with cur := copy, opened := name :: s.opened,
             remaining := if s.opened.isEmpty then s.useLimit else s.remaining }
  let block ← walk env body
  modify fun s => { s with cur := outer, opened := s.opened.drop 1 }
  -- a body that is its template alone is that template's code
  let code := field (fieldsOf block) "tail"
  if (items (field (fieldsOf block) "stmts")).isEmpty && !code.isNull then return code
  return Json.mkObj
    [("s", "Expr"),
     ("f", Json.mkObj
       [("node", node), ("ty", ty), ("role", role),
        ("kind", Json.mkObj [("e", "ExprKind"), ("c", "block"), ("v", block)])])]

end

/-- One declaration with every use of a macro in it placed: its body and
its locals, written out, or why it is not placed. `failed` are the macros
whose template has no typed tree. -/
def placeDecl (env : Env) (failed : List String) (decl : Json) (fuel : Option Nat := none) : Json :=
  let t := tablesOf decl
  let df := fieldsOf decl
  let named := (items (field df "paths")).toList.map text
  let kind := written t (field df "kind")
  let f := fieldsOf (field kind "v")
  let isFn := variant? kind "DeclKind" == some "fn" || variant? kind "DeclKind" == some "logicFn"
  let body := if isFn then field f "body" else .null
  let locals := if isFn then items (field f "locals") else #[]
  let same := Json.mkObj [("body", body), ("locals", Json.arr locals)]
  let refused (why : String) := Json.mkObj [("refused", why)]
  if named.any failed.contains then refused "a use of a macro whose template has no tree"
  else if !named.any (fun p => (env.macros.lookup p).isSome) then same
  else if !isFn then refused "a macro used outside the body of a function"
  else if body.isNull then same
  else
    match (walk env body).run { locals, fuel } with
    | .ok (body, s) => Json.mkObj [("body", body), ("locals", Json.arr s.locals)]
    | .error why => refused why

/-- A case: `decls`, the declarations of a program as type checking leaves
them, and `macros`, each macro's path with its typed template or `null`. -/
def placeCase (c : Json) : Except String Json := do
  let name ← c.getObjValAs? String "name"
  let macros ← (← c.getObjVal? "macros").getArr?
  let mut found := []
  let mut failed := []
  for m in macros do
    let path ← m.getObjValAs? String "path"
    let tree := field m "tree"
    if tree.isNull then failed := path :: failed
    else
      let t := tablesOf tree
      let whole := withFields tree
        [("path", written t (field (fieldsOf tree) "path")),
         ("kind", written t (field (fieldsOf tree) "kind"))]
      found := (path, whole) :: found
  let decls ← (← c.getObjVal? "decls").getArr?
  let limit := (field c "fuel").getNat?.toOption
  let out := decls.map fun d => placeDecl { macros := found } failed d limit
  return Json.mkObj [("name", name), ("decls", Json.arr out)]

def placeAll (input : Json) : Except String Json := do
  let cases ← (← input.getObjVal? "cases").getArr?
  return Json.mkObj [("cases", Json.arr (← cases.mapM placeCase))]

end Reference.Place

namespace Reference.Place

/-- Each checked list carries its element type even when it produced no
entries. Values retain their origin and binding information in α. -/
def placeElements {α : Type} (elem count : Nat)
    (pieces : List (Nat × List α)) : Option (List α) := do
  guard (pieces.all fun p => p.1 == elem)
  let values := pieces.flatMap Prod.snd
  guard (values.length == count)
  return values

theorem placedLength {α : Type} {t n : Nat} {pieces : List (Nat × List α)} {xs : List α}
    (h : placeElements t n pieces = some xs) : xs.length = n := by
  unfold placeElements at h
  simp [guard, bind, Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all
  subst xs
  simp_all

end Reference.Place

namespace Reference.Place

/-- Stored element fragments can be heterogeneous. At an array use,
check every stored type, including later entries of a single quote. -/
def arrayFromFragments {α : Type} (elem count : Nat)
    (pieces : List (List (Nat × α))) : Option (List α) :=
  placeElements elem count ((pieces.flatten).map fun (t, x) => (t, [x]))

theorem placedFragmentLength {α : Type} {t n : Nat}
    {pieces : List (List (Nat × α))} {xs : List α}
    (h : arrayFromFragments t n pieces = some xs) : xs.length = n :=
  placedLength h

end Reference.Place

namespace Reference.Place

/-- A tuple has no common element type. Its type and value are projected
from the same sequence after substitution. -/
def tupleFromFragments {α : Type} (pieces : List (List (Nat × α))) : List Nat × List α :=
  pieces.flatten.unzip

theorem tupleArity {α : Type} (pieces : List (List (Nat × α))) :
    (tupleFromFragments pieces).1.length = (tupleFromFragments pieces).2.length := by
  simp only [tupleFromFragments, List.unzip_eq_map, List.length_map]

/-- A quoted place uses the binding of the variable and the opened field
index. Distinct variables may select the same field. At a control-flow
join a move down either path excludes a later unconditional move. -/
abbrev QuotePlace := Nat × Nat

def moveOpaque (seen : List QuotePlace) (place : QuotePlace) (copy : Bool) :
    Option (List QuotePlace) :=
  if copy then some seen else if seen.contains place then none else some (place :: seen)

theorem noSecondMove (seen : List QuotePlace) (place : QuotePlace) :
    (moveOpaque seen place false >>= fun next => moveOpaque next place false) = none := by
  simp [moveOpaque]

end Reference.Place
