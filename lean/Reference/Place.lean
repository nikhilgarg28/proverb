/-
The reference for placing what a macro yields at its uses (RFC 0016,
`macro.use.expansion`): the model of `compiler/crates/typed/src/place.rs`.

Type checking types each template of a macro once, and what follows has it
as the body of a function whose parameters stand for what its splices
place; it types a use as a call. A macro yields a tree of its templates,
down to the arguments of the use and the values its code computed: known
beforehand where the macro's body is one template whose splices name
parameters, and otherwise the result of running its code, which this
reference is given. Placement turns a use into that tree's code. Each
template in it is a copy of the typed body in which

- each type parameter of the macro is the use's type argument,
- each bound of the macro is met as the use met it,
- each local of the template is a fresh local of the user,
- each syntax node is the node of the use, and
- each read of a parameter is the code placed there: another template of
  the tree, a value as its literal, or an argument of the use, which may
  bind locals of its own: every copy of an argument after the first binds
  fresh ones.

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

/-- What a splice or filler of a template places, its code in the user's
terms: code, a value placed as its literal, or what the macro's code
chose for a filler (`macro.template.fill`): several, one after another,
or one body with what its own parts place. -/
inductive Part where
  | code (j : Json)
  | lit (j : Json)
  | seq (items : List Part)
  | body (path : String) (parts : List Part)
  deriving Inhabited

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
  /-- what the macro's code chose for each filler of the template or
  filler body being copied, by its part -/
  fills : List (Nat × Part) := []
  /-- the macro's type parameters, each with the use's type argument -/
  types : List (String × Json) := []
  /-- what meets each bound of the macro at the use -/
  impls : List (String × Json × Json) := []
  /-- the node of the use -/
  node : Option Json := none

/-- A macro (`macro.fn`). -/
structure Macro where
  /-- each template, by its path, as a function whose parameters stand
  for what its splices place, written out -/
  templates : List (String × Json)
  /-- for each template, by its path, how many fillers are its own -/
  fills : List (String × Nat) := []
  /-- for each parameter, whether it is code; the others take constant
  arguments -/
  code : Array Bool
  /-- what the macro yields, where no code need run to know it -/
  fixed : Option Json
  /-- what running the macro's code yielded, for each list of constant
  arguments it was run with. Running is not this reference's: the
  evaluator has its own (`Proverb.CoreSpec.TreeRun`). -/
  runs : List (Json × Json)
  /-- a function that builds code, not a macro: it has no uses, and its
  templates are placed where a macro's code that calls it yields them -/
  helper : Bool := false
  /-- each type a function that builds code names with its own type
  parameters, by its shape's path, as a declaration with those type
  parameters whose `ret` is the type, written out -/
  shapes : List (String × Json) := []

structure Env where
  /-- each macro, by its path -/
  macros : List (String × Macro)

/-- A use being placed, in the user's terms. -/
structure Use where
  m : Macro
  callee : Json
  args : Array Json
  needs : Array Json
  node : Json
  role : Json

structure St where
  /-- the user's locals, and after them the ones placement adds -/
  locals : Array Json
  /-- the templates being placed, outermost first -/
  opened : List String := []
  /-- how many times each argument of the use being placed has been
  placed -/
  times : List (Nat × Nat) := []
  cur : Copy := {}

abbrev M := StateT St (Except String)

def localRef (n : Nat) : Json := Json.mkObj [("n", "LocalId"), ("v", n)]

/-- The locals a piece of code binds: every local it names that is not a
read of one (`ExprKind::Local`, `ExprKind::Final`). -/
partial def binders (j : Json) : List Nat :=
  match variant? j "ExprKind" with
  | some "local" | some "final" => []
  | _ =>
    match idOf? j "LocalId" with
    | some l => [l]
    | none =>
      match j with
      | .arr xs => xs.toList.flatMap binders
      | .obj _ => (parts j).flatMap fun (_, v) => binders v
      | _ => []

/-- The parameter `param` stands for `code` in the copy. -/
def bindArgument (param : Json) (code : Json) : M Unit := do
  let some l := idOf? param "LocalId" | return
  modify fun s => { s with cur := { s.cur with
    arguments := (l, code) :: s.cur.arguments
    placed := s.cur.placed.filter (·.1 != l) } }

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
  let c := (← get).cur
  let f := fieldsOf j
  let kind := field f "kind"
  match variant? kind "ExprKind" with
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
  | some "fill" =>
    let kf := fieldsOf kind
    let some part := (field kf "part").getNat?.toOption | throw "a filler with no part"
    let some filled := c.fills.lookup part | throw "a filler the macro's code did not fill"
    return ← fill env j filled (items (field kf "bodies"))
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
    match (env.macros.lookup (pathOf (field (fieldsOf callee) "item"))).filter (!·.helper) with
    | some m => return ← placeUse env { m, callee, args, needs, node, role := field f "role" }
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
  let out ← walk env argument
  modify fun s => { s with cur := outer }
  return out

/-- The code a use of a macro stands for (`macro.use.expansion`): what
the macro yields, placed. -/
partial def placeUse (env : Env) (u : Use) : M Json := do
  if u.m.code.size != u.args.size then throw "a use with a different number of arguments"
  let yielded ← match u.m.fixed with
    | some y => pure y
    | none =>
      let mut constants := #[]
      for (arg, code) in u.args.zip u.m.code do
        if code then continue
        let kind := field (fieldsOf arg) "kind"
        if variant? kind "ExprKind" != some "lit" then
          throw "a constant argument that is not a literal"
        constants := constants.push (field kind "v")
      match u.m.runs.lookup (Json.arr constants) with
      | some y => pure y
      | none => throw "a macro whose code was not run"
  let outer := (← get).times
  modify fun s => { s with times := [] }
  let code ← made env u yielded
  modify fun s => { s with times := outer }
  return code

/-- The code of what a macro yielded, at the use `u`: an argument is the
user's code, a template is placed with the code of its parts. -/
partial def made (env : Env) (u : Use) (y : Json) : M Json := do
  match variant? y "Made" with
  | some "argument" =>
    let some i := (field y "v").getNat?.toOption
      | throw "a macro that yields an argument the use does not give"
    let some argument := u.args[i]?
      | throw "a macro that yields an argument the use does not give"
    let times := ((← get).times.lookup i).getD 0 + 1
    modify fun s => { s with times := (i, times) :: s.times }
    argumentCode env (times > 1) argument
  | some "template" =>
    let f := fieldsOf y
    let path := text (field f "template")
    -- the macro's own template, or one of a function that builds code
    -- which the macro's code called
    let owner : Option (Bool × Macro) := match u.m.templates.lookup path with
      | some _ => some (false, u.m)
      | none =>
        let ownerPath := match path.splitOn "::template#" with
          | o :: _ => o
          | [] => path
        ((env.macros.lookup ownerPath).filter (·.helper)).map (true, ·)
    let some (helper, m) := owner | throw "a macro that yields a template it does not have"
    let some t := m.templates.lookup path
      | throw "a macro that yields a template it does not have"
    -- the type each type parameter of a function that builds code has,
    -- as the run recorded it
    let recorded ← (items (field f "types")).mapM (placedType env u)
    let parts ← partsOf env u (items (field f "parts"))
    place env t ((m.fills.lookup path).getD 0) helper u parts recorded
  | some "body" | some "seq" =>
    throw "a macro that yields what a filler places where code is expected"
  | some "typeArgument" | some "type" => throw "a macro that yields a type where code is expected"
  | _ => throw "a macro that yields a value where code is expected"

/-- A type the macro's code recorded, at the use `u`: a type argument of
the use, or a shape of a function that builds code with the type each of
its owner's type parameters has. -/
partial def placedType (env : Env) (u : Use) (y : Json) : M Json := do
  match variant? y "Made" with
  | some "typeArgument" =>
    let some i := (field y "v").getNat?.toOption
      | throw "a macro that names a type argument the use does not give"
    let some ty := (items (field (fieldsOf u.callee) "types"))[i]?
      | throw "a macro that names a type argument the use does not give"
    return ty
  | some "type" =>
    let f := fieldsOf y
    let shape := text (field f "shape")
    let ownerPath := match shape.splitOn "::type#" with
      | o :: _ => o
      | [] => shape
    let owner := if (u.m.shapes.lookup shape).isSome then some u.m else env.macros.lookup ownerPath
    let some decl := owner.bind (·.shapes.lookup shape)
      | throw "a macro that names a type it does not have"
    let kind := field (fieldsOf decl) "kind"
    let df := fieldsOf (field kind "v")
    let typeParams := items (field df "type_params")
    let parts := items (field f "parts")
    if typeParams.size != parts.size then throw "a type given a different number of parts"
    let given ← parts.mapM (placedType env u)
    let outer := (← get).cur
    modify fun s => { s with cur := {
      template := true
      node := some u.node
      types := (typeParams.zip given).toList.map fun (p, t) => (text (field (fieldsOf p) "name"), t) } }
    let ty ← walk env (field df "ret")
    modify fun s => { s with cur := outer }
    return ty
  | _ => throw "a macro that passes code where a template takes a type"

/-- What each part of a template or filler body places. -/
partial def partsOf (env : Env) (u : Use) (ps : Array Json) : M (List Part) :=
  ps.toList.mapM fun p =>
    match variant? p "Made" with
    | some "lit" => pure (.lit (field p "v"))
    | some "body" | some "seq" => filled env u p
    | _ => return .code (← made env u p)

/-- What the macro's code chose for a filler. -/
partial def filled (env : Env) (u : Use) (y : Json) : M Part := do
  match variant? y "Made" with
  | some "seq" => return .seq (← (items (field y "v")).toList.mapM (filled env u))
  | some "body" =>
    let f := fieldsOf y
    return .body (text (field f "body")) (← partsOf env u (items (field f "parts")))
  | _ => throw "a filler that places code that is not one of its bodies"

/-- Give each parameter its part, and each filler after them its own. -/
partial def bindParts (env : Env) (params : Array Json) (parts : List Part) : M Unit := do
  let mut fills := []
  let mut i := 0
  for part in parts do
    match params[i]?, part with
    | none, .seq _ | none, .body .. => fills := (i, part) :: fills
    | some p, .code code => bindArgument (field (fieldsOf p) "local") code
    | some p, .lit l =>
      -- a value is placed as its literal, of the type the template has there
      let ty ← walk env (field (fieldsOf p) "ty")
      let node := (← get).cur.node.getD .null
      bindArgument (field (fieldsOf p) "local") (Json.mkObj
        [("s", "Expr"),
         ("f", Json.mkObj
           [("node", node), ("ty", ty),
            ("role", Json.mkObj [("e", "Role"), ("c", "runtime")]),
            ("kind", Json.mkObj [("e", "ExprKind"), ("c", "lit"), ("v", l)])])])
    | _, _ => throw "a part that does not fit where it is placed"
    i := i + 1
  modify fun s => { s with cur := { s.cur with fills } }

/-- A filler of the template being copied, as the bodies chosen for it: a
body is its code with what its parts place, and each copy of it binds
locals of its own; several are one statement each. -/
partial def fill (env : Env) (e : Json) (chosen : Part) (bodies : Array Json) : M Json := do
  match chosen with
  | .seq items =>
    let mut stmts := #[]
    for item in items do
      stmts := stmts.push (Json.mkObj [("e", "Stmt"), ("c", "expr"), ("v", ← fill env e item bodies)])
    let f := fieldsOf e
    let node ← walk env (field f "node")
    let ty ← walk env (field f "ty")
    let block := Json.mkObj
      [("s", "Block"),
       ("f", Json.mkObj [("node", node), ("ty", ty), ("stmts", Json.arr stmts), ("tail", .null)])]
    return Json.mkObj
      [("s", "Expr"),
       ("f", Json.mkObj
         [("node", node), ("ty", ty), ("role", field f "role"),
          ("kind", Json.mkObj [("e", "ExprKind"), ("c", "block"), ("v", block)])])]
  | .body path parts =>
    let some body := bodies.find? (fun b => text (field (fieldsOf b) "path") == path)
      | throw "a filler given a body it does not have"
    let bf := fieldsOf body
    let params := items (field bf "params")
    let own := ((field bf "fills").getNat?.toOption).getD 0
    if params.size + own != parts.length then
      throw "a filler body given a different number of parts"
    -- the locals the body binds are its own in each copy
    let outer := (← get).cur
    bindParts env params parts
    let code ← walk env (field bf "code")
    modify fun s => { s with cur := { s.cur with locals := outer.locals, fills := outer.fills } }
    return code
  | _ => throw "a filler that places code that is not one of its bodies"

/-- The template `m` in place of a use of its macro, with what each of
its splices places: code, or a value placed as its literal. -/
partial def place (env : Env) (m : Json) (own : Nat) (helper : Bool) (u : Use) (parts : List Part)
    (recorded : Array Json) : M Json := do
  let mf := fieldsOf m
  let name := pathOf (field mf "path")
  if (← get).opened.contains name then throw "a macro whose template uses the macro itself"
  let kind := field mf "kind"
  unless variant? kind "DeclKind" == some "fn" || variant? kind "DeclKind" == some "logicFn" do
    throw "a template that is not code"
  let f := fieldsOf (field kind "v")
  let body := field f "body"
  if body.isNull then throw "a template with no code"
  let cf := fieldsOf u.callee
  if !(items (field f "generic")).isEmpty || !(items (field cf "logical")).isEmpty then
    throw "a macro with logical parameters"
  if !(items (field f "needs")).isEmpty || !(items (field f "gives")).isEmpty || !u.needs.isEmpty then
    throw "a macro with `needs` or `gives`"
  let params := items (field f "params")
  let typeParams := items (field f "type_params")
  if helper && typeParams.any (fun p => !(items (field (fieldsOf p) "bounds")).isEmpty) then
    throw "a template of a function that builds code whose type parameters have bounds"
  -- a template of a function that builds code has the types the run
  -- recorded; the macro's own, the use's
  let given := if helper then recorded else items (field cf "types")
  if params.size + own != parts.length || typeParams.size != given.size then
    throw "a use with a different number of arguments"
  let bounds := typeParams.flatMap fun p =>
    (items (field (fieldsOf p) "bounds")).map fun b => (text (field (fieldsOf p) "name"), b)
  let met := if helper then #[] else items (field cf "impls")
  if !(items (field f "wheres")).isEmpty || bounds.size != met.size then
    throw "a macro with a `where` clause"
  let outer := (← get).cur
  let copy : Copy := {
    template := true
    declared := items (field f "locals")
    node := some u.node
    types := (typeParams.zip given).toList.map fun (p, t) => (text (field (fieldsOf p) "name"), t)
    impls := (bounds.zip met).toList.map fun ((p, b), i) => (p, b, i) }
  modify fun s => { s with cur := copy }
  bindParts env params parts
  modify fun s => { s with opened := name :: s.opened }
  let block ← walk env body
  -- a body that is its template alone is that template's code
  let code := field (fieldsOf block) "tail"
  if (items (field (fieldsOf block) "stmts")).isEmpty && !code.isNull then
    modify fun s => { s with cur := outer, opened := s.opened.drop 1 }
    return code
  let ty ← walk env (field f "ret")
  modify fun s => { s with cur := outer, opened := s.opened.drop 1 }
  return Json.mkObj
    [("s", "Expr"),
     ("f", Json.mkObj
       [("node", u.node), ("ty", ty), ("role", u.role),
        ("kind", Json.mkObj [("e", "ExprKind"), ("c", "block"), ("v", block)])])]

end

/-- One declaration with every use of a macro in it placed: its body and
its locals, written out, or why it is not placed. `failed` are the macros
whose template has no typed tree. -/
def placeDecl (env : Env) (failed : List String) (decl : Json) : Json :=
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
  else if !named.any (fun p => ((env.macros.lookup p).filter (!·.helper)).isSome) then same
  else if !isFn then refused "a macro used outside the body of a function"
  else if body.isNull then same
  else
    match (walk env body).run { locals } with
    | .ok (body, s) => Json.mkObj [("body", body), ("locals", Json.arr s.locals)]
    | .error why => refused why

/-- A case: `decls`, the declarations of a program as type checking leaves
them, and `macros`, each macro's path with its typed trees or `null`, and
with what each run of its code yielded. -/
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
      let mf := fieldsOf tree
      let templates := (items (field mf "templates")).toList.map fun tree =>
        let t := tablesOf tree
        let own := written t (field (fieldsOf tree) "path")
        (pathOf own, withFields tree [("path", own), ("kind", written t (field (fieldsOf tree) "kind"))])
      let counts := (items (field mf "fills")).toList.map fun n => (n.getNat?.toOption).getD 0
      let fixed := field mf "fixed"
      let runs := (items (field m "runs")).toList.map fun r => (field r "constants", field r "made")
      let info : Macro := {
        templates
        fills := templates.map (·.1) |>.zip counts
        code := (items (field mf "code")).map (· == Json.bool true)
        fixed := if fixed.isNull then none else some fixed
        runs := runs.filter (!·.2.isNull)
        helper := field mf "helper" == Json.bool true
        shapes := (items (field mf "shapes")).toList.map fun tree =>
          let t := tablesOf tree
          let own := written t (field (fieldsOf tree) "path")
          (pathOf own, withFields tree [("path", own), ("kind", written t (field (fieldsOf tree) "kind"))]) }
      found := (path, info) :: found
  let decls ← (← c.getObjVal? "decls").getArr?
  return Json.mkObj
    [("name", name), ("decls", Json.arr (decls.map (placeDecl { macros := found } failed)))]

def placeAll (input : Json) : Except String Json := do
  let cases ← (← input.getObjVal? "cases").getArr?
  return Json.mkObj [("cases", Json.arr (← cases.mapM placeCase))]

end Reference.Place
