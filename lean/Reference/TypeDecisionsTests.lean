import ReferenceMain

/-!
Independent reference regressions for the frontend slice of RFC 0005.
Run after `lake build reference` with:
  lake env lean Reference/TypeDecisionsTests.lean

Trees below are constructed directly from the documented CST vocabulary;
no Rust type checker produces the expected verdicts. These are type-stage
checks, not proof, ownership, comparison-result, or backend executions.
-/
namespace Reference.TypeDecisionsTests

open Lean Reference Reference.Types

inductive Tree where
  | token (kind text : String)
  | node (kind : String) (children : List Tree)
  deriving Inhabited

structure Flat where
  text : String := ""
  elems : Array Elem := #[]

partial def flatten : Tree → StateM Flat Unit
  | .token kind text => do
    let st ← get
    let start := st.text.toUTF8.size
    let elem : Elem := { kind := kind, token := true, start := start, stop := start + text.toUTF8.size, next := st.elems.size + 1 }
    set ({ text := st.text ++ text ++ " ", elems := st.elems.push elem } : Flat)
  | .node kind children => do
    let st ← get
    let index := st.elems.size
    let start := st.text.toUTF8.size
    modify fun s => { s with elems := s.elems.push { kind, token := false, start, stop := start, next := index + 1 } }
    for child in children do flatten child
    modify fun s => { s with elems := s.elems.set! index { kind, token := false, start, stop := s.text.toUTF8.size, next := s.elems.size } }

def tok := Tree.token
def node := Tree.node
def ty (name : String) : Tree := node "PathType" [node "PathSeg" [tok "Ident" name]]
def path (name : String) : Tree := node "PathExpr" [node "PathSeg" [tok "Ident" name]]
def lit (text : String) : Tree := node "Lit" [tok "Int" text]
def neg (e : Tree) : Tree := node "PrefixExpr" [tok "Minus" "-", e]
def stmt (e : Tree) (semi : Bool := false) : Tree :=
  node "ExprStmt" ([e] ++ if semi then [tok "Semi" ";"] else [])
def block (stmts : List Tree) : Tree := node "Block" ([tok "LBrace" "{"] ++ stmts ++ [tok "RBrace" "}"])
def fnTree (result : Option Tree) (stmts : List Tree) : Tree :=
  node "FnItem" ([tok "Fn" "fn", tok "Ident" "test", node "Params" []] ++
    (result.toList.map fun t => node "Ret" [t]) ++ [block stmts])
def letTree (name : String) (e : Tree) (ann : Option Tree := none) : Tree :=
  node "LetStmt" ([node "IdentPat" [tok "Ident" name]] ++ ann.toList ++ [e, tok "Semi" ";"])

def sourceFile (items : List Tree) : TFile := Id.run do
  let (_, flat) := (flatten (node "File" items)).run {}
  let bytes := flat.text.toUTF8
  let f : SFile := { path := "main.prvb", bytes, elems := flat.elems, lines := lineStarts bytes }
  let mut names : Std.HashMap Nat RDef := {}
  let mut declarations : Std.HashMap String String := {}
  let mut bindings : Std.HashMap String Nat := {}
  for n in f.nodes 0 do
    if ["StructItem", "TraitItem", "FnItem"].contains (f.kind n) then
      if let some ident := f.child n "Ident" then
        declarations := declarations.insert (f.text ident) s!"app/main.prvb#{n}"
  for n in [:f.elems.size] do
    if f.kind n == "IdentPat" then
      if let some ident := f.child n "Ident" then
        bindings := bindings.insert (f.text ident) ident
  for n in [:f.elems.size] do
    if f.kind n != "Ident" then continue
    let name := f.text n
    if intNames.contains name || ["bool", "char", "f32", "f64"].contains name then
      names := names.insert n (.builtin "prim" name)
    else if name == "Nat" then names := names.insert n (.builtin "logical" name)
    else if let some key := declarations[name]? then names := names.insert n (.item key)
    else if let some binding := bindings[name]? then names := names.insert n (.loc binding "binding")
  -- The resolver leaves a primitive's associated function for type-directed lookup.
  for n in [:f.elems.size] do
    if f.kind n != "PathExpr" then continue
    let (path, _) := segments f n
    if path.size == 2 then
      if let some (.builtin "prim" _) := names[path[0]!]?
        then names := names.insert path[1]! .member
  return { pkg := "app", path := "main.prvb", standard := false, src := f, names }

def check (label : String) (items : List Tree) (expected : List String)
    (pointerBits : Nat := 64) : IO Unit := do
  let (files, unavailable) := checkAll #[sourceFile items] false pointerBits
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  if !unavailable.isEmpty || files.any (fun f => !f.skipped.isEmpty) then
    throw (IO.userError s!"{label}: unexpectedly unsupported")
  if errors != expected then
    throw (IO.userError s!"{label}: expected {expected}, got {errors}")

def checkExpr (label result : String) (e : Tree) (expected : List String)
    (pointerBits : Nat := 64) : IO Unit :=
  check label [fnTree (some (ty result)) [stmt e]] expected pointerBits

def evalBody (b : B α) : α :=
  ((b { w := build #[], fi := 0, sig := default, sc := default }).run {}).1

def evalWorld (w : World) (b : B α) : α :=
  ((b { w, fi := 0, sig := default, sc := default }).run {}).1

def named (f : TFile) (name : String) (d : RDef) : TFile := Id.run do
  let mut names := f.names
  for n in [:f.src.elems.size] do
    if f.src.kind n == "Ident" && f.src.text n == name then names := names.insert n d
  return { f with names }

def comparisonWorld (item actual written : String) (standard : Bool := true) : World × String := Id.run do
  let marker := node "Attr" [tok "Text" ("#[attr(Lang { item: \"" ++ item ++ "\" })]")]
  let raw := sourceFile [node "TraitItem" [marker, tok "Trait" "trait", tok "Ident" actual]]
  let iface : TFile := { raw with pkg := if standard then "std" else "counterfeit", path := "cmp/cmp.prvb", standard }
  let ifaceKey := keyOf iface (iface.src.nodes 0)[0]!
  let app := sourceFile [node "StructItem" [tok "Ident" "Sample"],
    node "ImplItem" [ty written, tok "For" "for", ty "Sample", node "ItemList" []]]
  return (build #[iface, named app written (.item ifaceKey)], keyOf app (app.src.nodes 0)[0]!)

def integerMethods : Tree := node "ImplItem" [ty "u8", node "ItemList"
  [node "FnItem" [tok "Ident" "rotate_left", node "Params"
    [node "SelfParam" [tok "SelfLower" "self"], node "Param" [tok "Ident" "n", ty "u32"]],
    node "Ret" [ty "u8"]],
   node "FnItem" [tok "Ident" "count_ones", node "Params" [node "SelfParam" [tok "SelfLower" "self"]],
    node "Ret" [ty "u32"]],
   node "FnItem" [tok "Ident" "overflowing_shl", node "Params"
    [node "SelfParam" [tok "SelfLower" "self"], node "Param" [tok "Ident" "n", ty "u32"]],
    node "Ret" [node "TupleType" [ty "u8", ty "bool"]]],
   node "FnItem" [tok "Ident" "borrow", node "Params"
    [node "SelfParam" [tok "SelfLower" "self"], node "Param" [tok "Ident" "n", node "RefType" [tok "Amp" "&", ty "u32"]]],
    node "Ret" [ty "u8"]],
   node "FnItem" [tok "Ident" "mutate", node "Params"
    [node "SelfParam" [tok "Amp" "&", tok "Mut" "mut", tok "SelfLower" "self"]],
    node "Ret" [ty "u8"]],
   node "FnItem" [tok "Ident" "from_le_bytes", node "Params"
    [node "Param" [tok "Ident" "bytes", node "ArrayType" [ty "u8", lit "1"]]],
    node "Ret" [ty "u8"]]]]

def method (name : String) (args : List Tree) : Tree :=
  node "MethodCall" [lit "1u8", tok "Ident" name, node "Args" args]

def checkMethod (label name result : String) (args : List Tree) (expected : List String) : IO Unit :=
  check label [integerMethods, fnTree (some (ty result)) [stmt (method name args)]] expected

def assertThat (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

def field (name : String) (t : Tree) : Tree := node "Field" [tok "Ident" name, t]
def init (name : String) (e : Tree) : Tree := node "FieldInit" [tok "Ident" name, e]
def sampleStruct : Tree := node "StructItem"
  [tok "Ident" "Sample", node "FieldList"
    [field "value" (ty "u32"), field "witness" (ty "Nat"), field "proof" (node "ProofType" [])]]
def sample (fields : List Tree) : Tree := node "StructExpr" (path "Sample" :: fields)
def completeFields : List Tree := [init "value" (lit "1u32"), init "witness" (lit "0"), init "proof" (node "Hole" [])]
def checkFields (label : String) (fields : List Tree) (expected : List String) : IO Unit :=
  check label [sampleStruct, fnTree (some (ty "Sample")) [stmt (sample fields)]] expected

def fieldPat (name : String) : Tree := node "FieldPat" [tok "Ident" name, node "WildPat" []]
def checkPattern (label : String) (fields : List Tree) (expected : List String) : IO Unit :=
  let pat := node "StructPat" ([tok "Ident" "Sample", tok "LBrace" "{"] ++ fields ++ [tok "RBrace" "}"])
  check label [sampleStruct, fnTree none [node "LetStmt" [pat, sample completeFields]]] expected

/-- RFC 0004's parser exposes `#[derive(..)]` as Bounds/Bound, including
the attribute tokens. The class reader must keep using resolved class
identity on that shape; no separate DeriveAttr node is introduced. -/
def deriveBounds (name : String) : Tree := node "Bounds"
  [tok "Hash" "#", tok "LBracket" "[", tok "Ident" "derive", tok "LParen" "(",
   node "Bound" [ty name], tok "RParen" ")", tok "RBracket" "]"]

/-- An unrelated implementation with a where clause is outside this
query's encoding. It must not hide a call justified by an exact bound. -/
def checkDeclaredEvidence : IO Unit := do
  let file := sourceFile [
    node "TraitItem" [tok "Trait" "trait", tok "Ident" "Same"],
    node "ImplItem" [ty "Same", tok "For" "for", ty "Sample",
      node "WhereClause" [], node "ItemList" []],
    node "FnItem" [tok "Ident" "useBound"]]
  let key := keyOf file (file.src.nodes 0)[0]!
  let w := {build #[named file "Same" (.item key)] with invalidAssociated := some []}
  let t : Generic := {decl := 0, name := "T", kind := .type}
  let sc : TyScope := {file := 0, generics := #[t, {t with name := "U"}], selfTy := none}
  let bound : TraitApplication := {key, receiver := .param 0}
  let callee := { (default : FnSig) with
    file := 0, node := (file.src.nodes 0)[2]!, generics := #[t], bounds := #[bound] }
  let query := fun (sig : FnSig) (arg : Ty) =>
    Queries.callRequirements w sc #[bound] sig #[arg]
  assertThat "the declared bound establishes this call" ((query callee (.param 0)).toOption == some none)
  assertThat "the bound on T cannot establish a call on U" ((query callee (.param 1)).toOption != some none)
  let copying := {callee with generics := #[{t with copyClass := true}]}
  assertThat "a trait bound does not waive Copy"
    ((query copying (.param 0)).toOption == some (some (.copy 0)))

  let w := {w with lang := w.lang.insert "logic.partial_equiv" key}
  let test := fun (sig : FnSig) (arg : Ty) =>
    let caller := {callee with traitContext := some bound}
    evalWorld w (relationEvidence w (Founded.tables w) caller {sig with traitOwner := some key} #[arg])
  assertThat "an exact relation dictionary suffices" (test callee (.param 0) == some true)
  assertThat "a relation belongs to its receiver" (test callee (.param 1) == some false)
  assertThat "a relation does not waive a second bound"
    (test {callee with bounds := #[bound, bound]} (.param 0) == none)
  assertThat "a relation does not waive Copy" (test copying (.param 0) == none)

  let runtime := {w with lang := w.lang.insert "cmp.partial_eq" key}
  let explicit := fun (arg : Ty) => evalWorld runtime
    (relationEvidence runtime (Founded.tables runtime) callee {callee with traitOwner := some key} #[arg])
  assertThat "explicit equality on a scalar" (explicit .bool == some true)
  assertThat "no implicit equality on a function" (explicit (.fnPtr [] .bool false) == some false)

/-- Exercise the source declaration entry point with numerals, names and
computed lengths. The resolver token is shared across both dimensions. -/
-- spec: types.arg.const const.eval gen.impl.const
def checkWrittenCounts : IO Unit := do
  let array (t n : Tree) := node "ArrayType" [t, tok "Semi" ";", n]
  let bin (a : Tree) (op : String) (b : Tree) := node "BinExpr" [a, tok "Op" op, b]
  let u := ty "u16"
  let param := node "Generics" [node "ConstParam" [tok "Ident" "N", ty "usize"]]
  let decl := node "ConstItem" [tok "Ident" "LIMIT", ty "usize", tok "Eq" "=", lit "3"]
  for (t, expected) in [(array u (path "N"), []), (array u (block [stmt (path "N")]), []),
      (array u (lit "4"), [0]), (array u (bin (path "LIMIT") "+" (lit "1")), [0]),
      (array (array u (path "N")) (path "N"), [0]), (array (array u (lit "0")) (path "N"), [0])] do
    let h := node "ImplItem" [param, t, node "ItemList" []]
    let f := sourceFile [decl,h]
    let items := f.src.nodes 0
    let head := items[1]!
    let paramName := (genericsIn f.src head)[0]!.decl
    let f := named (named f "LIMIT" (.item (keyOf f items[0]!))) "N" (.loc paramName "generic")
    let w := build #[f]
    let arraySite := (f.src.child head "ArrayType").get!
    assertThat "const head declaration diagnostic"
      ((constHeadErrors w).toList == expected.map (fun _ => (0, arraySite)))
  for (count, code) in [(bin (path "N") "+" (lit "1"), "P0294"),
      (bin (lit "1") "/" (lit "0"), "P0207"), (bin (lit "1") "<<" (lit "200"), "P0207")] do
    let f := sourceFile [node "TraitItem" [tok "Ident" "Tag", node "ItemList" []],
      node "ImplItem" [param, ty "Tag", tok "For" "for", array u count, node "ItemList" []]]
    let impl := (f.src.nodes 0)[1]!
    let paramName := (genericsIn f.src impl)[0]!.decl
    let (reports, gaps) := checkAll #[named f "N" (.loc paramName "generic")] false 64
    assertThat "invalid array length reaches the type stage"
      (gaps.isEmpty && reports[0]!.skipped.isEmpty && reports[0]!.errors.map Prod.fst == #[code])
  let source := sourceFile [bin (lit "1") "<<" (lit "200"), bin (lit "0") "<<" (lit "200"),
    bin (lit "1") "/" (lit "0")]
  let w := build #[source]
  let ns := source.src.nodes 0
  assertThat "nonfitting left shift" (countValue w 0 ns[0]! matches .error (some "P0207"))
  assertThat "zero shifted by a large count" (countValue w 0 ns[1]! matches .ok 0)
  assertThat "division by zero" (countValue w 0 ns[2]! matches .error (some "P0207"))

def checkStructuralHeads : IO Unit := do
  let trait := node "TraitItem" [tok "Ident" "Model",
    node "ItemList" [node "TypeItem" [tok "Ident" "M"]]]
  let data := node "StructItem" [tok "Ident" "Row"]
  let replacement := node "ImplItem" [ty "Model", tok "For" "for", ty "Row", node "ItemList" []]
  for custom in [false, true] do
    let f := sourceFile ([trait, data] ++ if custom then [replacement] else [])
    let model := keyOf f (f.src.nodes 0)[0]!
    let row := Ty.adt (keyOf f (f.src.nodes 0)[1]!) []
    let w := build #[f]
    let w := {w with lang := w.lang.insert "model" model}
    let head := headPattern w (.assoc model "M" [row])
    assertThat "only a structural projection is rigid" (head.isSome == !custom)
    assertThat "an unrelated projection stays abstract" (headPattern w (.assoc model "Other" [row])).isNone
    for gives in [false, true] do
      let pointer := fun t => Ty.fnPtr [.entry t gives] (.int "u32") false
      assertThat "a contract entry in a head obeys the structural model exception"
        (Founded.headNamesAssociated w (pointer (.assoc model "M" [row])) == custom)
      assertThat "an ordinary projection in a contract entry is forbidden in a head"
        (Founded.headNamesAssociated w (pointer (.assoc model "Other" [row])))
    let binder := Ty.bound 0 0
    let slot := Ty.assoc "Source" "Item" [binder]
    let good := Ty.int "u32"
    let ordinary := Ty.assoc model "Other" [row]
    let candidates := fun t => [
      Ty.any [.hidden [] 0] (.tuple [binder, t]),
      .any [.hidden [.trait "Bound" [t]] 0] binder,
      .any [.hidden [.equal slot t] 0] binder,
      .any [.hiddenValue t] binder]
    assertThat "every written type in a trait-value head checks ordinary projections"
      ((candidates ordinary).all (Founded.headNamesAssociated w))
    assertThat "binder equality labels introduce no written projection"
      (!(candidates good).any (Founded.headNamesAssociated w))
    assertThat "the structural model exception applies in trait-value heads"
      ((candidates (.assoc model "M" [row])).all fun t => Founded.headNamesAssociated w t == custom)


def checkModelAtExit : IO Unit := do
  for exclusive in [true, false] do
    let mode := if exclusive then [tok "Mut" "mut"] else []
    let arg := node "Param" [tok "Ident" "x", node "RefType" ([tok "Amp" "&"] ++ mode ++ [ty "u32"])]
    let after := node "ModelExpr" [node "FinalExpr" [path "x"]]
    let prop := node "ProofType" [node "ParenExpr" [node "BinExpr" [after, tok "Eq" "===", lit "1u32"]]]
    let test := node "FnItem" [tok "Fn" "fn", tok "Ident" "test", node "Params" [arg],
      node "Gives" [node "ContractItem" [prop]], block []]
    let f := sourceFile [test]
    let some d := (List.range f.src.elems.size).find? (fun i => f.src.kind i == "Ident" && f.src.text i == "x")
      | throw (IO.userError "missing parameter")
    let (files, unavailable) := checkAll #[named f "x" (.loc d "param")] false
    let errors := files.toList.flatMap fun file => file.errors.toList.map Prod.fst
    let expected := if exclusive then [] else ["P0202"]
    assertThat s!"model at exit, exclusive={exclusive}, errors={errors}"
      (unavailable.isEmpty && files.all (fun file => file.skipped.isEmpty) && errors == expected)

/-- `final!(x)` in a proof the function returns, and inside another type. -/
def checkFinalInResult : IO Unit := do
  let arg := node "Param" [tok "Ident" "x", node "RefType" [tok "Amp" "&", tok "Mut" "mut", ty "u32"]]
  let proof := node "ProofType" [node "ParenExpr" [node "BinExpr"
    [node "FinalExpr" [path "x"], tok "Eq" "===", lit "1u32"]]]
  let part (t : Tree) := node "Param" [t]
  let alone := node "Ret" [proof]
  let withNames := node "Ret" [node "NamedRet"
    [node "Param" [tok "Ident" "old", ty "u32"], node "Param" [tok "Ident" "h", proof]]]
  let unnamed := node "Ret" [node "TupleType" [ty "u32", tok "Comma" ",", proof]]
  let nested := node "Ret" [node "NamedRet" [node "Param" [tok "Ident" "old", ty "u32"],
    part (node "TupleType" [ty "u32", tok "Comma" ",", proof])]]
  for (what, ret, expected) in [("alone", alone, []), ("named", withNames, []), ("unnamed", unnamed, []),
      ("nested", nested, ["P0202"])] do
    let test := node "FnItem" [tok "Fn" "fn", tok "Ident" "test", node "Params" [arg], ret]
    let f := sourceFile [test]
    let some d := (List.range f.src.elems.size).find? (fun i => f.src.kind i == "Ident" && f.src.text i == "x")
      | throw (IO.userError "missing parameter")
    let (files, _) := checkAll #[named f "x" (.loc d "param")] false
    let errors := (files.toList.flatMap fun file => file.errors.toList.map Prod.fst).filter (· == "P0202")
    assertThat s!"final in a result, {what}, errors={errors}" (errors == expected)

/-- Direct trait const slots participate in the same declaration check
as const slots nested inside ordinary type arguments. -/
-- spec: gen.impl.const
def checkTraitConstSlots : IO Unit := do
  let bind (name : String) := node "ConstParam" [tok "Ident" name, ty "usize"]
  let tr := node "TraitItem" [tok "Ident" "Tag", node "Generics" [bind "A", bind "B"], node "ItemList" []]
  for (a, b, bad) in [(lit "4", path "M", true), (path "N", path "N", true),
      (path "N", path "M", false)] do
    let traitPath := node "PathType" [node "PathSeg" [tok "Ident" "Tag", node "GenericArgs" [a,b]]]
    let f := sourceFile [tr, node "ImplItem" [node "Generics" [bind "N", bind "M"],
      traitPath, tok "For" "for", ty "u16", node "ItemList" []]]
    let impl := (f.src.nodes 0)[1]!
    let gs := genericsIn f.src impl
    let w := build #[named (named f "N" (.loc gs[0]!.decl "generic")) "M" (.loc gs[1]!.decl "generic")]
    let traitSite := (f.src.child impl "PathType").get!
    assertThat "all written trait const arguments share the impl's parameter history"
      ((constHeadErrors w).toList == (if bad then [(0,traitSite)] else []))

def run : IO Unit := do
  checkTraitConstSlots
  checkModelAtExit
  checkFinalInResult
  checkDeclaredEvidence
  checkStructuralHeads
  checkWrittenCounts
  let count := Ty.param 0
  let indexed := Ty.array (.int "u16") count
  let nested := Ty.fnPtr [.entry (.lent indexed false) false] (.array indexed (.number 4)) false
  assertThat "array lengths in pointer entries and results retain every occurrence"
    (constArguments default nested == [count, count, .number 4])
  let capture (e : Tree) := node "ModelExpr" [e]
  let modelCase (e : Tree) := node "FnItem" [tok "Logic" "logic", tok "Ident" "test",
    node "Params" [], block [letTree "x" (lit "1u32"), stmt (capture e) true]]
  check "capture a local" [modelCase (path "x")] []
  check "final outside gives" [modelCase (node "FinalExpr" [path "x"])] ["P0202"]
  check "model rejects a value" [modelCase (lit "1u32")] ["P0220"]
  for (op, errors) in [("==", ["P0206"]), ("!=", ["P0206"]), ("===", []), ("!==", [])] do
    let pair := node "TupleExpr" [lit "1u32", lit "2u32"]
    let cmp := node "BinExpr" [pair, tok "Eq" op, pair]
    let test := node "FnItem" [tok "Logic" "logic", tok "Ident" "test", node "Params" [],
      block [stmt cmp true]]
    check s!"tuple without a relation {op}" [test] errors
  let supplied := node "GenericArgs" [ty "bool"]
  for (op, recv, result) in [("len", tok "Str" "\"abc\"", "usize"),
      ("to_bits", tok "Float" "1.0f32", "u32")] do
    checkExpr op result (node "MethodCall" [node "Lit" [recv], tok "Ident" op,
      supplied, node "Args" []]) ["P0201"]
  for (base, op) in [("char", "from"), ("f32", "from_bits")] do
    let callee := node "PathExpr" [node "PathSeg" [tok "Ident" base],
      node "PathSeg" [tok "Ident" op, supplied]]
    checkExpr op base (node "CallExpr" [callee, node "Args" [lit "42u32"]]) ["P0201"]
    let onBase := node "PathExpr" [node "PathSeg" [tok "Ident" base, supplied],
      node "PathSeg" [tok "Ident" op]]
    checkExpr base base (node "CallExpr" [onBase, node "Args" [lit "42u32"]]) ["P0201"]
  for (op, kind) in [("<", "Lt"), (">", "Gt")] do
    for (count, errors) in [("2", []), ("2u8", []), ("2usize", []), ("2u64", []), ("2i32", ["P0200"])] do
      let shift := node "BinExpr" [lit "1i8", tok kind op, tok kind op, lit count]
      check s!"shift amount {op}{op} {count}" [fnTree (some (ty "i8")) [stmt shift]] errors
  for marker in ["Copy", "Logical"] do
    let declaration := node "StructItem" [deriveBounds marker, tok "Struct" "struct", tok "Ident" "Sample",
      node "FieldList" [field "value" (ty (if marker == "Logical" then "Nat" else "u32"))]]
    let f := named (sourceFile [declaration]) marker (.builtin "marker" marker)
    let w := build #[f]
    let declarationNode := (f.src.nodes 0)[0]!
    assertThat s!"derived {marker} class from Bounds" (hasClass w 0 declarationNode marker)
    if marker == "Copy" then
      assertThat "derived Copy reaches type metadata" w.adts[(keyOf f declarationNode)]!.copy
    else
      assertThat "derived Logical qualifies a logical index"
        (logicalBound w (.item (keyOf f declarationNode)) (w.kinds.size + 1))
    let counterfeit := build #[named f marker .unresolved]
    assertThat s!"unresolved {marker} spelling grants no class" (!(hasClass counterfeit 0 declarationNode marker))
  for hidden in [true, false] do
    let vis := if hidden then [] else [node "Vis" [tok "Pub" "pub"]]
    let declaration := node "StructItem" [deriveBounds "Logical", tok "Ident" "Key",
      node "FieldList" [node "Field" (vis ++ [tok "Ident" "value", ty "Nat"])]]
    let issue := node "FnItem" [tok "Logic" "logic", tok "Ident" "issue", node "Params" [],
      node "Ret" [node "NamedRet" [node "Param" [tok "Ident" "key", ty "Key"]]]]
    let f := named (sourceFile [declaration, issue]) "Logical" (.builtin "marker" "Logical")
    let w := build #[f]
    let nodes := f.src.nodes 0
    let sig := collectFn w 0 nodes[1]! #[] none
    -- a permission step's named result parts are typed as written,
    -- whether or not the logical value's fields are visible
    assertThat "named results retain the type of a logical value" (sig.ret == Ty.adt (keyOf f nodes[0]!) [])
  checkExpr "32-bit usize maximum" "usize" (lit "4294967295") [] 32
  checkExpr "32-bit usize overflow" "usize" (lit "4294967296") ["P0207"] 32
  checkExpr "64-bit usize same literal" "usize" (lit "4294967296") [] 64
  checkExpr "signed minimum" "i8" (neg (lit "128i8")) []
  checkExpr "positive signed boundary" "i8" (lit "128i8") ["P0207"]
  checkExpr "below signed minimum" "i8" (neg (lit "129i8")) ["P0207"]
  checkExpr "32-bit isize minimum" "isize" (neg (lit "2147483648")) [] 32
  checkExpr "32-bit isize overflow" "isize" (neg (lit "2147483649")) ["P0207"] 32
  checkExpr "64-bit isize same literal" "isize" (neg (lit "2147483649")) [] 64
  checkExpr "unbounded literal magnitude" "u64" (lit "18446744073709551616u64") ["P0207"]
  checkExpr "unsigned negative zero" "u32" (neg (lit "0u32")) ["P0206"]
  check "late unsigned negation" [fnTree none
    [letTree "x" (neg (lit "0")), letTree "y" (path "x") (some (ty "u32"))]] ["P0206"]
  check "late target type" [fnTree none
    [letTree "x" (lit "4294967296"), letTree "y" (path "x") (some (ty "usize"))]] ["P0207"] 32
  check "default i32 range" [fnTree none [letTree "x" (lit "2147483648")]] ["P0207"]
  let castTo (e : Tree) (name : String) := node "CastExpr" [e, tok "As" "as", ty name]
  checkExpr "character cast" "u32" (castTo (node "Lit" [tok "Char" "'A'"]) "u32") []
  checkExpr "other character cast" "u64" (castTo (node "Lit" [tok "Char" "'A'"]) "u64") ["P0206"]
  checkExpr "Boolean cast" "u8" (castTo (node "Lit" [tok "True" "true"]) "u8") ["P0206"]
  checkExpr "checked narrowing remains admitted" "u8" (castTo (lit "300u16") "u8") []
  checkExpr "cast-directed target literal" "usize" (castTo (lit "4294967296") "usize") ["P0207"] 32
  checkExpr "cast-directed wide target literal" "usize" (castTo (lit "4294967296") "usize") [] 64
  assertThat "source identities remain nominal" (!(evalBody (unify (.int "usize") (.int "u64"))))
  for standard in [true, false] do
    let (w, _) := comparisonWorld "cmp.partial_eq" "Equal" "Same" standard
    let traitFile := w.files[0]!
    let key := keyOf traitFile (traitFile.src.nodes 0)[0]!
    let requirement : TraitApplication := {key, receiver := .param 0}
    for bounds in [#[], #[requirement]] do
      let sig := { (default : FnSig) with bounds }
      for (receiver, allowed) in [(Ty.param 0, standard && !bounds.isEmpty), (.param 1, false)] do
        let (eq, eqState) := ((hasEq receiver {w, fi := 1, sig, sc := default}).run {})
        let (ord, ordState) := ((hasOrd receiver {w, fi := 1, sig, sc := default}).run {})
        assertThat "generic comparison queries must return a verdict"
          (eqState.unsupported.isNone && ordState.unsupported.isNone)
        assertThat "only matching standard equality evidence allows equality" (eq == allowed)
        assertThat "equality evidence does not establish ordering" (!ord)
  for t in [Ty.bool, .ptr (.adt "NoEq" []), .array .bool (.number 0), .slice .bool,
      .tuple (List.replicate 12 (.ptr (.adt "NoEq" [])))] do
    assertThat s!"equality on {t.text}" (evalBody (hasEq t))
    assertThat s!"ordering on {t.text}" (evalBody (hasOrd t))
  for t in [Ty.array (.adt "NoEq" []) (.number 0), .slice (.adt "NoEq" []),
      .tuple [.bool, .adt "NoEq" []]] do
    assertThat s!"missing equality bound on {t.text}" (!(evalBody (hasEq t)))
    assertThat s!"missing ordering bound on {t.text}" (!(evalBody (hasOrd t)))
  -- std ships tuple comparisons up to 12 components only (gen.std.tuple-impl).
  let wide := Ty.tuple (List.replicate 13 .bool)
  assertThat "no equality past 12 tuple components" (!(evalBody (hasEq wide)))
  assertThat "no ordering past 12 tuple components" (!(evalBody (hasOrd wide)))
  for (item, actual, checkComparison) in [("cmp.eq", "Eq", hasEq), ("cmp.partial_eq", "PartialEq", hasEq),
      ("cmp.ord", "Ord", hasOrd), ("cmp.partial_ord", "PartialOrd", hasOrd)] do
    let (aliased, key) := comparisonWorld item actual "Alias"
    assertThat s!"canonical aliased {actual}" (evalWorld aliased (checkComparison (.adt key [])))
    let (counterfeit, key) := comparisonWorld item actual actual false
    assertThat s!"counterfeit {actual}" (!(evalWorld counterfeit (checkComparison (.adt key []))))
  for (name, modulePath, components) in [("Option", "option/option.prvb", [Ty.bool]),
      ("Result", "result/result.prvb", [Ty.bool, .int "i8"])] do
    let raw := sourceFile [node "EnumItem" [tok "Ident" name]]
    let sf : TFile := { raw with pkg := "std", path := modulePath, standard := true }
    let key := keyOf sf (sf.src.nodes 0)[0]!
    let w := build #[sf]
    assertThat s!"standard {name} without an equality impl" (!(evalWorld w (hasEq (.adt key components))))
    assertThat s!"standard {name} without an ordering impl" (!(evalWorld w (hasOrd (.adt key components))))
    let localFile := { sf with standard := false }
    assertThat s!"user {name} receives no privilege"
      (!(evalWorld (build #[localFile]) (hasEq (.adt key components))))
  checkMethod "rotation signature" "rotate_left" "u8" [lit "3u32"] []
  checkMethod "rotation argument type" "rotate_left" "u8" [lit "3u64"] ["P0200"]
  checkMethod "rotation arity" "rotate_left" "u8" [] ["P0201"]
  checkMethod "count result type" "count_ones" "u8" [] ["P0200"]
  checkMethod "count signature" "count_ones" "u32" [] []
  checkMethod "absent saturating left shift" "saturating_shl" "u8" [lit "1u32"] ["P0203"]
  checkMethod "absent saturating right shift" "saturating_shr" "u8" [lit "1u32"] ["P0203"]
  checkMethod "primitive method argument mode" "borrow" "u8" [lit "1u32"] ["P0202"]
  check "overflowing shift tuple result" [integerMethods,
    fnTree (some (node "TupleType" [ty "u8", ty "bool"])) [stmt (method "overflowing_shl" [lit "3u32"])]] []
  check "primitive mutable receiver" [integerMethods, fnTree (some (ty "u8"))
    [letTree "x" (lit "1u8"), stmt (node "MethodCall" [path "x", tok "Ident" "mutate", node "Args" []])]] ["P0210"]
  let lib := { (sourceFile [integerMethods]) with pkg := "lib" }
  let caller := sourceFile [fnTree (some (ty "u32")) [stmt (method "count_ones" [])]]
  let (visibilityFiles, _) := checkAll #[lib, caller] false
  assertThat "private primitive method visibility"
    (visibilityFiles.toList.flatMap (fun f => f.errors.toList.map Prod.fst) == ["P0204"])
  let conversion := checkAll #[sourceFile [fnTree none [stmt (method "truncate" []) true]]] false
  assertThat "deferred integer conversion is reported" (conversion.1.any (fun f => !f.skipped.isEmpty))
  for name in ["lend", "lend_mut", "acquire", "release"] do
    let placeCall := checkAll #[sourceFile [fnTree none [stmt (method name []) true]]] false
    assertThat s!"universal {name} omission is explicit" (placeCall.1.any (fun f => !f.skipped.isEmpty))
  let ifaceMethods := match integerMethods with
    | .node k children => node k (ty "Halve" :: tok "For" "for" :: children)
    | other => other
  -- Coherence needs the actual declaration identity, not an unresolved
  -- same-spelled trait head. Keep the method signatures used by this fixture.
  let ifaceDeclaration := match integerMethods with
    | .node _ [_, methods] => node "TraitItem" [tok "Ident" "Halve",methods]
    | _ => node "TraitItem" [tok "Ident" "Halve"]
  check "concrete primitive trait method" [ifaceDeclaration,ifaceMethods,
    fnTree (some (ty "u32")) [stmt (method "count_ones" [])]] []
  let associated := node "PathExpr" [node "PathSeg" [tok "Ident" "u8"], node "PathSeg" [tok "Ident" "from_le_bytes"]]
  for (bytes, errors) in [([lit "1u8"], []), ([lit "1u8", lit "2u8"], ["P0200"])] do
    let callTree := node "CallExpr" [associated, node "Args" [node "ArrayExpr" bytes]]
    let input := named (sourceFile [integerMethods, fnTree (some (ty "u8")) [stmt callTree]]) "from_le_bytes" .member
    let (results, _) := checkAll #[input] false
    assertThat "primitive associated byte constructor signature"
      (results.toList.flatMap (fun f => f.errors.toList.map Prod.fst) == errors && results.all (fun f => f.skipped.isEmpty))
  -- A declaration without a body has no call site at which to recover a
  -- missed prerequisite. Check the nested application on the return itself.
  let marker := node "TraitItem" [tok "Ident" "Marker"]
  let needs := node "StructItem" [tok "Ident" "Needs", node "Generics"
    [node "GenericParam" [tok "Ident" "T", node "Bounds" [node "Bound" [ty "Marker"]]]]]
  let missingArgument := node "StructItem" [tok "Ident" "Holder",
    node "FieldList" [field "value" (ty "Needs")]]
  check "missing field type argument, diagnosed once" [marker, needs, missingArgument] ["P0201"]
  let needsBool := node "PathType" [node "PathSeg" [tok "Ident" "Needs", node "GenericArgs" [ty "bool"]]]
  let header := node "FnItem" [tok "Ident" "test", node "Params" [],
    node "Ret" [node "TupleType" [needsBool, needsBool]]]
  check "missing nested nominal bound, diagnosed once" [marker, needs, header] ["P0225"]
  let witness := node "ImplItem" [ty "Marker", tok "For" "for", ty "bool", node "ItemList" []]
  check "nested nominal bound with evidence" [marker, needs, witness, header] []
  let holder := node "StructItem" [tok "Ident" "Holder", node "FieldList"
    [field "left" needsBool, field "right" needsBool]]
  check "repeated field bound, diagnosed once" [marker, needs, holder] ["P0225"]
  check "field bound with evidence" [marker, needs, witness, holder] []
  let indexed := node "StructItem" [tok "Ident" "Sample", node "Generics"
    [node "GenericParam" [tok "Ident" "k", node "Bounds" [node "Bound" [ty "Nat"]]]]]
  -- In an indexed impl a static method may have no dependency on the
  -- receiver's value index. A mention in the signature must retain it.
  let sampleImpl := node "ImplItem" [
    node "Generics" [node "GenericParam" [tok "Ident" "prior", node "Bounds" [node "Bound" [ty "Nat"]]]],
    node "PathType" [node "PathSeg" [tok "Ident" "Sample"], node "ValueArgs" [path "prior"]],
    node "ItemList" [
      node "FnItem" [tok "Ident" "fresh", node "Params" [], node "Ret" [ty "bool"]],
      node "FnItem" [tok "Ident" "related", node "Params" [], node "Ret" [
        node "PathType" [node "PathSeg" [tok "Ident" "Sample"], node "ValueArgs" [path "prior"]]]]]]
  let indexedInput := sourceFile [indexed, sampleImpl]
  let prior := (List.range indexedInput.src.elems.size).find? fun i =>
    indexedInput.src.kind i == "Ident" && indexedInput.src.text i == "prior"
  let indexedWorld := build #[named indexedInput "prior" (.loc prior.get! "generic")]
  assertThat "retain exactly the referenced receiver index"
    (indexedWorld.fns.map (fun s => (s.name, s.generics.size, s.unusedIndices)) == #[("fresh", 1, 1), ("related", 1, 0)])
  let indexedTy := node "PathType" [node "PathSeg" [tok "Ident" "Sample", node "GenericArgs" [lit "0"]]]
  let sigOnly := node "FnItem" [tok "Ident" "test", node "Params" [], node "Ret" [indexedTy]]
  let (indexedFiles, _) := checkAll #[sourceFile [indexed, sigOnly]] false
  assertThat "logical-index declaration signature explicitly skipped"
    ((indexedFiles[0]!.skipped.any (fun (_, _, _, _, _, root) => root)) && indexedFiles[0]!.uses.isEmpty)
  -- The proof stage checks the proposition. The runtime type comparison
  -- must still visit the function containing either source form.
  for premise in [path "P", node "Hole" [tok "Underscore" "_"]] do
    let site := node "AssumeExpr" [tok "Ident" "assume", tok "Bang" "!", premise]
    check "ordinary result after an assumption expression"
      [fnTree (some (ty "u32")) [letTree "h" site, stmt (lit "42u32")]] []
    check "an assumption cannot supply the function's runtime result"
      [fnTree (some (ty "u32")) [stmt site]] ["P0200"]
    check "wrong runtime result after an assumption expression"
      [fnTree (some (ty "bool")) [letTree "h" site, stmt (lit "42u32")]] ["P0200"]
  check "a proof expression cannot supply runtime data"
    [fnTree (some (ty "bool")) [stmt (node "ProveExpr" [path "P"])]] ["P0200"]
  let entry := node "ContractItem" [tok "Ident" "resource", ty "u32"]
  let consumer := node "FnItem" [tok "Fn" "fn", tok "Ident" "consume", node "Params" [],
    node "Needs" [entry], block []]
  let file := sourceFile [consumer]
  let (files, _) := checkAll #[file] false
  assertThat "a named contract entry binds its type without a language item"
    (files[0]!.uses.any fun (_, desc) => desc == "local u32")
  let world := build #[file]
  let (world, _) := Founded.prepare world (Founded.tables world)
  let scope : TyScope := { file := 0, generics := #[], selfTy := none }
  let index : Generic := { name := "k", decl := 0, kind := .logical }
  let value : Generic := { name := "T", decl := 1, kind := .type, copyClass := true }
  let sample := indexedWorld.adts.toList.head!.1
  let namedIndex := Ty.adt sample [.param 0]
  assertThat "only a logical binder identifies a local value index"
    (!unrepresentedIndices indexedWorld #[index] namedIndex &&
      unrepresentedIndices indexedWorld #[value] namedIndex &&
      unrepresentedIndices indexedWorld #[index] (.adt sample [.unknown]))
  -- Even a query on bool must validate every candidate. A second
  -- implementation with a bound index must keep that index in its head.
  for useBinder in [true, false] do
    let candidate := node "ImplItem" [
      node "Generics" [node "GenericParam" [tok "Ident" "j", node "Bounds" [node "Bound" [ty "Nat"]]]],
      ty "Marker", tok "For" "for", node "PathType" [node "PathSeg" [tok "Ident" "Sample",
        node "GenericArgs" [if useBinder then ty "j" else lit "0"]]], node "ItemList" []]
    let input := sourceFile [marker, witness, indexed, candidate]
    let binder := (List.range input.src.elems.size).find? fun i =>
      input.src.kind i == "Ident" && input.src.text i == "j"
    let input := named input "j" (.loc binder.get! "generic")
    let w := build #[input]
    let (w, _) := Founded.prepare w (Founded.tables w)
    let goal : TraitApplication := {key := keyOf input (input.src.nodes 0)[0]!, receiver := .bool}
    match Queries.build w [] scope #[] #[goal] with
    | .error why => if useBinder then throw (IO.userError why)
    | .ok (p, _, _, _) =>
      assertThat "a query retains the indexed candidate and rejects an unrepresented head"
        (useBinder && p.impls.length == 2 && p.impls.any fun d =>
          match d.application.receiver with
          | .apply _ [] [.var x] => d.indices == [x]
          | _ => false)
  let impl : TraitInstance := {
    generics := #[index, value]
    application := { key := "Law", receiver := .adt "Indexed" [.param 0, .param 1] } }
  let classes := Queries.instanceClasses world scope #[] impl
  assertThat "a logical index has no type class of its own" (classes #[.unknown, .int "u32"])
  assertThat "a logical index cannot fill a missing type argument" (!classes #[.int "u32"])
  assertThat "the class query still checks the argument after the index"
    (!classes #[.int "u32", .unknown])
  let mixed := Queries.instanceClasses world {scope with generics := #[index, value]} #[] impl
  assertThat "a type binder retains its position after a logical binder"
    (mixed #[.param 0, .param 1])
  assertThat "a logical binder cannot stand for a type" (!mixed #[.param 0, .param 0])
  let concrete := sourceFile [node "StructItem" [tok "Ident" "Payload"]]
  let concreteWorld := build #[concrete]
  let (concreteWorld, _) := Founded.prepare concreteWorld (Founded.tables concreteWorld)
  let payload := Ty.adt (keyOf concrete (concrete.src.nodes 0)[0]!) []
  let plain := { value with copyClass := false }
  let caller := { scope with generics := #[index] }
  assertThat "a concrete argument can satisfy Discard in an index-only caller"
    (Queries.instanceClasses concreteWorld caller #[] {impl with generics := #[index, plain]} #[.param 0, payload])
  assertThat "that argument still needs evidence for Copy"
    (!Queries.instanceClasses concreteWorld caller #[] impl #[.param 0, payload])
  let runtime := fnTree (some (ty "u32")) [stmt (lit "1u32")]
  let call := node "CallExpr" [path "test", node "Args" []]
  let caller := fun e => node "FnItem" [tok "Logic" "logic", tok "Fn" "fn", tok "Ident" "caller",
    node "Params" [], node "Ret" [ty "Nat"], block [stmt e]]
  check "runtime function called from logic" [runtime, caller call] ["P0230"]
  check "runtime declaration has no logical body"
    [runtime, caller (node "UnfoldExpr" [call])] ["P0249"]
  -- `unfold!` is a logical term, never run-time code (RFC 0046)
  check "unfold! in run-time code"
    [fnTree (some (ty "bool")) [stmt (node "UnfoldExpr" [path "P"])]] ["P0213"]
  let unsupportedBody := checkAll #[sourceFile [fnTree none [stmt (node "UnknownExpr" [])]]] false
  assertThat "body-only skip retains signature coverage"
    (unsupportedBody.1[0]!.uses.size == 1 && unsupportedBody.1[0]!.skipped.any (fun (_, _, _, _, _, root) => !root))
  let branch := node "IfExpr" [node "Lit" [tok "True" "true"], block [stmt (lit "1u32")], block [stmt (lit "2u32")]]
  check "non-tail non-unit block" [fnTree none [stmt branch, letTree "x" (lit "0u32")]] ["P0200"]
  -- a `;` does not discard a value (`ops.statement.value`, RFC 0146)
  check "ignored value of a block" [fnTree none [stmt branch true, letTree "x" (lit "0u32")]] ["P0289"]
  check "bound value of a block" [fnTree none [letTree "y" branch, letTree "x" (lit "0u32")]] []
  -- decision 7: a statement after a diverging one is never reached (P0255),
  -- which is reported instead of a block type error (P0200)
  check "diverging non-tail block" [fnTree none [stmt (node "LoopExpr" [block []]), letTree "x" (lit "0u32")]] ["P0255"]
  checkFields "all logical fields explicit" completeFields []
  checkFields "missing runtime field" (completeFields.drop 1) ["P0205"]
  checkFields "missing logical witness" [completeFields[0]!, completeFields[2]!] ["P0205"]
  checkFields "missing proof field" (completeFields.take 2) ["P0205"]
  checkFields "duplicate field" (completeFields ++ [init "value" (lit "2u32")]) ["P0205"]
  checkFields "unknown field" (completeFields ++ [init "extra" (lit "2u32")]) ["P0205"]
  let allFields := [fieldPat "value", fieldPat "witness", fieldPat "proof"]
  checkPattern "complete struct pattern" allFields []
  checkPattern "incomplete struct pattern" (allFields.take 2) ["P0205"]
  checkPattern "rest pattern" [fieldPat "value", node "RestPat" []] []
  checkPattern "duplicate pattern field" (allFields ++ [fieldPat "value"]) ["P0205"]
  checkPattern "unknown pattern field" (allFields ++ [fieldPat "extra"]) ["P0205"]
  let emptyStd : SPackage := { name := "std", standard := true, files := #[] }
  let emptyFoundation : SPackage := { name := "foundation", standard := true, files := #[] }
  let base := [("name", Json.str "target"), ("packages", Json.arr #[]), ("names", Json.arr #[])]
  for bits in [Json.num 0, Json.num 16, Json.num 128, Json.str "32", Json.null] do
    assertThat "invalid explicit target was accepted"
      (!(typesCase #[] #[] emptyFoundation emptyStd (Json.mkObj (("pointer_bits", bits) :: base))).isOk)
  for fields in [base, ("pointer_bits", toJson (32 : Nat)) :: base,
      ("pointer_bits", toJson (64 : Nat)) :: base] do
    assertThat "valid or legacy target was rejected"
      ((typesCase #[] #[] emptyFoundation emptyStd (Json.mkObj fields)).isOk)
  let emptySource := (sourceFile []).src
  let std64 : SPackage := { emptyStd with files := #[{ emptySource with path := "64.prvb" }] }
  let std32 : SPackage := { emptyStd with files := #[{ emptySource with path := "32.prvb" }] }
  for (bits, expected) in [(32, "32.prvb"), (64, "64.prvb")] do
    let selected := typesCase #[] #[] emptyFoundation std64 (Json.mkObj (("pointer_bits", toJson bits) :: base)) (some std32)
    let path := selected >>= fun j => do
      let files ← (← j.getObjVal? "files").getArr?
      files[0]!.getObjValAs? String "path"
    assertThat "shared target-specialized standard library selection" (path.toOption == some expected)
  let hidden := typesCase #[] #[] emptyFoundation std64 (Json.mkObj (("alone", Json.bool false) :: base)) (some std32)
  assertThat "explicit non-standalone case excludes standard output"
    ((hidden >>= fun j => (j.getObjVal? "files" >>= Json.getArr?).map Array.isEmpty).toOption == some true)
  let w := build #[]
  let projected := Ty.assoc "trait" "Item" [.param 0]
  let actual := Ty.tuple [.tuple [projected, .nat]]
  assertThat "a projected component preserves the tuple arity"
    (!receiverMayMatch w (.tuple [.tuple [.param 0]]) actual)
  assertThat "a tuple of projections cannot be a scalar"
    (!receiverMayMatch w (.tuple [.nat]) actual)
  assertThat "an unknown projection still allows a matching tuple"
    (receiverMayMatch w (.tuple [.tuple [.param 0, .nat]]) actual)
  assertThat "a concrete sibling still constrains the tuple"
    (!receiverMayMatch w (.tuple [.tuple [.param 0, .bool]]) actual)
  IO.println "RFC 0005 reference regressions passed"

#eval run

end Reference.TypeDecisionsTests
