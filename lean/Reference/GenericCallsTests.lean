import Reference.TypeDecisionsTests

namespace Reference.GenericCallsTests
open Reference Reference.Types Reference.TypeDecisionsTests

def identity : Tree := node "FnItem" [tok "Fn" "fn",tok "Ident" "identity",
  node "Generics" [node "GenericParam" [tok "Ident" "T"]],
  node "Params" [node "Param" [tok "Ident" "x",ty "T"]],
  node "Ret" [ty "T"],block [stmt (path "x")]]

def test (label : String) (written : List Tree) (value result : String)
    (expected : List String) : IO Unit := do
  let called := node "CallExpr" [node "PathExpr" [node "PathSeg"
    [tok "Ident" "identity",node "GenericArgs" written]],node "Args" [lit value]]
  let mut f := sourceFile [identity,fnTree (some (ty result)) [stmt called]]
  let decl := (f.src.nodes 0)[0]!
  let t := ((f.src.nodes ((f.src.child decl "Generics").getD 0))[0]!)
  let t := (f.src.child t "Ident").getD 0
  let x := ((f.src.nodes ((f.src.child decl "Params").getD 0))[0]!)
  let x := (f.src.child x "Ident").getD 0
  f := named (named (named f "identity" (.item (keyOf f decl))) "T" (.loc t "generic")) "x" (.loc x "param")
  let (files,unsupported) := checkAll #[f] false
  assertThat (label ++ ": represented") (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"{label}: expected {expected}, got {errors}")

def boundCall (label : String) (bound : Bool) (result : String) (expected : List String) (duplicate : Bool := false) (qualified : Bool := false) (short : Bool := false) (badReceiver : Bool := false) (traitPath : Bool := false) : IO Unit := do
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Value",node "ItemList" [
    node "FnItem" [tok "Fn" "fn",tok "Ident" "get",node "Params" [
      node "SelfParam" [tok "Amp" "&",tok "SelfLower" "self"]],node "Ret" [ty "u32"]]]]
  let caller := node "FnItem" [tok "Fn" "fn",tok "Ident" "read_value",
    node "Generics" [node "GenericParam" ([tok "Ident" "T"] ++
      if bound then [node "Bounds" ([node "Bound" [ty "Value"]] ++ if duplicate then [node "Bound" [ty "Value"]] else [])] else [])],
    node "Params" [node "Param" [tok "Ident" "x",node "RefType" [tok "Amp" "&",ty "T"]]],
    node "Ret" [ty result],block [stmt (if short then
      node "CallExpr" [node "PathExpr" [node "PathSeg" ([tok "Ident" "T"] ++ if badReceiver then [node "GenericArgs" [ty "bool"]] else []),tok "ColonColon" "::",node "PathSeg" [tok "Ident" "get"]],
        node "Args" [node "RefExpr" [tok "Amp" "&",node "DerefExpr" [tok "Star" "*",path "x"]]]]
      else if traitPath then
      node "CallExpr" [node "PathExpr" [node "PathSeg" [tok "Ident" "Value"],
        tok "ColonColon" "::",node "PathSeg" [tok "Ident" "get"]],
        node "Args" [node "RefExpr" [tok "Amp" "&",node "DerefExpr" [tok "Star" "*",path "x"]]]]
      else if qualified then
      node "CallExpr" [node "QualifiedExpr" [tok "Lt" "<",ty "T",tok "As" "as",ty "Value",tok "Gt" ">",tok "ColonColon" "::",tok "Ident" "get"],
        node "Args" [node "RefExpr" [tok "Amp" "&",node "DerefExpr" [tok "Star" "*",path "x"]]]]
      else node "MethodCall" [path "x",tok "Dot" ".",tok "Ident" "get",node "Args" []])]]
  let mut f := sourceFile [tr,caller]
  let d := (f.src.nodes 0)[1]!
  let t := (f.src.child ((f.src.nodes ((f.src.child d "Generics").getD 0))[0]!) "Ident").getD 0
  let x := (f.src.child ((f.src.nodes ((f.src.child d "Params").getD 0))[0]!) "Ident").getD 0
  f := named (named f "T" (.loc t "generic")) "x" (.loc x "param")
  if short || traitPath then f := named f "get" .member
  let (files,unsupported) := checkAll #[f] false
  assertThat (label ++ ": represented") (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"{label}: expected {expected}, got {errors}")

def concreteCall (label result : String) (overrideResult : Option String)
    (ambiguous : Bool) (expected : List String) (primitive : Bool := false) : IO Unit := do
  let receiver := if primitive then "u32" else "Number"
  let method (body : List Tree) (result : String) := node "FnItem" ([tok "Fn" "fn",tok "Ident" "get",
    node "Params" [node "SelfParam" [tok "Amp" "&",tok "SelfLower" "self"]],
    node "Ret" [ty result]] ++ body)
  let trait (name : String) := node "TraitItem" [tok "Trait" "trait",tok "Ident" name,
    node "ItemList" [method [block [stmt (lit "42")]] "u32"]]
  let impl (name : String) (methods : List Tree) := node "ImplItem" [tok "Impl" "impl",
    ty name,tok "For" "for",ty receiver,node "ItemList" methods]
  let caller := node "FnItem" [tok "Fn" "fn",tok "Ident" "read_number",
    node "Params" [node "Param" [tok "Ident" "x",node "RefType" [tok "Amp" "&",ty receiver]]],
    node "Ret" [ty result],block [stmt (node "MethodCall" [path "x",tok "Dot" ".",tok "Ident" "get",node "Args" []])]]
  let mut f := sourceFile ([trait "Value",node "StructItem" [tok "Struct" "struct",tok "Ident" "Number"],
    impl "Value" (overrideResult.toList.map (method []))] ++
    (if ambiguous then [trait "Other",impl "Other" []] else []) ++ [caller])
  let d := (f.src.nodes 0).back!
  let x := (f.src.child ((f.src.nodes ((f.src.child d "Params").getD 0))[0]!) "Ident").getD 0
  f := named f "x" (.loc x "param")
  let (files,unsupported) := checkAll #[f] false
  assertThat (label ++ ": represented") (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"{label}: expected {expected}, got {errors}")

def associatedIdentity (different : Bool) : IO Unit := do
  let q (argument : String) := node "QualifiedType" [tok "Lt" "<",ty "T",tok "As" "as",
    node "PathType" [node "PathSeg" [tok "Ident" "Family",node "GenericArgs" [ty argument]]],
    tok "Gt" ">",tok "ColonColon" "::",tok "Ident" "Out"]
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Family",
    node "Generics" [node "GenericParam" [tok "Ident" "A"]],
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Out"]]]
  let caller := node "FnItem" [tok "Fn" "fn",tok "Ident" "pass",
    node "Generics" [node "GenericParam" [tok "Ident" "T",node "Bounds" [
      node "Bound" [node "PathType" [node "PathSeg" [tok "Ident" "Family",node "GenericArgs" [ty "u32"]]]],
      node "Bound" [node "PathType" [node "PathSeg" [tok "Ident" "Family",node "GenericArgs" [ty "bool"]]]]]]],
    node "Params" [node "Param" [tok "Ident" "x",q "u32"]],
    node "Ret" [q (if different then "bool" else "u32")],block [stmt (path "x")]]
  let mut f := sourceFile [tr,caller]
  let d := (f.src.nodes 0)[1]!
  let t := (f.src.child ((f.src.nodes ((f.src.child d "Generics").getD 0))[0]!) "Ident").getD 0
  let x := (f.src.child ((f.src.nodes ((f.src.child d "Params").getD 0))[0]!) "Ident").getD 0
  f := named (named f "T" (.loc t "generic")) "x" (.loc x "param")
  let (files,unsupported) := checkAll #[f] false
  assertThat "abstract associated identity is represented" (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  let expected := if different then ["P0200"] else []
  unless errors == expected do throw (IO.userError s!"associated identity: expected {expected}, got {errors}")

def associatedMethod (bound : Bool) (result : String) (expected : List String) : IO Unit := do
  let read := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Read",node "ItemList" [
    node "FnItem" [tok "Fn" "fn",tok "Ident" "get",node "Params" [node "SelfParam" [tok "SelfLower" "self"]],node "Ret" [ty "u32"]]]]
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Family",node "ItemList" [
    node "TypeItem" ([tok "Type" "type",tok "Ident" "Out"] ++ if bound then [node "Bounds" [node "Bound" [ty "Read"]]] else [])]]
  let output := node "QualifiedType" [tok "Lt" "<",ty "T",tok "As" "as",ty "Family",tok "Gt" ">",tok "ColonColon" "::",tok "Ident" "Out"]
  let caller := node "FnItem" [tok "Fn" "fn",tok "Ident" "read_output",
    node "Generics" [node "GenericParam" [tok "Ident" "T",node "Bounds" [node "Bound" [ty "Family"]]]],
    node "Params" [node "Param" [tok "Ident" "x",output]],node "Ret" [ty result],
    block [stmt (node "MethodCall" [path "x",tok "Dot" ".",tok "Ident" "get",node "Args" []])]]
  let mut f := sourceFile [read,tr,caller]
  let d := (f.src.nodes 0)[2]!
  let t := (f.src.child ((f.src.nodes ((f.src.child d "Generics").getD 0))[0]!) "Ident").getD 0
  let x := (f.src.child ((f.src.nodes ((f.src.child d "Params").getD 0))[0]!) "Ident").getD 0
  f := named (named f "T" (.loc t "generic")) "x" (.loc x "param")
  let (files,unsupported) := checkAll #[f] false
  assertThat "associated method is represented" (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"associated method: expected {expected}, got {errors}")

def concreteSelfCall (receiver : String) : IO Unit := do
  let method (name : String) (body : Option Tree) := node "FnItem"
    ([tok "Fn" "fn",tok "Ident" name,node "Params" [],node "Ret" [ty "u32"]] ++ body.toList)
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Make",node "ItemList" [method "make" none,method "again" none]]
  let call := node "CallExpr" [node "PathExpr" [node "PathSeg" [tok "SelfUpper" "Self"],
    tok "ColonColon" "::",node "PathSeg" [tok "Ident" "make"]],node "Args" []]
  let impl := node "ImplItem" [tok "Impl" "impl",ty "Make",tok "For" "for",ty receiver,
    node "ItemList" [method "make" (some (block [stmt (lit "42")])),method "again" (some (block [stmt call]))]]
  let mut f := sourceFile [tr,node "StructItem" [tok "Struct" "struct",tok "Ident" "Number"],impl]
  f := named (named f "Self" .selfType) "make" .member
  let (files,unsupported) := checkAll #[f] false
  assertThat "concrete Self call is represented" (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors.isEmpty do throw (IO.userError s!"concrete Self {receiver}: {errors}")

def requiredMembers (methodDefault typeDefault : Bool) (items : List Tree)
    (expected : List String) : IO Unit := do
  let method := node "FnItem" ([tok "Fn" "fn",tok "Ident" "read",node "Params" []] ++
    if methodDefault then [block []] else [])
  let assoc := node "TypeItem" ([tok "Type" "type",tok "Ident" "Out"] ++
    if typeDefault then [ty "u32"] else [])
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Read",node "ItemList" [method,assoc]]
  let impl := node "ImplItem" [tok "Impl" "impl",ty "Read",tok "For" "for",ty "u32",
    node "ItemList" items]
  let (files,unsupported) := checkAll #[sourceFile [tr,impl]] false
  assertThat "member obligations are represented" (unsupported.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun f => f.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"member obligations: {errors}, expected {expected}")

-- The same node number denotes a different default in the first file.
-- Reading it there can give a plausible but wrong implementation receiver.
def defaultInImplHead : IO Unit := do
  let tr := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Tag",node "ItemList" []]
  let wrapper := fun name base => node "StructItem" [tok "Struct" "struct",tok "Ident" name,
    node "Generics" [node "GenericParam" [tok "Ident" "T",tok "Eq" "=",ty base]]]
  let other := sourceFile [tr,wrapper "Other" "bool"]
  let impl := node "ImplItem" [tok "Impl" "impl",ty "Tag",tok "For" "for",ty "Wrap",node "ItemList" []]
  let f := sourceFile [tr,wrapper "Wrap" "u32",impl]
  let w := Reference.Types.build #[{ other with pkg := "other" },f]
  let key := keyOf f (f.src.nodes 0)[1]!
  assertThat "implementation uses the receiver declaration's default"
    (w.instances.map (·.application.receiver) == #[Ty.adt key [.int "u32"]])

def run : IO Unit := do
  defaultInImplHead
  requiredMembers false false [] ["P0225"]
  requiredMembers false true [] ["P0225"]
  requiredMembers true false [] ["P0225"]
  requiredMembers true true [] []
  requiredMembers true true [node "TypeItem" [tok "Type" "type",tok "Ident" "Out"]] ["P0225"]
  requiredMembers false false [node "Elided" []] []
  concreteSelfCall "Number"
  concreteSelfCall "u32"
  associatedMethod true "u32" []
  associatedMethod true "bool" ["P0200"]
  associatedMethod false "u32" ["P0203"]
  test "explicit integer type" [ty "u8"] "255" "u8" []
  test "explicit type controls literal range" [ty "u8"] "256" "u8" ["P0207"]
  test "explicit result is not reverse-selected" [ty "u8"] "1" "u32" ["P0200"]
  test "wrong explicit argument count" [ty "u8",ty "u32"] "1" "u8" ["P0201"]
  test "a type argument is not a value" [lit "1"] "1" "u32" ["P0209"]
  boundCall "declared trait method" true "u32" []
  boundCall "trait method result is checked" true "bool" ["P0200"]
  boundCall "missing trait bound" false "u32" ["P0203"]
  boundCall "repeated evidence is one application" true "u32" [] true
  concreteCall "default member on a concrete receiver" "u32" none false []
  -- the override's result differs from its trait's (`gen.trait.contract`,
  -- one P0200 at the member); the call still has the trait's result
  concreteCall "concrete call uses the public trait result" "u32" (some "bool") false ["P0200"]
  concreteCall "concrete default result is checked" "bool" none false ["P0200"]
  concreteCall "defaults participate in ambiguity" "u32" none true ["P0219"]
  boundCall "short bound call" true "u32" [] false false true
  boundCall "short result is checked" true "bool" ["P0200"] false false true
  boundCall "short call needs evidence" false "u32" ["P0203"] false false true
  boundCall "abstract receiver arguments are not erased" true "u32" ["P0201"] false false true true
  boundCall "short duplicate evidence" true "u32" [] true false true
  boundCall "trait path infers its receiver" true "u32" [] (traitPath := true)
  boundCall "trait path preserves the result type" true "bool" ["P0200"] (traitPath := true)
  boundCall "trait path requires evidence" false "u32" ["P0225"] (traitPath := true)
  boundCall "qualified bound call" true "u32" [] false true
  boundCall "qualification does not manufacture evidence" false "u32" ["P0203"] false true
  boundCall "qualified result is checked" true "bool" ["P0200"] false true
  concreteCall "primitive default member" "u32" none false [] true
  concreteCall "primitive trait result is public" "u32" (some "bool") false ["P0200"] true
  associatedIdentity false
  associatedIdentity true
  IO.println "Generic call reference regressions passed"

#eval run
end Reference.GenericCallsTests
