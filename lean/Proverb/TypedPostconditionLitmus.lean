import Proverb.Litmus
import Proverb.LogicalEnumElimination

namespace Proverb.TypedPostconditionLitmus
open Litmus
abbrev LTerm := ProofKernel.Term
private def c (n : String) : LTerm := .constant n []
private def nat (n : Nat) : LTerm := .nat (toString n)
private def eq (a b : LTerm) : LTerm :=
  [.constant "Nat" [],a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (a : LTerm) : LTerm :=
  [c "Nat",a].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])

def identity : FnDecl := {
  name := "identity"
  params := [{name := "n",mode := .val,ty := u32}]
  ret := u32
  typedPostcondition := some {
    condition := .lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 1)))
    proof := .lam (c "Nat") (refl (.bound 0))}
  body := some (.ret (mv "n") []) }

private def program (f : FnDecl) : Program := {fns := [f,{
  name := "main",ret := u32
  body := some (blk [letv "result" u32 (.call f.name [.val (.nat 42)] [] []),.ret (mv "result") []])}]}

private def borrowedIdentity (correct : Bool) : Program :=
  let condition := if correct then identity.typedPostcondition.get!.condition
    else .lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (nat 0)))
  let select := {identity with
    name := "select", params := [⟨"n",.shr,u32⟩], retMode := .shr,
    typedPostcondition := identity.typedPostcondition.map (fun post => {post with condition}),
    body := some (.returnPlace (.loc "n") [])}
  {fns := [select,mainFn u32 [
    letv "n" u32 (.use (.nat 42)), .holdCall "held" "select" [.shr (.loc "n")] [] [],
    letv "result" u32 (.use (cp "held")), .release "held", .ret (mv "result") [] ]]}

private def branchIdentity : FnDecl :=
  let n := c "Nat"
  let b := c "Bool"
  let boolEq (v : LTerm) := [b,.bound 0,v].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let branch (v : LTerm) := .pi (boolEq v) (eq (.bound 2) (.bound 2))
  let left := branch (c "Bool.true")
  let right := branch (c "Bool.false")
  let proof := [left,right,
    .lam (boolEq (c "Bool.true")) (refl (.bound 2)),
    .lam (boolEq (c "Bool.false")) (refl (.bound 2))].foldl ProofKernel.Term.app (c "And.intro")
  { identity with
    params := identity.params ++ [{name := "b",mode := .val,ty := .bool}]
    typedPostcondition := some {
      condition := .lam n (.lam b (.lam n (eq (.bound 0) (.bound 2)))),
      proof := .lam n (.lam b proof)},
    body := some (.caseE (.copy (.loc "b")) (.cons "true" [] (.ret (mv "n") [])
      (.cons "false" [] (.ret (mv "n") []) .nil)))}

private def forwarding : FnDecl :=
  let n := c "Nat"
  { identity with
    name := "forwarding"
    typedPostcondition := some {
      condition := identity.typedPostcondition.get!.condition
      proof := .lam n (.lam n (.lam (eq (.bound 0) (.bound 1)) (.bound 0))) }
    body := some (blk [letv "answer" u32 (.call "identity" [.val (.copy (.loc "n"))] [] []),
      .end_ "n", .ret (mv "answer") []]) }

private def genericIdentity : GenericFnDecl := {
  parameters := [{name := "T",discard := false}]
  definition := {
    name := "genericIdentity", params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T"
    typedPostcondition := some {
      models := [.param "T"]
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1)
        ([.bound 2,.bound 0,.bound 1].foldl ProofKernel.Term.app (.constant "Eq" [1]))))
      proof := .lam (.sort 1) (.lam (.bound 0)
        ([.bound 1,.bound 0].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])))}
    body := some (.ret (mv "x") [])} }

private def genericForward : GenericFnDecl :=
  let proof : LTerm := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1)
    (.lam ([.bound 2,.bound 0,.bound 1].foldl ProofKernel.Term.app (.constant "Eq" [1])) (.bound 0))))
  { genericIdentity with
    definition := { genericIdentity.definition with
      name := "forward"
      typedPostcondition := genericIdentity.definition.typedPostcondition.map fun p => {p with proof}
      body := some (blk [letv "answer" (.param "T")
        (.instance (.function "genericIdentity" [.param "T"] []) [.val (mv "x")] [] []),
        .ret (mv "answer") []])} }

private def genericProgram : Program := {genericFns := [genericIdentity],fns := [{
  name := "main",ret := u32,body := some (blk [
    letv "result" u32 (.instance (.function "genericIdentity" [u32] []) [.val (.nat 42)] [] []),
    .ret (mv "result") []])}]}

private def apps (f : LTerm) (xs : List LTerm) : LTerm := xs.foldl ProofKernel.Term.app f
private def recursiveEq (m a b : LTerm) : LTerm := apps (.constant "Eq" [1]) [m,a,b]
private def recursiveRefl (m a : LTerm) : LTerm := apps (.constant "Eq.refl" [1]) [m,a]
private def recursiveBoolEq (b : Bool) : LTerm := recursiveEq (c "Bool") (.bound 2) (c (if b then "Bool.true" else "Bool.false"))
private def recursiveYes : LTerm := .pi (recursiveBoolEq true) (.pi (.bound 4)
  (.pi (recursiveEq (.bound 5) (.bound 3) (.bound 0)) (recursiveEq (.bound 6) (.bound 4) (.bound 1))))
private def recursiveNo : LTerm := .pi (recursiveBoolEq false) (recursiveEq (.bound 4) (.bound 2) (.bound 2))
private def recursiveCertificate : LTerm := .lam (.sort 1) (.lam (c "Bool") (.lam (.bound 1) (.lam (.bound 2)
  (apps (c "And.intro") [recursiveYes,recursiveNo,
    .lam (recursiveBoolEq true) (.lam (.bound 4) (.lam (recursiveEq (.bound 5) (.bound 3) (.bound 0)) (.bound 0))),
    .lam (recursiveBoolEq false) (recursiveRefl (.bound 4) (.bound 2))]))))
private def recursivePredicate : LTerm := .lam (.sort 1) (.lam (c "Bool") (.lam (.bound 1) (.lam (.bound 2) (.lam (.bound 3)
  (recursiveEq (.bound 4) (.bound 2) (.bound 0))))))
private def recursiveIdentity (swap : Bool) : GenericFnDecl := {
  parameters := [{name := "T"}]
  definition := {
    name := "recurse"
    params := [
      {name := "again",mode := .val,ty := .bool},
      {name := "x",mode := .val,ty := .param "T"},
      {name := "y",mode := .val,ty := .param "T"}]
    ret := .param "T"
    typedPostcondition := some {models := [.param "T"],condition := recursivePredicate,proof := recursiveCertificate}
    body := some (.caseE (.copy (.loc "again"))
      (.cons "true" []
        (blk [letv "answer" (.param "T")
          (.instance (.function "recurse" [.param "T"] [])
            [.val (.bool false),.val (mv (if swap then "y" else "x")),.val (mv (if swap then "x" else "y"))] [] []),
          .ret (mv "answer") []])
        (.cons "false" [] (blk [.drop (.loc "y"),.ret (mv "x") []]) .nil)))}}

private def recursiveProgram (swap : Bool) : Program := {
  genericFns := [recursiveIdentity swap]
  fns := [{name := "main",ret := u32,body := some (blk [
    letv "answer" u32 (.instance (.function "recurse" [u32] [])
      [.val (.bool true),.val (.nat 42),.val (.nat 7)] [] []),
    .ret (mv "answer") []])}]}

-- The comparison contract is written separately from the symbolic pass.
-- Its certificate returns exactly the fact produced for the actual primitive.
private def comparisonRelation (op : String) (ty : Ty) (a b r : LTerm) : LTerm :=
  let equality := recursiveEq (if ty == .bool then c "Bool" else c "Nat") a b
  let positive := if op == "lt" then
    if ty == .bool then apps (c "And") [recursiveEq (c "Bool") a (c "Bool.false"),recursiveEq (c "Bool") b (c "Bool.true")]
    else apps (c "Nat.le") [.app (c "Nat.succ") a,b]
    else if op == "ne" then .pi equality (c "False") else equality
  let negative := if op == "ne" then equality
    else if op == "lt" && ty != .bool then apps (c "Nat.le") [b,a]
    else .pi positive (c "False")
  -- a/b/r here are closed under the three value binders. A fresh equality
  -- premise precedes either result, so shift their free indices by one.
  let shift (t : LTerm) : LTerm :=
    let rec go (depth : Nat) : LTerm → LTerm
      | .bound i => .bound (if i < depth then i else i+1)
      | .app f a => .app (go depth f) (go depth a)
      | .pi d b => .pi (go depth d) (go (depth+1) b)
      | .lam d b => .lam (go depth d) (go (depth+1) b)
      | t => t
    go 0 t
  apps (c "And") [
    .pi (recursiveEq (c "Bool") r (c "Bool.true")) (shift positive),
    .pi (recursiveEq (c "Bool") r (c "Bool.false")) (shift negative)]

private def comparisonFn (op : String) (ty : Ty) (swapped : Bool := false) : FnDecl :=
  let model := if ty == .bool then c "Bool" else c "Nat"
  let declared := comparisonRelation op ty (.bound (if swapped then 1 else 2)) (.bound (if swapped then 2 else 1)) (.bound 0)
  let actual := comparisonRelation op ty (.bound 2) (.bound 1) (.bound 0)
  {name := "compare",params := [{name := "a",ty,mode := .val},{name := "b",ty,mode := .val}],ret := .bool,
   typedPostcondition := some {
     condition := .lam model (.lam model (.lam (c "Bool") declared)),
     proof := .lam model (.lam model (.lam (c "Bool") (.lam actual (.bound 0))))},
   body := some (blk [letv "answer" .bool (.prim op (.copy (.loc "a")) (.copy (.loc "b"))),
     .ret (.copy (.loc "answer")) []])}

private def comparisonProgram (op : String) (ty : Ty) : Program :=
  let (a,b) : Operand × Operand := if ty == .bool then (.bool false,.bool true) else (.nat 7,.nat 42)
  {fns := [comparisonFn op ty,{name := "main",ret := .bool,body := some (blk [
    letv "answer" .bool (.call "compare" [.val a,.val b] [] []),.ret (mv "answer") []])}]}

private def comparisonTests : List Test :=
  (["lt","eq","ne"].flatMap fun op => [u32,Ty.bool].map fun ty =>
    {name := s!"typed {if ty == .bool then "boolean" else "integer"} {op} comparison supplies its exact relation",
      rule := "core.check.generic",accept := true,prog := comparisonProgram op ty,
      run := some (.returned (if op == "eq" then "false" else "true"))}) ++ [
    {name := "typed integer comparison cannot reverse its ordered arguments",rule := "core.check.generic",accept := false,
      prog := {fns := [comparisonFn "lt" u32 true]}},
    {name := "typed comparison cannot keep a fact for another operand",rule := "core.check.generic",accept := false,
      prog := {fns := [{comparisonFn "lt" u32 with body := some (blk [
        letv "answer" .bool (.prim "lt" (.copy (.loc "a")) (.copy (.loc "a"))),.ret (mv "answer") []])}]}},
    {name := "typed comparison facts survive later operand overwrites",rule := "core.check.generic",accept := true,
      run := some (.returned "true"),
      prog := {fns := [{comparisonFn "lt" u32 with body := some (blk [
        letv "answer" .bool (.prim "lt" (.copy (.loc "a")) (.copy (.loc "b"))),
        .drop (.loc "a"),.assign (.loc "a") (.use (.nat 0)),.ret (mv "answer") []])}] ++ (comparisonProgram "lt" u32).fns.drop 1}},
    {name := "typed comparison uses a replacement value rather than the entry snapshot",rule := "core.check.generic",accept := false,
      prog := {fns := [{comparisonFn "lt" u32 with body := some (blk [
        .drop (.loc "a"),.assign (.loc "a") (.use (.nat 0)),
        letv "answer" .bool (.prim "lt" (.copy (.loc "a")) (.copy (.loc "b"))),.ret (mv "answer") []])}]}},
    {name := "typed comparison does not replace runtime operand type checking",rule := "core.check.generic",accept := false,
      prog := {fns := [{comparisonFn "lt" u32 with body := some (blk [
        letv "answer" .bool (.prim "lt" (.copy (.loc "a")) (.bool true)),.ret (mv "answer") []])}]}}
  ]

private def representationTests : List Test :=
  let unitModel : LTerm := .constant "PUnit" [1]
  let unitEq (a b : LTerm) := [.constant "PUnit" [1],a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let unitIdentity : FnDecl := {
    name := "unitIdentity",params := [{name := "x",mode := .val,ty := .unit}],ret := .unit
    typedPostcondition := some {
      condition := .lam unitModel (.lam unitModel (unitEq (.bound 0) (.bound 1)))
      proof := .lam unitModel ([unitModel,.bound 0].foldl ProofKernel.Term.app (.constant "Eq.refl" [1]))}
    body := some (.ret (mv "x") [])}
  let uncontracted := {identity with typedPostcondition := none}
  let caller := {forwarding with typedPostcondition := some {
    condition := .lam (c "Nat") (.lam (c "Nat") (c "True"))
    proof := .lam (c "Nat") (.lam (c "Nat") (c "True.intro"))}}
  [
    {name := "a shared place return proves the model of the selected value",rule := "core.check.accessor-def",
      accept := true,prog := borrowedIdentity true,run := some (.returned "42")},
    {name := "a shared place return cannot promise a different model",rule := "core.check.accessor-def",
      accept := false,prog := borrowedIdentity false},
    {name := "unit runtime results have a genuine logical singleton model",rule := "logic.capture",accept := true,
      prog := {fns := [unitIdentity,{name := "main",ret := .unit,body := some (blk [
        letv "answer" .unit (.call "unitIdentity" [.val .unit] [] []),.ret (mv "answer") []])}]},
      run := some (.returned "()")},
    {name := "an empty unit contract still checks its proof",rule := "logic.theory",accept := true,
      prog := {fns := [{name := "main",ret := .unit,body := some (.ret .unit []),typedPostcondition := some {
        condition := .lam unitModel (c "True"),proof := c "True.intro"}}]},run := some (.returned "()")},
    {name := "unit cannot make an unproved proposition true",rule := "logic.theory",accept := false,
      prog := {fns := [{name := "main",ret := .unit,body := some (.ret .unit []),typedPostcondition := some {
        condition := .lam unitModel (c "False"),proof := c "True.intro"}}]}},
    {name := "unit instantiates the ordinary generic model telescope",rule := "core.check.generic",accept := true,
      prog := {genericFns := [genericIdentity],fns := [{name := "main",ret := .unit,body := some (blk [
        letv "answer" .unit (.instance (.function "genericIdentity" [.unit] []) [.val .unit] [] []),
        .ret (mv "answer") []])}]},run := some (.returned "()")},
    {name := "an uncontracted scalar call supplies only an arbitrary result",rule := "core.check.call",accept := true,
      prog := {(program caller) with fns := uncontracted :: (program caller).fns},run := some (.returned "42")},
    {name := "an uncontracted call cannot expose its implementation equation",rule := "core.check.call",accept := false,
      prog := {fns := [uncontracted,{forwarding with typedPostcondition := some {
        condition := identity.typedPostcondition.get!.condition,
        proof := .lam (c "Nat") (.lam (c "Nat") (refl (.bound 0)))}}]}},
    {name := "an uncontracted call cannot invent a guarantee binder",rule := "core.check.call",accept := false,
      prog := {fns := [uncontracted,forwarding]}}
  ]

private def entryRangeTests : List Test :=
  let natType := c "Nat"
  let inByte := fun x => apps (c "Nat.le") [x,nat 255]
  let checked (ty : Ty) (positions : List Nat) : FnDecl := {
    name := "checked"
    params := [{name := "x",mode := .val,ty}]
    ret := ty
    typedPostcondition := some {
      entryRangeParameters := positions
      condition := .lam natType (.lam natType (inByte (.bound 0)))
      proof := .lam natType (.lam (inByte (.bound 0)) (.bound 0))}
    body := some (.ret (mv "x") [])}
  [
    {name := "typed entry range follows from a physical byte parameter",rule := "logic.capture",
      accept := true,prog := {fns := [checked (.int 8) [0],{
        name := "main",ret := .int 8,body := some (blk [
          letv "answer" (.int 8) (.call "checked" [.val (.integer 8 false 42)] [] []),.ret (mv "answer") []])}]},
      run := some (.returned "42")},
    {name := "a wider parameter does not prove a byte entry range",rule := "logic.capture",
      accept := false,prog := {fns := [checked (.int 16) [0]]}},
    {name := "a certificate cannot select a nonexistent entry range parameter",rule := "logic.capture",
      accept := false,prog := {fns := [checked (.int 8) [1]]}},
    {name := "a certificate cannot duplicate an entry range parameter",rule := "logic.capture",
      accept := false,prog := {fns := [checked (.int 8) [0,0]]}}
  ]

private def recordEntryRangeTests : List Test :=
  let ty := Ty.named "EntryRecord"
  let byte := Ty.int 8
  let wide := Ty.int 16
  let structureOnly : Program := {
    structs := [{name := "EntryRecord",plain := true,fields := [("wide",wide),("other",byte),("byte",byte)]}]}
  match do
    let model ← RuntimeModel.type structureOnly [] ty
    let (shape,domains) ← RuntimeModel.structModel structureOnly [] ty
    let projection ← RuntimeModel.project domains (RuntimeModel.marker shape.origin).1 (.bound 0) 2
    pure (model,projection) with
  | .error reason => panic! reason
  | .ok (model,projection) =>
    let inByte := fun x => apps (c "Nat.le") [x,nat 255]
    let read (path : List Nat) : FnDecl := {
      name := "read",params := [{name := "row",mode := .shr,ty}],ret := byte
      body := some (.ret (.copy (.field "row" "byte")) [])
      typedPostcondition := some {
        entryRangeFields := [(0,path)]
        condition := .lam model (.lam (c "Nat") (inByte (.bound 0)))
        proof := .lam model (.lam (inByte projection) (.bound 0))}}
    [
      {name := "typed entry bounds follow the selected record field",rule := "logic.capture",
        accept := true,run := some (.returned "42"),
        prog := {structureOnly with fns := [read [2], mainFn byte [
          letv "row" ty (.struct "EntryRecord" [
            ("wide",.integer 16 false 256),("other",.integer 8 false 1),("byte",.integer 8 false 42)]),
          letv "result" byte (.call "read" [.shr (.loc "row")] [] []),.ret (mv "result") []]]}},
      {name := "another record field cannot establish an entry bound",rule := "logic.capture",
        accept := false,prog := {structureOnly with fns := [read [1]]}},
      {name := "entry range paths cannot select a nonexistent field",rule := "logic.capture",
        accept := false,prog := {structureOnly with fns := [read [3]]}}
    ]

private def variantEntryRangeTests : List Test :=
  let byte := Ty.int 8
  let ty := Ty.named "EntryPacket"
  let shape : Program := {
    enums := [{name := "EntryPacket",plain := true,variants := [("Read",[byte,byte]),("Write",[byte])]}]}
  let read : FnDecl := {
    name := "read",params := [{name := "packet",mode := .shr,ty}],ret := .unit
    body := some (.ret .unit [])}
  let selection : List (List EnumRangeField) := [[.direct 0],[]]
  let seed : Proverb.TypedPostcondition := {
    condition := c "True"
    proof := c "True.intro"
    entryRangeVariants := [(0,selection)]}
  match do
    let model ← RuntimeModel.type shape [] ty
    let some expected ← TypedPostcondition.entryRangePremise shape [] read seed
      | throw "expected a packet range"
    return (model,expected) with
  | .error reason => panic! reason
  | .ok (model,expected) =>
    let checked (positions : List (List EnumRangeField)) : FnDecl := {read with
      typedPostcondition := some {
        entryRangeVariants := [(0,positions)]
        condition := .lam model (.lam (.constant "PUnit" [1]) (RuntimeModel.shift 1 expected))
        proof := .lam model (.lam expected (.bound 0))}}
    [
      {name := "typed entry bounds follow the selected enum payload",rule := "logic.capture",
        accept := true,run := some (.returned "42"),
        prog := {shape with fns := [checked selection,mainFn u32 [
          letv "read" ty (.enum "EntryPacket" "Read" [.integer 8 false 255,.integer 8 false 0]),
          letv "write" ty (.enum "EntryPacket" "Write" [.integer 8 false 42]),
          letv "r" .unit (.call "read" [.shr (.loc "read")] [] []),
          letv "w" .unit (.call "read" [.shr (.loc "write")] [] []),
          .ret (.nat 42) []]]}},
      {name := "an enum sibling field cannot establish the selected entry bound",rule := "logic.capture",
        accept := false,prog := {shape with fns := [checked [[.direct 1],[]]]}},
      {name := "another enum variant cannot establish the selected entry bound",rule := "logic.capture",
        accept := false,prog := {shape with fns := [checked [[],[.direct 0]]]}},
      {name := "entry ranges cannot select a nonexistent enum payload",rule := "logic.capture",
        accept := false,prog := {shape with fns := [checked [[.direct 2],[]]]}}
    ]

private def nestedVariantEntryRangeTests : List Test :=
  let byte := Ty.int 8
  let row := Ty.named "EntryRow"
  let ty := Ty.named "NestedPacket"
  let shape : Program := {
    structs := [{name := "EntryRow",plain := true,fields := [("other",byte),("byte",byte)]}]
    enums := [{name := "NestedPacket",plain := true,variants := [("Read",[row,byte]),("Empty",[])]}]}
  let read : FnDecl := {
    name := "read",params := [{name := "packet",mode := .shr,ty}],ret := .unit
    body := some (.ret .unit [])}
  let selected : List (List EnumRangeField) := [[.nested [0,1]],[]]
  let certificate (positions : List (List EnumRangeField)) : Proverb.TypedPostcondition :=
    {condition := c "True", proof := c "True.intro", entryRangeVariants := [(0,positions)]}
  match do
    let model ← RuntimeModel.type shape [] ty
    let some expected ← TypedPostcondition.entryRangePremise shape [] read (certificate selected)
      | throw "expected a nested packet range"
    return (model,expected) with
  | .error reason => panic! reason
  | .ok (model,expected) =>
    let checked (positions : List (List EnumRangeField)) : FnDecl :=
      {read with typedPostcondition := some {(certificate positions) with
        condition := .lam model (.lam (.constant "PUnit" [1]) (RuntimeModel.shift 1 expected))
        proof := .lam model (.lam expected (.bound 0))}}
    [
      {name := "typed entry bounds follow the selected enum record field", rule := "logic.capture",
        accept := true, run := some (.returned "42"),
        prog := {shape with fns := [checked selected,mainFn u32 [
          letv "row" row (.struct "EntryRow" [("other",.integer 8 false 0),("byte",.integer 8 false 42)]),
          letv "read" ty (.enum "NestedPacket" "Read" [mv "row",.integer 8 false 255]),
          letv "empty" ty (.enum "NestedPacket" "Empty" []),
          letv "r" .unit (.call "read" [.shr (.loc "read")] [] []),
          letv "e" .unit (.call "read" [.shr (.loc "empty")] [] []),
          .ret (.nat 42) []]]}},
      {name := "another enum record field cannot establish the selected entry bound", rule := "logic.capture",
        accept := false, prog := {shape with fns := [checked [[.nested [0,0]],[]]]}},
      {name := "enum record range paths cannot select a nonexistent field", rule := "logic.capture",
        accept := false, prog := {shape with fns := [checked [[.nested [0,2]],[]]]}}
    ]

private def callResultRangeTests : List Test :=
  let byte := Ty.int 8
  let ty := Ty.named "CallPacket"
  let shape : Program := {
    enums := [{name := "CallPacket",plain := true,variants := [("Read",[byte,byte]),("Empty",[])]}]}
  let make : FnDecl := {
    name := "make", ret := ty
    body := some (blk [
      letv "value" ty (.enum "CallPacket" "Read" [.integer 8 false 255,.integer 8 false 1]),
      .ret (mv "value") []])}
  let returnCall : FnDecl := {
    name := "return_call", ret := ty
    body := some (blk [
      letv "packet" ty (.call "make" [] [] []),
      .ret (mv "packet") []])}
  let selection : List (List EnumRangeField) := [[.direct 0],[]]
  let seed : Proverb.TypedPostcondition := {
    condition := c "True", proof := c "True.intro", entryRangeVariants := [(0,selection)]}
  match do
    let model ← RuntimeModel.type shape [] ty
    let formal : FnDecl := {returnCall with params := [{name := "packet",mode := .val,ty}]}
    let some expected ← TypedPostcondition.entryRangePremise shape [] formal seed
      | throw "expected a call result range"
    return (model,expected) with
  | .error reason => panic! reason
  | .ok (model,expected) =>
    let checked (positions : List (String × List (List EnumRangeField))) : FnDecl :=
      {returnCall with typedPostcondition := some {
        condition := .lam model expected
        proof := .lam model (.lam expected (.bound 0))
        callResultRangeVariants := positions}}
    [
      {name := "typed ranges describe opaque enum call results", rule := "logic.capture",
        accept := true, run := some (.returned "42"),
        prog := {shape with fns := [make,checked [("packet",selection)],mainFn u32 [
          letv "packet" ty (.call "return_call" [] [] []),
          .ret (.nat 42) []]]}},
      {name := "an opaque call result needs its own range evidence", rule := "logic.capture",
        accept := false, prog := {shape with fns := [make,checked []]}},
      {name := "a call result sibling cannot establish the selected range", rule := "logic.capture",
        accept := false, prog := {shape with fns := [make,checked [("packet",[[.direct 1],[]])]]}}
    ]

private def callFieldRangeTests : List Test :=
  let byte := Ty.int 8
  let wide := Ty.int 16
  let leaf := Ty.named "ResultLeaf"
  let row := Ty.named "ResultRow"
  let shape : Program := {
    structs := [
      {name := "ResultLeaf",plain := true,fields := [("sibling",byte),("value",byte)]},
      {name := "ResultRow",plain := true,fields := [("leaf",leaf),("count",wide)]}]}
  let make (ty : Ty) (body : Stmt) : FnDecl := {name := "make", ret := ty, body := some body}
  let recordMake := make row (blk [
    letv "leaf" leaf (.struct "ResultLeaf" [("sibling",.integer 8 false 1),("value",.integer 8 false 255)]),
    letv "row" row (.struct "ResultRow" [("leaf",mv "leaf"),("count",.integer 16 false 256)]),
    .ret (mv "row") []])
  let range (ty : Ty) (path : List Nat) : Except String LTerm := do
    let formal : FnDecl := {name := "formal", params := [{name := "value",mode := .val,ty}], ret := ty}
    let seed : Proverb.TypedPostcondition := {
      condition := c "True", proof := c "True.intro",
      entryRangeParameters := if path.isEmpty then [0] else [],
      entryRangeFields := if path.isEmpty then [] else [(0,path)]}
    let some expected ← TypedPostcondition.entryRangePremise shape [] formal seed
      | throw "expected a call field range"
    return expected
  match do
    let scalar ← range byte []
    let field ← range row [0,1]
    let rowModel ← RuntimeModel.type shape [] row
    return (scalar,field,rowModel) with
  | .error reason => panic! reason
  | .ok (scalar,field,rowModel) =>
    let checked (ty : Ty) (model expected : LTerm) (path : List Nat) : FnDecl := {
      name := "return_call", ret := ty
      body := some (blk [letv "value" ty (.call "make" [] [] []), .ret (mv "value") []])
      typedPostcondition := some {
        condition := .lam model expected
        proof := .lam model (.lam expected (.bound 0))
        callResultRangeFields := [("value",[path])]}}
    [
      {name := "typed ranges describe opaque scalar call results", rule := "logic.capture",
        accept := true, run := some (.returned "42"),
        prog := {fns := [make byte (.ret (.integer 8 false 42) []),checked byte (c "Nat") scalar [],
          mainFn byte [letv "value" byte (.call "return_call" [] [] []), .ret (mv "value") []]]}},
      {name := "a wider scalar call result does not prove a byte range", rule := "logic.capture",
        accept := false, prog := {fns := [
          make wide (.ret (.integer 16 false 256) []),checked wide (c "Nat") scalar []]}},
      {name := "typed ranges describe fields of opaque record call results", rule := "logic.capture",
        accept := true, run := some (.returned "42"),
        prog := {shape with fns := [recordMake,checked row rowModel field [0,1],mainFn u32 [
          letv "row" row (.call "return_call" [] [] []),
          .ret (.nat 42) []]]}},
      {name := "a record call result sibling cannot establish the selected range", rule := "logic.capture",
        accept := false, prog := {shape with fns := [recordMake,checked row rowModel field [0,0]]}}
    ]

private def callFinalRangeTests : List Test :=
  let byte := Ty.int 8
  let wide := Ty.int 16
  let natType := c "Nat"
  let fill : FnDecl := {
    name := "fill",ret := byte
    params := [{name := "n",mode := .mut,ty := byte},{name := "w",mode := .mut,ty := wide}]
    body := some (blk [
      .drop (.loc "n"), .assign (.loc "n") (.use (.integer 8 false 42)),
      .drop (.loc "w"), .assign (.loc "w") (.use (.integer 16 false 256)),
      .ret (.integer 8 false 1) []])}
  let (_,range) := RuntimeModel.integerSnapshot 8 false
  let checked (finals results : List (String × List (List Nat))) : FnDecl := {
    name := "checked",ret := byte
    body := some (blk [
      letv "wide" wide (.use (.integer 16 false 0)),
      letv "byte" byte (.use (.integer 8 false 0)),
      letv "result" byte (.call "fill" [.mut (.loc "byte"),.mut (.loc "wide")] [] []),
      .ret (mv "byte") []])
    typedPostcondition := some {
      condition := .lam natType (.app range (.bound 0))
      proof := .lam natType (.lam natType (.lam natType (.lam (.app range (.bound 2)) (.bound 0))))
      callFinalRangeFields := finals
      callResultRangeFields := results}}
  [
    {name := "typed ranges follow the mutable final in formal order", rule := "logic.capture",
      accept := true, run := some (.returned "42"),
      prog := {fns := [fill,checked [("byte",[[]])] [],
        mainFn byte [letv "n" byte (.call "checked" [] [] []), .ret (mv "n") []]]}},
    {name := "a wider mutable final cannot establish a byte final range", rule := "logic.capture",
      accept := false, prog := {fns := [fill,checked [("wide",[[]])] []]}},
    {name := "a call result cannot establish a mutable final range", rule := "logic.capture",
      accept := false, prog := {fns := [fill,checked [] [("result",[[]])]]}}
  ]

private def guardedSnapshotContracts : List Test :=
  let byte := Ty.int 8
  let natType := c "Nat"
  let (_,range) := RuntimeModel.integerSnapshot 8 false
  let entryRange := ProofKernel.Term.app range (.bound 2)
  let finalRange := ProofKernel.Term.app range (.bound 1)
  let guard := apps (c "And") [entryRange,finalRange]
  let rangeUnderGuard := fun i => ProofKernel.Term.app range (.bound i)
  let witness := ProofKernel.Term.constant "PSigma.mk" [1,0]
  let snapshotType := apps (.constant "PSigma" [1,0]) [natType,range]
  let entrySnapshot := apps witness [natType,range,.bound 3,
    apps (c "And.left") [rangeUnderGuard 3,rangeUnderGuard 2,.bound 0]]
  let finalSnapshot := apps witness [natType,range,.bound 2,
    apps (c "And.right") [rangeUnderGuard 3,rangeUnderGuard 2,.bound 0]]
  let proposition := apps (.constant "Eq" [1]) [snapshotType,entrySnapshot,finalSnapshot]
  let unitType := ProofKernel.Term.constant "PUnit" [1]
  let condition := ProofKernel.Term.lam natType (.lam natType (.lam unitType (.pi guard proposition)))
  let modelRange := rangeUnderGuard 0
  let sameRange := apps (c "And") [modelRange,modelRange]
  let original := rangeUnderGuard 1
  let saved := apps witness [natType,range,.bound 1,
    apps (c "And.left") [original,original,.bound 0]]
  let proof := ProofKernel.Term.lam natType (.lam sameRange (apps (.constant "Eq.refl" [1]) [snapshotType,saved]))
  let checked (body : Stmt) : FnDecl := {
    name := "keep",params := [{name := "byte",mode := .mut,ty := byte}],ret := .unit
    body := some body,typedPostcondition := some {condition,proof}}
  let main := mainFn byte [
    letv "byte" byte (.use (.integer 8 false 42)),
    letv "unit" .unit (.call "keep" [.mut (.loc "byte")] [] []),
    .ret (mv "byte") []]
  [
    {name := "a contract relates entry and final integer snapshots", rule := "logic.capture",
      accept := true,run := some (.returned "42"),
      prog := {fns := [checked (.ret .unit []),main]}},
    {name := "an entry snapshot cannot certify a changed final", rule := "logic.capture",
      accept := false,prog := {fns := [checked (blk [
        .drop (.loc "byte"), .assign (.loc "byte") (.use (.integer 8 false 255)),
        .ret .unit []])]}}
  ]

private def guardedRecordSnapshotContracts : List Test :=
  let byte := Ty.int 8
  let leaf := Ty.named "ContractLeaf"
  let row := Ty.named "ContractRow"
  let declarations : Program := {structs := [
    {name := "ContractLeaf",plain := true,fields := [("byte",byte),("flag",.bool)]},
    {name := "ContractRow",plain := true,fields := [("leaf",leaf)]}]}
  let (_,range) := RuntimeModel.integerSnapshot 8 false
  let projectFields (ty : Ty) (value : LTerm) (index : Nat) : Except String LTerm := do
    let (shape,fields) ← RuntimeModel.structModel declarations [] ty
    RuntimeModel.project fields (RuntimeModel.marker shape.origin).1 value index
  let byteValue (value : LTerm) : Except String LTerm := do
    projectFields leaf (← projectFields row value 0) 0
  let rangeFor (value : LTerm) : Except String LTerm := do
    return .app range (← byteValue value)
  let capture (value evidence : LTerm) : Except String LTerm := do
    let byteModel ← byteValue value
    let flag ← projectFields leaf (← projectFields row value 0) 1
    let byteType ← RuntimeModel.snapshotType declarations byte
    let leafType ← RuntimeModel.snapshotType declarations leaf
    let image := apps (.constant "PSigma.mk" [1,0]) [c "Nat",range,byteModel,evidence]
    let (leafTail,leafMarker) := RuntimeModel.marker {name := "ContractLeaf"}
    let (rowTail,rowMarker) := RuntimeModel.marker {name := "ContractRow"}
    let leafImage ← RuntimeModel.productValue [byteType,c "Bool"] leafTail [image,flag] leafMarker
    RuntimeModel.productValue [leafType] rowTail [leafImage] rowMarker
  match do
    let model ← RuntimeModel.type declarations [] row
    let snapshot ← RuntimeModel.snapshotType declarations row
    let guard := apps (c "And") [← rangeFor (.bound 2),← rangeFor (.bound 1)]
    let entry ← rangeFor (.bound 3)
    let final ← rangeFor (.bound 2)
    let old ← capture (.bound 3) (apps (c "And.left") [entry,final,.bound 0])
    let new ← capture (.bound 2) (apps (c "And.right") [entry,final,.bound 0])
    let eq := apps (.constant "Eq" [1]) [snapshot,old,new]
    let condition : LTerm := .lam model (.lam model (.lam (.constant "PUnit" [1]) (.pi guard eq)))
    let oldRange ← rangeFor (.bound 0)
    let proofPremise := apps (c "And") [oldRange,oldRange]
    let oldRangeUnderProof ← rangeFor (.bound 1)
    let agreed ← capture (.bound 1) (apps (c "And.left") [oldRangeUnderProof,oldRangeUnderProof,.bound 0])
    let proof : LTerm := .lam model (.lam proofPremise (apps (.constant "Eq.refl" [1]) [snapshot,agreed]))
    pure (condition,proof) with
  | .error reason => panic! reason
  | .ok (condition,proof) =>
    let checked (body : Stmt) : FnDecl := {
      name := "keep_record",params := [{name := "row",mode := .mut,ty := row}],ret := .unit,
      body := some body,typedPostcondition := some {condition,proof}}
    [
      {name := "a contract relates whole entry and final record snapshots",rule := "logic.capture",
        accept := true,run := some (.returned "42"),prog := {declarations with fns := [
          checked (.ret .unit []),mainFn u32 [
            letv "leaf" leaf (.struct "ContractLeaf" [("byte",.integer 8 false 42),("flag",.bool false)]),
            letv "row" row (.struct "ContractRow" [("leaf",mv "leaf")]),
            letv "unit" .unit (.call "keep_record" [.mut (.loc "row")] [] []),.ret (.nat 42) []]]}},
      {name := "a record entry snapshot cannot certify a changed nested final field",rule := "logic.capture",
        accept := false,prog := {declarations with fns := [checked (blk [
          letv "leaf" leaf (.struct "ContractLeaf" [("byte",.integer 8 false 255),("flag",.bool false)]),
          .drop (.loc "row"),.assign (.loc "row") (.struct "ContractRow" [("leaf",mv "leaf")]),
          .ret .unit []])]}}
    ]

private def guardedEnumSnapshotContracts : List Test :=
  let byte := Ty.int 8
  let packet := Ty.named "ContractPacket"
  let declarations : Program := {enums := [
    {name := "ContractPacket",plain := true,variants := [("Read",[byte]),("Empty",[])]}]}
  let unit := ProofKernel.Term.constant "PUnit" [1]
  let (_,range) := RuntimeModel.integerSnapshot 8 false
  match do
    let (shape,domains) ← RuntimeModel.enumModel declarations [] packet
    let (snapshotShape,images) ← RuntimeModel.enumSnapshot declarations packet
    let model ← RuntimeModel.type declarations [] packet
    let snapshot ← RuntimeModel.snapshotType declarations packet
    let payload := EnumModel.payloadType domains
    let imagePayload := EnumModel.payloadType images
    let (marker,tail) := RuntimeModel.marker snapshotShape.origin
    let readRange := ProofKernel.Term.lam (c "Nat") (.app range (.bound 0))
    let guard (data : LTerm) := EnumModel.selectProposition domains [readRange,c "True"] data
    let unpack (value : LTerm) :=
      RuntimeModel.project [payload] (RuntimeModel.marker shape.origin).1 value 0
    let required (value : LTerm) : Except String LTerm := do
      guard (← unpack value)
    let image (variant : Nat) (fields : List LTerm) : Except String LTerm := do
      RuntimeModel.productValue [imagePayload] marker
        [← EnumModel.payloadValue images variant fields] tail
    let readImage := apps (.constant "PSigma.mk" [1,0]) [c "Nat",range,.bound 1,.bound 0]
    let read := ProofKernel.Term.lam (c "Nat") (.lam (.app range (.bound 0)) (← image 0 [readImage]))
    let empty := ProofKernel.Term.lam (c "True") (← image 1 [])
    let motive := ProofKernel.Term.lam payload (.pi (← guard (.bound 0)) snapshot)
    let capture (value evidence : LTerm) : Except String LTerm := do
      let convert ← LogicalEnumElimination.eliminate 1 domains motive [read,empty] (← unpack value)
      pure (.app convert evidence)
    let pre := apps (c "And") [← required (.bound 2),← required (.bound 1)]
    let oldRange ← required (.bound 3)
    let newRange ← required (.bound 2)
    let old ← capture (.bound 3) (apps (c "And.left") [oldRange,newRange,.bound 0])
    let new ← capture (.bound 2) (apps (c "And.right") [oldRange,newRange,.bound 0])
    let conclusion := apps (.constant "Eq" [1]) [snapshot,old,new]
    let condition := ProofKernel.Term.lam model (.lam model (.lam unit (.pi pre conclusion)))
    let keptRange ← required (.bound 0)
    let keptProof := apps (c "And.left") [← required (.bound 1),← required (.bound 1),.bound 0]
    let kept ← capture (.bound 1) keptProof
    let proof := ProofKernel.Term.lam model (.lam (apps (c "And") [keptRange,keptRange])
      (apps (.constant "Eq.refl" [1]) [snapshot,kept]))
    pure (condition,proof) with
  | .error reason => panic! reason
  | .ok (condition,proof) =>
    let checked (body : Stmt) : FnDecl := {
      name := "keep_packet",params := [{name := "packet",mode := .mut,ty := packet}],ret := .unit,
      body := some body,typedPostcondition := some {condition,proof}}
    [
      {name := "a contract relates whole entry and final enum snapshots",rule := "logic.capture",
        accept := true,run := some (.returned "42"),prog := {declarations with fns := [
          checked (.ret .unit []),mainFn u32 [
            letv "packet" packet (.enum "ContractPacket" "Read" [.integer 8 false 42]),
            letv "unit" .unit (.call "keep_packet" [.mut (.loc "packet")] [] []),.ret (.nat 42) []]]}},
      {name := "an enum entry snapshot cannot certify a different final variant",rule := "logic.capture",
        accept := false,prog := {declarations with fns := [checked (blk [
          .drop (.loc "packet"),.assign (.loc "packet") (.enum "ContractPacket" "Empty" []),
          .ret .unit []])]}}
    ]

private def abstractEntrySnapshotTests : List Test :=
  let ty := Ty.param "T"
  let checked (compareOther : Bool) (groups : List (List Nat)) : GenericFnDecl :=
    let assertion : LTerm := .letE
      (apps (.constant "Eq" [1]) [.bound 2,.bound 1,.bound (if compareOther then 0 else 1)])
      (apps (.constant "Eq.refl" [1]) [.bound 2,.bound 1]) (c "True.intro")
    let domains : List LTerm := [.sort 1,.bound 0,.bound 1,.sort 1,.bound 0,.bound 1]
    {
    parameters := [{name := "T"}]
    definition := {
      name := "inspect_both", ret := .unit
      params := [{name := "x",mode := .shr,ty},{name := "y",mode := .shr,ty}]
      body := some (.ret .unit [])
      typedPostcondition := some {
        models := [ty], entrySnapshotGroups := groups.map (·.map fun i => ⟨i,[],none⟩)
        condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (.lam (.constant "PUnit" [1]) (c "True"))))
        proof := domains.foldr ProofKernel.Term.lam assertion }}}
  let main := mainFn u32 [
    letv "a" u32 (.use (.nat 42)), letv "b" u32 (.use (.nat 7)),
    letv "unit" .unit (.instance (.function "inspect_both" [u32] []) [.shr (.loc "a"),.shr (.loc "b")] [] []),
    .ret (.nat 42) []]
  [
    {name := "an erased body proof quantifies over its generic entry snapshots",rule := "logic.capture",
      accept := true,run := some (.returned "42"),prog := {genericFns := [checked false [[0,1]]],fns := [main]}},
    {name := "different generic entry arguments do not share a snapshot",rule := "logic.capture",
      accept := false,prog := {genericFns := [checked true [[0,1]]]}},
    {name := "a repeated formal does not supply another entry snapshot",rule := "logic.capture",
      accept := false,prog := {genericFns := [checked false [[0,0]]]}}
  ]

private def entryRecordSnapshotCase (groups : List (List EntrySnapshotPlace)) (swap : Bool) : Program :=
  let parameter := Ty.param "T"
  let inner := Ty.apply "SnapshotPair" [parameter] []
  let outer := Ty.apply "SnapshotEntry" [parameter] []
  let parameters : List TypeParameter := [{name := "T"}]
  let program : Program := {genericStructs := [
    {parameters,definition := {name := "SnapshotPair",fields := [("left",parameter),("right",parameter),("code",.int 8)]}},
    {parameters,definition := {name := "SnapshotEntry",fields := [("inner",inner)]}}]}
  match RuntimeModel.type program [("T",.bound 0)] outer,
      RuntimeModel.type program [("T",.bound 1)] outer with
  | .error reason, _ | _, .error reason => panic! reason
  | .ok model, .ok secondModel =>
    let assertion : LTerm := .letE
      (apps (.constant "Eq" [1]) [.bound 2,.bound 1,.bound (if swap then 0 else 1)])
      (apps (.constant "Eq.refl" [1]) [.bound 2,.bound 1]) (c "True.intro")
    let domains : List LTerm := [.sort 1, model, secondModel, .sort 1, .bound 0, .bound 1]
    {program with genericFns := [{parameters,definition := {
      name := "inspect_fields",ret := .unit,
      params := [{name := "x",mode := .shr,ty := outer},{name := "y",mode := .shr,ty := outer}],
      body := some (.ret .unit []), typedPostcondition := some {
        models := [parameter],entrySnapshotGroups := groups,
        condition := .lam (.sort 1) (.lam model (.lam secondModel
          (.lam (.constant "PUnit" [1]) (c "True")))),
        proof := domains.foldr ProofKernel.Term.lam assertion}}}]}

def generatedEntryRecordSnapshot (seed : Nat) : Program × Bool :=
  let first : EntrySnapshotPlace := ⟨0,[0,seed / 5 % 2],none⟩
  let second := match seed % 5 with
    | 2 => first
    | 3 => ⟨1,[0,3],none⟩
    | 4 => ⟨1,[0,2],none⟩
    | _ => ⟨1,[0,seed / 10 % 2],none⟩
  (entryRecordSnapshotCase [[first,second]] (seed % 5 == 1),seed % 5 == 0)

def generatedEntryRecordSnapshotChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (program,expected) := generatedEntryRecordSnapshot seed
    (checkProgram program (some env)).isOk == expected

private def entryRecordSnapshotTests : List Test :=
  ["an entry record snapshot group accepts nested field positions",
   "entry record snapshot values for two formals cannot be swapped",
   "an entry record snapshot group cannot repeat one path",
   "an entry record snapshot group cannot name an absent field",
   "an entry record snapshot group cannot merge different field types"].zipIdx |>.map fun (name,i) =>
    let (prog,accept) := generatedEntryRecordSnapshot i
    let prog := if accept then {prog with fns := [mainFn u32 [.ret (.nat 42) []]]} else prog
    {name,rule := "logic.capture",prog,accept,run := if accept then some (.returned "42") else none}

def generatedEntryEnumSnapshot (seed : Nat) : Program × Bool :=
  let param := Ty.param "T"
  let packet := Ty.apply "EntryPacket" [param] []
  let parameters : List TypeParameter := [{name := "T"}]
  let program : Program := {genericEnums := [{parameters,definition := {
    name := "EntryPacket",variants := [("Read",[param]),("Write",[param]),("Empty",[])]}}]}
  let position := seed / 5 % 2
  let variant := seed / 10 % 2
  let withRange := seed / 20 % 2 == 1
  let offset := if withRange then 2 else 0
  let metadata : EntrySnapshotPlace := match seed % 5 with
    | 1 => ⟨1-position,[0],some variant⟩
    | 2 => ⟨position,[0],some (1-variant)⟩
    | 3 => ⟨position,[0],some 2⟩
    | 4 => ⟨position,[1],some variant⟩
    | _ => ⟨position,[0],some variant⟩
  match do
    let first ← RuntimeModel.type program [("T",.bound 0)] packet
    let second ← RuntimeModel.type program [("T",.bound 1)] packet
    -- The witness is under model, two raw arguments, carrier and a payload.
    let abstractType : LTerm := .bound (4+offset)
    let variants := [[abstractType],[abstractType],[]]
    let rawType := EnumModel.payloadType variants
    let markerType := (RuntimeModel.marker {name := "EntryPacket",arguments := [abstractType]}).1
    let root : LTerm := .bound (3-position+offset)
    let tail ← RuntimeModel.suffix [rawType] markerType root 1
    let payload ← EnumModel.payloadValue variants variant [.bound 0]
    let inj ← RuntimeModel.productValue [rawType] markerType [payload] tail
    let guard := apps (.constant "Eq" [1]) [RuntimeModel.productType [rawType] markerType,root,inj]
    let witness : LTerm := .pi (.bound (3+offset)) (.pi guard (.bound 2))
    let inputs := [ProofKernel.Term.sort 1,first,second] ++ (if withRange then [c "Nat"] else [])
    let condition := inputs.foldr ProofKernel.Term.lam (.lam (.constant "PUnit" [1]) (c "True"))
    let range := if withRange then [ProofKernel.Term.app (RuntimeModel.integerSnapshot 8 false).2 (.bound 0)] else []
    let proof := (inputs ++ range ++ [ProofKernel.Term.sort 1,witness]).foldr ProofKernel.Term.lam (c "True.intro")
    let params : List Param := [{name := "x",mode := .shr,ty := packet},{name := "y",mode := .shr,ty := packet}]
    let byte : Param := {name := "byte",mode := .val,ty := .int 8}
    let params := params ++ (if withRange then [byte] else [])
    return {program with genericFns := [{parameters,definition := {
      name := "inspect_enum",ret := .unit,body := some (.ret .unit []),
      params, typedPostcondition := some {
        models := [param], entrySnapshotGroups := [[metadata]],
        entryRangeParameters := if withRange then [2] else [],condition,proof}}}]} with
  | .ok program => (program,seed % 5 == 0)
  | .error reason => panic! reason

def generatedEntryEnumSnapshotChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (program,expected) := generatedEntryEnumSnapshot seed
    (checkProgram program (some env)).isOk == expected

private def entryEnumSnapshotTests : List Test :=
  ["an entry enum snapshot witness takes the selected parameter guard",
   "an entry enum snapshot witness rejects a different parameter guard",
   "an entry enum snapshot witness rejects a different variant guard",
   "an entry enum snapshot witness rejects a fieldless payload",
   "an entry enum snapshot witness rejects an absent payload field"].zipIdx ++
   [("an entry enum snapshot witness uses the entry after a range binder",20)] |>.map fun (name,i) =>
    let (prog,accept) := generatedEntryEnumSnapshot i
    let prog := if accept then {prog with fns := [mainFn u32 [.ret (.nat 42) []]]} else prog
    {name,rule := "logic.capture",prog,accept,run := if accept then some (.returned "42") else none}

private def matchedEntrySnapshot (fault position selected : Nat) : Except String Program := do
  let (program, _) := generatedEntryEnumSnapshot (position*5+selected*10)
  let some fn := program.genericFns.head? | throw "missing generic enum inspection"
  let some post := fn.definition.typedPostcondition | throw "missing entry witness"
  let packet := Ty.apply "EntryPacket" [.param "T"] []
  let release := blk [.release "item",retU]
  let arms := Arms.cons "Read" ["item"] release (.cons "Write" ["item"] release (.cons "Empty" [] retU .nil))
  -- Model, two parameters, snapshot type, then the selected entry witness.
  let matched := if fault == 1 then 1-position else position
  let actual : LTerm := .bound (3-matched)
  let branches ← EnumBranch.derive program [("T",.bound 4)] packet actual arms (some .shareBound)
  let eqConstant := ProofKernel.Term.constant "Eq" [1]
  let eq := fun ty a b => apps eqConstant [ty,a,b]
  let refl := fun ty a => apps (.constant "Eq.refl" [1]) [ty,a]
  let certificates ← branches.zipIdx.mapM fun (branch,variant) => do
    let assertion ← if variant == (if fault == 2 then 1-selected else selected) then do
      let .app (.app (.app _ model) root) canonical := RuntimeModel.shift 1 branch.equation
        | throw "missing selected constructor equation"
      let variants : List (List LTerm) := [[.bound 6],[.bound 6],[]]
      let rawType := EnumModel.payloadType variants
      let tailType := (RuntimeModel.marker {name := "EntryPacket",arguments := [.bound 6]}).1
      let payload ← EnumModel.payloadValue variants variant [.bound 1]
      let observed (value : LTerm) (depth : Nat) : Except String LTerm := do
        let raw := RuntimeModel.shift depth rawType
        let tail := RuntimeModel.shift depth tailType
        let marker ← RuntimeModel.suffix [raw] tail value 1
        RuntimeModel.productValue [raw] tail [RuntimeModel.shift depth payload] marker
      let rawConstructor ← observed root 0
      let original := eq model root rawConstructor
      let atCandidate ← observed (.bound 1) 2
      let motive := ProofKernel.Term.lam model
        (.lam (eq (RuntimeModel.shift 1 model) (RuntimeModel.shift 1 root) (.bound 0))
          (.pi (eq (RuntimeModel.shift 2 model) (.bound 1) atCandidate) (RuntimeModel.shift 3 original)))
      let transport := apps (.constant "Eq.rec" [0,1])
        [model,root,motive,.lam original (.bound 0),canonical,.bound 0,refl model canonical]
      let image := apps (.bound 2) [.bound 1,transport]
      pure (ProofKernel.Term.letE (.bound 3) image (c "True.intro"))
    else pure (c "True.intro")
    return (branch.domains.foldr ProofKernel.Term.pi (.pi branch.equation (c "True")),
      branch.domains.foldr ProofKernel.Term.lam (.lam branch.equation assertion))
  let (_,certificate) := certificates.foldr (fun (goal,proof) rest => match rest with
    | none => some (goal,proof)
    | some (other,proofOther) => some (apps (c "And") [goal,other],
        apps (c "And.intro") [goal,other,proof,proofOther])) none |>.getD (c "True",c "True.intro")
  let rec replaceBody : LTerm → LTerm
    | .lam domain body => .lam domain (replaceBody body)
    | _ => certificate
  return {program with genericFns := [{fn with definition := {fn.definition with
    body := some (.casePlace .shareBound (.loc (if matched == 0 then "x" else "y")) arms),
    typedPostcondition := some {post with proof := replaceBody post.proof}}}]}

def generatedMatchedEntrySnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 3
  let program := match matchedEntrySnapshot fault (seed / 3 % 2) (seed / 6 % 2) with
    | .ok program => program
    | .error reason => panic! reason
  (program,fault == 0)

def generatedMatchedEntrySnapshotChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (program,expected) := generatedMatchedEntrySnapshot seed
    (checkProgram program (some env)).isOk == expected

private def matchedEntrySnapshotTests : List Test :=
  ["a matched snapshot witness accepts its actual constructor equation",
   "a matched snapshot witness rejects another argument's constructor equation",
   "a matched snapshot witness rejects another variant's constructor equation"].zipIdx |>.map fun (name,fault) =>
    let (program,accept) := generatedMatchedEntrySnapshot fault
    let program := if accept then {program with fns := [mainFn u32 [.ret (.nat 42) []]]} else program
    {name,rule := "logic.capture",prog := program,accept,run := if accept then some (.returned "42") else none}

private def callSnapshotProgram (fault count : Nat) (hasEntry : Bool := true) : Program := Id.run do
  let parameter := Ty.param "T"
  let call (input : String) : RVal :=
    .instance (.function "genericIdentity" [parameter] []) [.val (mv input)] [] []
  let mut domains : List LTerm := [.sort 1, .bound 0, .sort 1] ++ (if hasEntry then [.bound 0] else [])
  let mut instructions := []
  let mut selections := []
  let mut latestPlace := "x"
  for i in [:count] do
    let destination := "result" ++ toString i
    let n := domains.length
    instructions := instructions ++ [letv destination parameter (call latestPlace)]
    selections := selections ++ [(destination,if fault == 3 && i + 1 == count then 1 else 0)]
    let prior := if i == 0 then n-1 else 3
    domains := domains ++ [.bound (n-1),recursiveEq (.bound n) (.bound 0) (.bound prior),.bound (n-1)]
    latestPlace := destination
  let carrier : LTerm := .bound (domains.length - 3)
  let latest : LTerm := .bound 0
  let earlier : LTerm := .bound (if fault == 1 then 3 else if fault == 2 then domains.length - 4 else 0)
  let assertion := .letE (recursiveEq carrier latest earlier) (recursiveRefl carrier latest) (c "True.intro")
  let checked : GenericFnDecl := {genericIdentity with definition := {genericIdentity.definition with
      name := "keepReturn",
      body := some (blk (instructions ++ [.ret (mv latestPlace) []])),
      typedPostcondition := some {
        models := [parameter],
        entrySnapshotGroups := if hasEntry then [[⟨0,[],none⟩]] else [],
        callResultSnapshotTypes := if hasEntry then [] else [parameter],
        callResultSnapshots := selections,
        condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (c "True"))),
        proof := domains.foldr ProofKernel.Term.lam assertion}}}
  return {genericFns := [genericIdentity,checked]}

private def mismatchedCallSnapshotType : Program :=
  let parameter := Ty.param "T"
  let value : FnDecl := {name := "boolean",ret := .bool,body := some (.ret (.bool true) [])}
  let checked : GenericFnDecl := {genericIdentity with definition := {genericIdentity.definition with
    name := "wrongResult",
    body := some (blk [letv "flag" .bool (.call "boolean" [] [] []),.ret (mv "x") []]),
    typedPostcondition := some {
      models := [parameter],entrySnapshotGroups := [[⟨0,[],none⟩]],
      callResultSnapshots := [("flag",0)],
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (c "True"))),
      proof := ([.sort 1,.bound 0,.sort 1,.bound 0,c "Bool",.bound 2] : List LTerm).foldr
        ProofKernel.Term.lam (c "True.intro")}}}
  {fns := [value],genericFns := [checked]}

def generatedCallSnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 8
  let count := 2 + seed / 8 % 6
  let program := if fault == 4 then mismatchedCallSnapshotType
    else if fault == 7 then
      let generic := callSnapshotProgram 0 count false
      let closed := Generics.substFn [("T",u32)] [] generic.genericFns[1]!.definition
      {generic with genericFns := generic.genericFns.take 1,fns := [closed]}
    else if fault >= 5 then callSnapshotProgram (fault-5) count false
    else callSnapshotProgram fault count
  (program,fault == 0 || fault == 5 || fault == 7)

private def callSnapshotTests : List Test :=
  ["a call result has independent snapshot evidence",
   "equal models cannot transfer an earlier call's snapshot",
   "a call result cannot reuse an entry snapshot",
   "a call result cannot select an absent snapshot group",
   "a call result cannot select the snapshot carrier of a different type",
   "a call result can use a private carrier introduced for its type",
   "calls sharing a private result carrier still have independent snapshots",
   "a result-only snapshot carrier is substituted with the whole signature"].zipIdx |>.map fun (name,fault) =>
    let (program,accept) := generatedCallSnapshot fault
    let call : RVal := if fault == 7 then .call "keepReturn" [.val (.nat 42)] [] []
      else .instance (.function "keepReturn" [u32] []) [.val (.nat 42)] [] []
    let main := mainFn u32 [letv "result" u32 call,.ret (mv "result") []]
    {name,rule := "logic.capture",accept,
      prog := if accept then {program with fns := program.fns ++ [main]} else program,
      run := if accept then some (.returned "42") else none}

private def callFieldSnapshot (fault : Nat) (rightSide : Bool := false) : Except String Program := do
  let parameter := Ty.param "T"
  let row (ty : Ty) := Ty.apply "ReturnedRow" [ty] []
  let packet (ty : Ty) := Ty.apply "ReturnedPacket" [ty] []
  let parameters : List TypeParameter := [{name := "T"}]
  let program : Program := {
    genericStructs := [
      {parameters,definition := {name := "ReturnedRow",fields := [("left",parameter),("right",parameter)]}},
      {parameters,definition := {name := "ReturnedPacket",fields := [("row",row parameter),("ready",.bool)]}}]}
  let params : List Param := [{name := "x",mode := .val,ty := parameter},{name := "y",mode := .val,ty := parameter}]
  let produce : GenericFnDecl := {parameters,definition := {
    name := "producePacket",params,ret := packet parameter,
    body := some (blk [
      letv "row" (row parameter) (.construct (row parameter) [("left",mv "x"),("right",mv "y")]),
      letv "packet" (packet parameter) (.construct (packet parameter) [("row",mv "row"),("ready",.bool true)]),
      .ret (mv "packet") []])}}
  let resultType ← RuntimeModel.type program [("T",.bound 2)] (packet parameter)
  let outputType ← RuntimeModel.type program [("T",.bound 3)] (packet parameter)
  let carrier : LTerm := .bound 3
  let selected : LTerm := .bound (if rightSide then 0 else 1)
  let expected : LTerm := .bound (if rightSide == (fault == 1) then 1 else 0)
  let proof := .letE (recursiveEq carrier selected expected) (recursiveRefl carrier selected) (c "True.intro")
  let domains := [.sort 1,.bound 0,.bound 1,.sort 1,outputType,.bound 1,.bound 2]
  let right := match fault with | 2 => [0,2] | 3 => [1] | 4 => [0,0] | _ => [0,1]
  let inspect : GenericFnDecl := {parameters,definition := {
    name := "inspectPacket",params,ret := packet parameter,
    body := some (blk [
      letv "packet" (packet parameter) (.instance (.function "producePacket" [parameter] []) [.val (mv "x"),.val (mv "y")] [] []),
      .ret (mv "packet") []]),
    typedPostcondition := some {
      models := [parameter],callResultSnapshotTypes := [parameter],
      callResultSnapshotFields := [("packet",[([0,0],0),(right,0)])],
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (.lam resultType (c "True")))),
      proof := domains.foldr ProofKernel.Term.lam proof}}}
  let main := mainFn u32 [
    letv "packet" (packet u32) (.instance (.function "inspectPacket" [u32] []) [.val (.nat 42),.val (.nat 7)] [] []),
    .unpack "packet",letv "row" (row u32) (.use (.move (.field "packet" "row"))),
    .drop (.field "packet" "ready"),.end_ "packet",.unpack "row",
    letv "result" u32 (.use (.move (.field "row" "left"))),.drop (.field "row" "right"),.end_ "row",
    .ret (mv "result") []]
  return {program with genericFns := [produce,inspect],fns := if fault == 0 then [main] else []}

def generatedCallFieldSnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 5
  let program := match callFieldSnapshot fault (seed / 5 % 2 == 1) with
    | .ok program => program
    | .error reason => panic! reason
  (program,fault == 0)

private def callFieldSnapshotTests : List Test :=
  ["a call snapshots returned record fields under their actual paths",
   "sibling fields of a call result have independent snapshots",
   "a call snapshot rejects a nonexistent result field",
   "a call snapshot rejects a different result field type",
   "a call snapshot cannot name a result field twice"].zipIdx |>.map fun (name,fault) =>
    let program := match callFieldSnapshot fault with | .ok program => program | .error reason => panic! reason
    let accept := fault == 0
    {name,rule := "logic.capture",accept,prog := program,run := if accept then some (.returned "42") else none}

private def callVariantSnapshot (fault selected : Nat) : Except String Program := do
  let parameter := Ty.param "T"
  let packet (ty : Ty) := Ty.apply "ReturnedSum" [ty] []
  let parameters : List TypeParameter := [{name := "T"}]
  let program : Program := {genericEnums := [{parameters,definition := {
    name := "ReturnedSum",variants := [("First",[parameter]),("Second",[parameter])]}}]}
  let params : List Param := [{name := "x",mode := .val,ty := parameter}]
  let produce : GenericFnDecl := {parameters,definition := {
    name := "produceSum",params,ret := packet parameter,
    body := some (blk [
      letv "packet" (packet parameter) (.variant (packet parameter) (if selected == 0 then "First" else "Second") [mv "x"]),
      .ret (mv "packet") []])}}
  let arm := Stmt.ret (mv "item") []
  let arms := Arms.cons "First" ["item"] arm (.cons "Second" ["item"] arm .nil)
  let branches ← EnumBranch.derive program [("T",.bound 4)] (packet parameter) (.bound 1) arms
  let eq (ty a b : LTerm) := apps (.constant "Eq" [1]) [ty,a,b]
  let refl (ty a : LTerm) := apps (.constant "Eq.refl" [1]) [ty,a]
  let reconstruct (model : LTerm) (variant : Nat) (item : LTerm) (root : LTerm) (depth : Nat) :
      Except String LTerm := do
    let rawType := EnumModel.payloadType [[model],[model]]
    let tailType := (RuntimeModel.marker {name := "ReturnedSum",arguments := [model]}).1
    let raw := RuntimeModel.shift depth rawType
    let tail := RuntimeModel.shift depth tailType
    let marker ← RuntimeModel.suffix [raw] tail root 1
    let payload ← EnumModel.payloadValue [[model],[model]] variant [item]
    RuntimeModel.productValue [raw] tail [RuntimeModel.shift depth payload] marker
  let proofs ← branches.zipIdx.mapM fun (branch,variant) => do
    let assertion ← if variant == (if fault == 1 then 1-selected else selected) then do
      let .app (.app (.app _ model) root) canonical := RuntimeModel.shift 1 branch.equation
        | throw "missing call constructor equation"
      let rebuilt ← reconstruct (.bound 6) variant (.bound 1) root 0
      let original := eq model root rebuilt
      let candidate ← reconstruct (.bound 6) variant (.bound 1) (.bound 1) 2
      let motive := ProofKernel.Term.lam model
        (.lam (eq (RuntimeModel.shift 1 model) (RuntimeModel.shift 1 root) (.bound 0))
          (.pi (eq (RuntimeModel.shift 2 model) (.bound 1) candidate) (RuntimeModel.shift 3 original)))
      let transport := apps (.constant "Eq.rec" [0,1])
        [model,root,motive,.lam original (.bound 0),canonical,.bound 0,refl model canonical]
      let image := apps (.bound 2) [.bound 1,transport]
      pure (ProofKernel.Term.letE (.bound 4) image (c "True.intro"))
    else pure (c "True.intro")
    return (branch.domains.foldr ProofKernel.Term.pi (.pi branch.equation (c "True")),
      branch.domains.foldr ProofKernel.Term.lam (.lam branch.equation assertion))
  let (_,proof) := proofs.foldr (fun (goal,proof) rest => match rest with
    | none => some (goal,proof)
    | some (other,next) => some (apps (c "And") [goal,other],apps (c "And.intro") [goal,other,proof,next]))
    none |>.getD (c "True",c "True.intro")
  let resultModel ← RuntimeModel.type program [("T",.bound 2)] (packet parameter)
  let witnessModel ← RuntimeModel.type program [("T",.bound 4)] (packet parameter)
  let constructor ← reconstruct (.bound 4) selected (.bound 0) (.bound 1) 0
  let witness := ProofKernel.Term.pi (.bound 3) (.pi (eq witnessModel (.bound 1) constructor) (.bound 3))
  let inspect : GenericFnDecl := {parameters,definition := {
    name := "inspectSum",params,ret := parameter,
    body := some (blk [
      letv "packet" (packet parameter) (.instance (.function "produceSum" [parameter] []) [.val (mv "x")] [] []),
      .caseE (mv "packet") arms]),
    typedPostcondition := some {
      models := [parameter],callResultSnapshotTypes := [parameter]
      callResultSnapshotVariants := [("packet",[(if fault == 2 then 2 else selected,[([if fault == 3 then 1 else 0],0)])])]
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (c "True")))
      proof := ([.sort 1,.bound 0,.sort 1,resultModel,witness] : List LTerm).foldr ProofKernel.Term.lam proof}}}
  let main := mainFn u32 [
    letv "value" u32 (.instance (.function "inspectSum" [u32] []) [.val (.nat 42)] [] []),
    .ret (mv "value") []]
  return {program with genericFns := [produce,inspect],fns := if fault == 0 then [main] else []}

def generatedCallVariantSnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 4
  let program := match callVariantSnapshot fault (seed / 4 % 2) with
    | .ok program => program
    | .error reason => panic! reason
  (program,fault == 0)

private def callVariantSnapshotTests : List Test :=
  ["a call snapshots an enum payload under the actual result constructor",
   "a call payload snapshot rejects another variant's constructor equation",
   "a call payload snapshot rejects an unknown result variant",
   "a call payload snapshot rejects a nonexistent payload"].zipIdx |>.map fun (name,fault) =>
    let (prog,accept) := generatedCallVariantSnapshot fault
    {name,rule := "logic.capture",accept,prog,run := if accept then some (.returned "42") else none}

private def mutableCallSnapshot (fault : Nat) (reverse : Bool) : Program :=
  let ty := Ty.param "T"
  let parameters : List TypeParameter := [{name := "T"}]
  let overwrite : GenericFnDecl := {parameters,definition := {
    name := "overwrite",ret := .unit,
    params := [⟨"first",.mut,ty⟩,⟨"second",.mut,ty⟩,⟨"x",.val,ty⟩,⟨"y",.val,ty⟩],
    body := some (blk [
      .drop (.loc "first"),.assign (.loc "first") (.use (mv "x")),
      .drop (.loc "second"),.assign (.loc "second") (.use (mv "y")),
      .ret .unit []])}}
  let carrier : LTerm := .bound 6
  let chosen : LTerm := .bound (if reverse then 0 else 1)
  let expected : LTerm := if fault == 1 then .bound (if reverse then 1 else 0)
    else if fault == 2 then .bound 5 else chosen
  let assertion := .letE (recursiveEq carrier chosen expected) (recursiveRefl carrier chosen) (c "True.intro")
  let domains := [.sort 1,.bound 0,.bound 1,.bound 2,.bound 3,.sort 1,.bound 0,
    .bound 6,.bound 7,.constant "PUnit" [1],.bound 4,.bound 5]
  let first := if reverse then "b" else "a"
  let second := if reverse then "a" else "b"
  let checked : GenericFnDecl := {parameters,definition := {
    name := "inspectFinal",ret := ty,
    params := [⟨"a",.val,ty⟩,⟨"b",.val,ty⟩,⟨"x",.val,ty⟩,⟨"y",.val,ty⟩],
    body := some (blk [
      letv "unit" .unit (.instance (.function "overwrite" [ty] [])
        [.mut (.loc first),.mut (.loc second),.val (mv "x"),.val (mv "y")] [] []),
      .drop (.loc "b"),.ret (mv "a") []]),
    typedPostcondition := some {
      models := [ty],entrySnapshotGroups := [[⟨0,[],none⟩]], bodyOnly := true
      callFinalSnapshots := [("a",if fault == 3 then 1 else 0),(if fault == 4 then "unit" else "b",0)],
      condition := ([.sort 1,.bound 0,.bound 1,.bound 2,.bound 3,.bound 4] : List LTerm).foldr
        ProofKernel.Term.lam (c "True"),
      proof := domains.foldr ProofKernel.Term.lam assertion}}}
  let main := mainFn u32 [
    letv "result" u32 (.instance (.function "inspectFinal" [u32] [])
      [.val (.nat 7),.val (.nat 9),.val (.nat 12),.val (.nat 42)] [] []),
    .ret (mv "result") []]
  {genericFns := [overwrite,checked],fns := if fault == 0 then [main] else []}

def generatedMutableCallSnapshot (seed : Nat) : Program × Bool :=
  let fault := seed % 5
  (mutableCallSnapshot fault (seed / 5 % 2 == 0),fault == 0)

private def mutableCallSnapshotTests : List Test :=
  ["mutable call snapshots follow the actual whole arguments",
   "one mutable final snapshot cannot certify another",
   "a mutable final snapshot does not reuse the entry snapshot",
   "a mutable final snapshot requires an existing carrier",
   "a call return cannot substitute for a mutable final snapshot"].zipIdx |>.map fun (name,fault) =>
    let (prog,accept) := generatedMutableCallSnapshot fault
    {name,rule := "logic.capture",accept,prog,run := if accept then some (.returned "42") else none}

private def constructedAbstractSnapshotTests : List Test :=
  let parameter := Ty.param "T"
  let row := Ty.apply "SnapshotRow" [parameter] []
  let packet := Ty.apply "SnapshotPacket" [parameter] []
  let parameters : List TypeParameter := [{name := "T",copy := true}]
  let declarations : Program := {
    genericStructs := [{parameters,definition := {name := "SnapshotRow",fields := [("item",parameter)]}}]
    genericEnums := [{parameters,definition := {
      name := "SnapshotPacket",variants := [("Read",[row]),("Write",[row]),("Empty",[])]}}]}
  match do
    let carrier : LTerm := .bound 2
    let resultType ← RuntimeModel.type declarations [("T",carrier)] packet
    let snapshots := [("T",carrier)]
    let rowType ← RuntimeModel.snapshotTypeIn declarations snapshots row
    let packetType ← RuntimeModel.snapshotTypeIn declarations snapshots packet
    let (rowMarker,rowTail) := RuntimeModel.marker {name := "SnapshotRow",arguments := [carrier]}
    let (packetMarker,packetTail) := RuntimeModel.marker {name := "SnapshotPacket",arguments := [carrier]}
    let variants := [[rowType],[rowType],[]]
    let construct (variant : Nat) (field : LTerm) : Except String LTerm := do
      let payload ← RuntimeModel.productValue [carrier] rowMarker [field] rowTail
      let payload ← EnumModel.payloadValue variants variant [payload]
      RuntimeModel.productValue [EnumModel.payloadType variants] packetMarker [payload] packetTail
    let original ← construct 0 (.bound 1)
    let other ← construct 0 (.bound 0)
    let otherTag ← construct 1 (.bound 1)
    let proof (expected : LTerm) :=
      let assertion : LTerm := .letE
        (apps (.constant "Eq" [1]) [packetType,original,expected])
        (apps (.constant "Eq.refl" [1]) [packetType,original]) (c "True.intro")
      let domains : List LTerm := [.sort 1,.bound 0,.bound 1,.sort 1,.bound 0,.bound 1]
      domains.foldr ProofKernel.Term.lam assertion
    return (resultType,proof original,proof other,proof otherTag) with
  | .error reason => panic! reason
  | .ok (resultType,valid,wrongField,wrongTag) =>
    let inspect (proof : LTerm) : GenericFnDecl := {
      parameters
      definition := {
        name := "inspect_packet",ret := packet
        params := [{name := "x",mode := .shr,ty := parameter},{name := "y",mode := .shr,ty := parameter}]
        body := some (blk [
          letv "row" row (.construct row [("item",cp "x")]),
          letv "packet" packet (.variant packet "Read" [mv "row"]),
          .ret (mv "packet") []])
        typedPostcondition := some {
          models := [parameter],entrySnapshotGroups := [[⟨0,[],none⟩,⟨1,[],none⟩]],proof
          condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (.lam resultType (c "True"))))}}}
    let finishPayload := blk [
      .unpack "payload", letv "item" u32 (.use (.move (.field "payload" "item"))),
      .end_ "payload", .ret (mv "item") []]
    let main := mainFn u32 [
      letv "x" u32 (.use (.nat 42)), letv "y" u32 (.use (.nat 7)),
      letv "packet" (.apply "SnapshotPacket" [u32] [])
        (.instance (.function "inspect_packet" [u32] []) [.shr (.loc "x"),.shr (.loc "y")] [] []),
      .caseE (mv "packet") (.cons "Read" ["payload"] finishPayload
        (.cons "Write" ["payload"] finishPayload (.cons "Empty" [] (.ret (.nat 0) []) .nil)))]
    [
      {name := "a constructed generic snapshot retains its nested payload",rule := "logic.capture",
        accept := true,run := some (.returned "42"),
        prog := {declarations with genericFns := [inspect valid],fns := [main]}},
      {name := "a constructed generic snapshot rejects a different entry payload",rule := "logic.capture",
        accept := false,prog := {declarations with genericFns := [inspect wrongField]}},
      {name := "a constructed generic snapshot rejects a different tag",rule := "logic.capture",
        accept := false,prog := {declarations with genericFns := [inspect wrongTag]}}
    ]

def generatedIndirectCall (seed : Nat) : Program × Bool :=
  let fault := seed % 2 == 1
  let mutation := seed / 2 % 2 == 1
  let width := if seed / 4 % 2 == 0 then 32 else 64
  let ty := Ty.int width
  let literal := fun n : Int => Operand.integer width false n
  let mode := if mutation then Mode.mut else .val
  let result := if mutation then Ty.unit else ty
  let code := if mutation then blk [
      letv "before" ty (.use (mv "value")), .end_ "before",
      .assign (.loc "value") (.use (literal 42)), retU]
      else Stmt.ret (mv "value") []
  let target : FnDecl := {
    name := "callback"
    params := [⟨"value",mode,ty⟩]
    ret := result
    body := some code}
  let initial : Int := if mutation then 7 else 42
  let old := nat initial.toNat
  let argument := if mutation then Arg.mut (.loc "argument") else .val (mv "argument")
  let actual := if mutation then "argument" else "result"
  let assertion := if fault then eq (.bound 0) old else c "True"
  let proof := if fault then refl old else c "True.intro"
  let domains : List LTerm := if mutation then [c "Nat",.constant "PUnit" [1]] else [c "Nat"]
  let main := {mainFn ty [
    letv "operation" (.fnPtr [(mode,ty)] result) (.use (.fnAddr "callback")),
    letv "argument" ty (.use (literal initial)),
    letv "result" result (.callPtr (cp "operation") [argument]),
    .ret (mv actual) []] with
    typedPostcondition := some {
      condition := .lam (c "Nat") assertion
      proof := domains.foldr ProofKernel.Term.lam proof}}
  ({fns := [target,main]},!fault)

private def indirectCallTests : List Test :=
  [("an indirect call admits a certificate that needs no result fact",0),
   ("an indirect call supplies no fact about the result",1),
   ("a mutable indirect call supplies a fresh final model",2),
   ("a mutable indirect call forgets the entry value",3)].map fun (name,seed) =>
    let (prog,accept) := generatedIndirectCall seed
    {name,rule := "core.check.call-pointer",prog,accept,
      run := if accept then some (.returned "42") else none}

def tests : List Test := indirectCallTests ++ comparisonTests ++ representationTests ++ entryRangeTests ++ recordEntryRangeTests ++ variantEntryRangeTests ++ nestedVariantEntryRangeTests ++ callResultRangeTests ++ callFieldRangeTests ++ callFinalRangeTests ++ guardedSnapshotContracts ++ guardedRecordSnapshotContracts ++ guardedEnumSnapshotContracts ++ abstractEntrySnapshotTests ++ entryRecordSnapshotTests ++ entryEnumSnapshotTests ++ matchedEntrySnapshotTests ++ callSnapshotTests ++ callFieldSnapshotTests ++ callVariantSnapshotTests ++ mutableCallSnapshotTests ++ constructedAbstractSnapshotTests ++ [
  {name := "recursive generic runtime contract uses its declared guarantee",rule := "core.check.generic",accept := true,
    prog := recursiveProgram false,run := some (.returned "42")},
  {name := "recursive contract tracks the exact recursive call argument",rule := "core.check.generic",accept := false,
    prog := recursiveProgram true},
  {name := "equal logical integer models do not erase generic runtime type checking",rule := "core.check.instance",accept := false,
    prog := {genericProgram with fns := [{name := "main",ret := u32,body := some (blk [
      letv "answer" u32 (.instance (.function "genericIdentity" [.int 64] []) [.val (.integer 32 false 42)] [] []),
      .ret (mv "answer") []])}]}},
  {name := "generic typed calls retain their instantiated guarantee",rule := "core.check.generic",accept := true,
    prog := {genericFns := [genericIdentity,genericForward],fns := [{name := "main",ret := u32,body := some (blk [
      letv "answer" u32 (.instance (.function "forward" [u32] []) [.val (.nat 42)] [] []),.ret (mv "answer") []])}]},run := some (.returned "42")},
  {name := "generic typed callers cannot rely on an unchecked callee",rule := "core.check.generic",accept := false,
    prog := {genericFns := [{genericIdentity with definition := {genericIdentity.definition with
      typedPostcondition := genericIdentity.definition.typedPostcondition.map fun p => {p with proof := .constant "True.intro" []}}},genericForward]}},
  {name := "generic typed identity proves its result under an abstract model",rule := "core.check.generic",accept := true,
    prog := genericProgram,run := some (.returned "42")},
  {name := "generic typed certificate must quantify the model type",rule := "core.check.generic",accept := false,
    prog := {genericFns := [{genericIdentity with definition := {genericIdentity.definition with
      typedPostcondition := genericIdentity.definition.typedPostcondition.map fun p => {p with proof := .constant "True.intro" []}}}]}},
  {name := "generic typed predicate cannot replace the abstract model with Nat",rule := "core.check.generic",accept := false,
    prog := {genericFns := [{genericIdentity with definition := {genericIdentity.definition with
      typedPostcondition := identity.typedPostcondition}}]}},
  {name := "generic typed model arguments cannot name an unbound parameter",rule := "core.check.generic",accept := false,
    prog := {genericFns := [{genericIdentity with definition := {genericIdentity.definition with
      typedPostcondition := genericIdentity.definition.typedPostcondition.map fun p => {p with models := [.param "Missing"]}}}]}},
  {name := "a specialized generic certificate keeps the concrete model argument",rule := "core.check.generic",accept := true,
    prog := program (Generics.substFn [("T",u32)] [] genericIdentity.definition),run := some (.returned "42")},
  {name := "a specialized generic certificate cannot use a Boolean model for integers",rule := "core.check.generic",accept := false,
    prog := {fns := [{(Generics.substFn [("T",u32)] [] genericIdentity.definition) with
      typedPostcondition := genericIdentity.definition.typedPostcondition.map fun p => {p with models := [.bool]}}]}},
  {name := "typed postcondition uses a checked callee guarantee",rule := "core.check.call",accept := true,
    prog := {(program forwarding) with fns := identity :: (program forwarding).fns}, run := some (.returned "42")},
  {name := "typed postcondition cannot use an unchecked callee guarantee",rule := "core.check.call",accept := false,
    prog := {fns := [{identity with body := some (.ret (.nat 7) [])},forwarding]}},
  {name := "typed postcondition uses the actual call argument",rule := "core.check.call",accept := false,
    prog := {fns := [identity,{forwarding with body := some (blk [
      letv "answer" u32 (.call "identity" [.val (.nat 7)] [] []), .end_ "n",.ret (mv "answer") []])}]}},
  {name := "typed postcondition follows both boolean branches",rule := "logic.theory",accept := true,
    prog := {fns := [branchIdentity,{name := "main",ret := u32,body := some (blk [
      letv "answer" u32 (.call "identity" [.val (.nat 42),.val (.bool false)] [] []),
      .ret (mv "answer") []])}]},run := some (.returned "42")},
  {name := "typed postcondition catches a changed branch",rule := "logic.theory",accept := false,
    prog := {fns := [{branchIdentity with body := some (.caseE (.copy (.loc "b"))
      (.cons "true" [] (.ret (mv "n") []) (.cons "false" [] (.ret (.nat 7) []) .nil)))}]}},
  {name := "typed postcondition follows the actual scalar body",rule := "logic.theory",accept := true,
    prog := program identity,run := some (.returned "42")},
  {name := "typed postcondition cannot retain a proof after changing the return",rule := "logic.theory",accept := false,
    prog := program {identity with body := some (.ret (.nat 7) [])}},
  {name := "typed postcondition retains the entry value across reassignment",rule := "logic.capture",accept := false,
    prog := program {identity with body := some (blk [letv "old" u32 (.use (mv "n")), .end_ "old", .assign (.loc "n") (.use (.nat 7)),.ret (mv "n") []])}},
  {name := "typed postcondition preserves a copy of the entry value",rule := "logic.capture",accept := true,
    prog := program {identity with body := some (blk [
      letv "old" u32 (.use (mv "n")), .assign (.loc "n") (.use (.nat 7)),
      .end_ "n", .ret (mv "old") []])},run := some (.returned "42")},
  {name := "typed postcondition rejects a predicate with the wrong model type",rule := "logic.theory",accept := false,
    prog := program {identity with typedPostcondition := some {
      condition := .lam (c "Nat") (.lam (c "Bool") (c "True")),
      proof := .lam (c "Nat") (c "True.intro")}}},
  {name := "typed postcondition cannot accept a value as a certificate",rule := "logic.theory",accept := false,
    prog := program {identity with typedPostcondition := identity.typedPostcondition.map fun p => {p with proof := nat 42}}},
  {name := "typed postcondition requires a checked implementation body",rule := "logic.theory",accept := false,
    prog := program {identity with body := none}},
  {name := "typed postcondition cannot mix in legacy assumed premises",rule := "logic.theory",accept := false,
    prog := program {identity with needsP := [Term.bool true]}},
  {name := "a typed postcondition still prevents taking a function address",rule := "fn.pointer.from",accept := false,
    prog := {fns := [identity, {name := "main",ret := u32,body := some (blk [
      letv "p" (.fnPtr [(.val,u32)] u32) (.use (.fnAddr "identity")),.end_ "p",.ret (.nat 0) []])}]}}]

/-- Vary the model telescope, the parameter type position, and the input whose
identity the contract promises. Only returning that same input is valid. -/
def generated (seed : Nat) : Program × Bool := Id.run do
  let count := seed % 3 + 1
  let selected := seed / 3 % count
  let promised := seed / 11 % 2
  let returned := seed / 23 % 2
  let k := count - 1 - selected
  let params : List TypeParameter := (List.range count).map fun i => {name := s!"T{i}"}
  let runtimeType := Ty.param s!"T{selected}"
  let close (t : LTerm) := params.foldr (fun _ body => .lam (.sort 1) body) t
  let equal (ty a b : LTerm) := [ty,a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let refl (ty a : LTerm) := [ty,a].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let predicate := close (.lam (.bound k) (.lam (.bound (k+1)) (.lam (.bound (k+2))
    (equal (.bound (k+3)) (.bound 0) (.bound (2-promised))))))
  let proof := close (.lam (.bound k) (.lam (.bound (k+1))
    (refl (.bound (k+2)) (.bound (1-promised)))))
  let name := if returned == 0 then "x" else "y"
  let other := if returned == 0 then "y" else "x"
  let f : GenericFnDecl := {parameters := params,definition := {
    name := "choose",params := [{name := "x",mode := .val,ty := runtimeType},{name := "y",mode := .val,ty := runtimeType}]
    ret := runtimeType,typedPostcondition := some {
      models := params.map (fun p => .param p.name), condition := predicate,proof}
    body := some (blk [.drop (.loc other),.ret (mv name) []])}}
  return ({genericFns := [f]}, promised == returned)

/-- Independently plant wrong operations/arguments, changed entry captures and
forged certificates, while retaining positive comparison/call continuations. -/
def generatedComparison (seed : Nat) : Program × Bool := Id.run do
  let op := ["lt","eq","ne"][seed % 3]!
  let ty := if seed / 3 % 2 == 0 then u32 else Ty.bool
  let choice := seed / 6 % 8
  let original := comparisonFn op ty
  let changed : Operand := if ty == .bool then .bool (seed % 2 == 0) else .nat (seed % 17)
  let compare := letv "answer" .bool (.prim op (.copy (.loc "a")) (.copy (.loc "b")))
  let overwrite := blk [.drop (.loc "a"),.assign (.loc "a") (.use changed)]
  let body := match choice with
    | 1 => blk [letv "answer" .bool (.prim (if op == "eq" then "ne" else "eq") (.copy (.loc "a")) (.copy (.loc "b"))),.ret (mv "answer") []]
    | 2 => blk [letv "answer" .bool (.prim op (.copy (.loc "a")) (.copy (.loc "a"))),.ret (mv "answer") []]
    | 3 => blk [compare,overwrite,.ret (mv "answer") []]
    | 4 => blk [overwrite,compare,.ret (mv "answer") []]
    | 5 => blk [compare,.ret (.bool false) []]
    | 6 => blk [letv "answer" .bool (.call "compare" [.val (.copy (.loc "a")),.val (.copy (.loc "b"))] [] []),.ret (mv "answer") []]
    | _ => blk [compare,.ret (mv "answer") []]
  let f := {original with
    name := "tested",body := some body,
    typedPostcondition := original.typedPostcondition.map fun p =>
      if choice == 7 then {p with proof := c "True.intro"} else p}
  return ({fns := if choice == 6 then [original,f] else [f]}, [0,3,6].contains choice)

def generatedComparisonChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,accept) := generatedComparison seed
    (checkProgram p (some env)).isOk == accept

def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,accept) := generated seed
    (checkProgram p (some env)).isOk == accept

end Proverb.TypedPostconditionLitmus
