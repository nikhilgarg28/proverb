import Reference.TypeDecisionsTests
import Reference.GenericQueries

/-! Independent CST cases for G8/G11. No Rust type-checker implementation or
output supplies their expectations. Run with `lake env lean` after building
`reference`. These checks cover concrete parameter-free short applications and
source diagnostics, not proof checking or compiler preservation. -/
namespace Reference.AssociatedTypesTests
open Reference Reference.Types Reference.TypeDecisionsTests

private def shape (name : String := "Shape") : Tree :=
  node "TraitItem" [tok "Trait" "trait",tok "Ident" name,node "ItemList" [
    node "TypeItem" [tok "Type" "type",tok "Ident" "Inner"]]]
private def data (name : String) : Tree :=
  node "StructItem" [tok "Struct" "struct",tok "Ident" name,node "FieldList" []]
private def exported : Tree → Tree
  | .node kind children => node kind (node "Vis" [tok "Pub" "pub"] :: children)
  | t => t
private def short (receiver : String) : Tree :=
  node "PathType" [node "PathSeg" [tok "Ident" receiver],tok "ColonColon" "::",
    node "PathSeg" [tok "Ident" "Inner"]]
private def projection (receiver traitPath : Tree) : Tree :=
  node "QualifiedType" [tok "Lt" "<",receiver,tok "As" "as",traitPath,
    tok "Gt" ">",tok "ColonColon" "::",tok "Ident" "Inner"]
private def qualified (receiver traitName : String) : Tree := projection (ty receiver) (ty traitName)
private def implementation (receiver : String) (value : Tree) (traitName : String := "Shape") : Tree :=
  node "ImplItem" [tok "Impl" "impl",ty traitName,tok "For" "for",ty receiver,
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Inner",tok "Eq" "=",value]]]
private def source (items : List Tree) : TFile := named (sourceFile items) "Inner" .member
private def checkFiles (label : String) (input : Array TFile) (expected : List String) : IO Unit := do
  let (files,unavailable) := checkAll input false
  assertThat (label ++ ": represented") (unavailable.isEmpty && files.all (·.skipped.isEmpty))
  let errors := files.toList.flatMap fun r => r.errors.toList.map Prod.fst
  unless errors == expected do throw (IO.userError s!"{label}: expected {expected}, got {errors}")
private def checkFile (label : String) (f : TFile) (expected : List String) : IO Unit :=
  checkFiles label #[f] expected
private def memberNode (f : TFile) (item : Nat) : Nat :=
  (f.src.nodes ((f.src.child (f.src.nodes 0)[item]! "ItemList").getD 0))[0]!

def run : IO Unit := do
  let acyclic := source [shape,data "S",implementation "S" (ty "u32"),
    fnTree (some (short "S")) [stmt (lit "42")]]
  checkFile "concrete short output" acyclic []
  checkFile "head collection ignores declaration order" (source [shape,data "S",
    fnTree (some (short "S")) [stmt (lit "42")],implementation "S" (ty "u32")]) []
  checkFile "short lookup does not accept an unrelated runtime result" (source [shape,data "S",
    implementation "S" (ty "bool"),fnTree (some (short "S")) [stmt (lit "42")]]) ["P0200"]
  let ambiguous := [shape,shape "Other",data "S",implementation "S" (ty "u32"),
    implementation "S" (ty "bool") "Other"]
  checkFile "expected result cannot choose between traits"
    (source (ambiguous ++ [fnTree (some (short "S")) [stmt (lit "42")]])) ["P0219"]
  checkFile "qualification chooses a declaration without reverse inference"
    (source (ambiguous ++ [fnTree (some (qualified "S" "Shape")) [stmt (lit "42")]])) []
  checkFile "missing application is not manufactured" (source [shape,data "S",data "Missing",
    implementation "S" (ty "u32"),fnTree (some (short "Missing")) [stmt (lit "42")]]) ["P0203"]
  let mut aliased := source [shape,data "S",implementation "Alias" (ty "u32") "Family",
    fnTree (some (short "Alias")) [stmt (lit "42")]]
  let items := aliased.src.nodes 0
  aliased := named (named aliased "Family" (.item (keyOf aliased items[0]!)))
    "Alias" (.item (keyOf aliased items[1]!))
  checkFile "trait and receiver aliases retain declaration identity" aliased []
  -- RFC 0044: each definition naming a projection whose receiver is not
  -- smaller than its implementation's head is its own error
  checkFile "a definition naming itself" (source [shape,data "S",implementation "S" (short "S")]) ["P0236"]
  checkFile "each definition between unrelated types is an error, the valid one not blamed"
    (source [shape,data "Earlier",data "A",data "B",
      implementation "Earlier" (ty "u32"),implementation "A" (short "B"),implementation "B" (short "A"),
      fnTree (some (short "A")) [stmt (lit "42")]]) ["P0236","P0236"]
  checkFile "independent definitions are separate errors" (source [shape,data "A",data "B",
    implementation "A" (short "A"),implementation "B" (short "B")]) ["P0236","P0236"]
  let base := [shape "Base",data "S",implementation "S" (short "S") "Base"]
  let dependent := [shape "Other",data "T",implementation "T" (short "S") "Other"]
  checkFile "a definition is checked by its own form" (source (base ++ dependent)) ["P0236","P0236"]
  checkFile "the form check is independent of declaration order" (source (dependent ++ base)) ["P0236","P0236"]
  checkFile "a projection of a projection is an error, whatever the graph"
    (source [shape,data "A",data "B",data "C",
      implementation "A" (projection (short "B") (ty "Shape")),implementation "B" (ty "C"),
      implementation "C" (ty "u32")]) ["P0236"]
  checkFile "a definition is reported once, at its first projection"
    (source [shape,data "A",data "B",
      implementation "A" (node "TupleType" [short "B",short "A"]),implementation "B" (short "B")])
    ["P0236","P0236"]
  let diamondNames := (List.range 25).map fun i => s!"Diamond{i}"
  let diamondImpls := (List.range 25).map fun i =>
    implementation s!"Diamond{i}" (if i == 0 then short "Diamond0" else
      node "TupleType" [short s!"Diamond{i-1}",short s!"Diamond{i-1}"])
  checkFile "each definition of a diamond is checked once"
    (source ([shape] ++ diamondNames.map data ++ diamondImpls)) ((List.range 25).map fun _ => "P0236")
  checkFile "a chain between unrelated types is an error even where it ends" (source [shape,data "A",data "B",
    implementation "A" (short "B"),implementation "B" (ty "u32"),
    fnTree (some (short "A")) [stmt (lit "42")]]) ["P0236"]
  let genericTrait := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Family",
    node "Generics" [node "GenericParam" [tok "Ident" "T"]],
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Inner"]]]
  let applied := node "PathType" [node "PathSeg" [tok "Ident" "Family",node "GenericArgs" [ty "u32"]]]
  let appliedImpl := node "ImplItem" [tok "Impl" "impl",applied,tok "For" "for",ty "S",
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Inner",tok "Eq" "=",ty "u32"]]]
  let projectedArgument := node "PathType" [node "PathSeg" [tok "Ident" "Family",
    node "GenericArgs" [qualified "B" "Shape"]]]
  let argumentCycleImpl := node "ImplItem" [tok "Impl" "impl",applied,tok "For" "for",ty "A",
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Inner",tok "Eq" "=",
      projection (ty "A") projectedArgument]]]
  let argumentCycle := source [shape,genericTrait,data "A",data "B",
    implementation "B" (ty "u32"),argumentCycleImpl]
  checkFile "a projection in a receiver's trait arguments is an error" argumentCycle ["P0236"]
  let unsupported := source [genericTrait,data "S",appliedImpl,fnTree (some (short "S")) [stmt (lit "42")]]
  let (limited,_) := checkAll #[unsupported] false
  assertThat "an unsupported application cannot become fake success"
    (limited.any (fun r => !r.skipped.isEmpty))
  let declarationOnly := source [genericTrait,data "S",appliedImpl,
    node "FnItem" [tok "Fn" "fn",tok "Ident" "declaration",node "Params" [],node "Ret" [short "S"]]]
  let (limitedDeclaration,_) := checkAll #[declarationOnly] false
  assertThat "an unsupported bodyless signature is still reported"
    (limitedDeclaration.any (fun r => !r.skipped.isEmpty))
  let mut typeAlias := source [shape,data "S",implementation "S" (ty "u32"),
    node "TypeItem" [tok "Type" "type",tok "Ident" "Alias",tok "Eq" "=",ty "S"],
    fnTree (some (short "Alias")) [stmt (lit "42")]]
  typeAlias := named typeAlias "Alias" (.item (keyOf typeAlias (typeAlias.src.nodes 0)[3]!))
  let (aliasBoundary,_) := checkAll #[typeAlias] false
  assertThat "type-alias receiver expansion is an explicit later slice"
    (aliasBoundary.all (·.errors.isEmpty) && aliasBoundary.any (fun r => !r.skipped.isEmpty))
  let declarations := source [exported shape,exported (data "S"),implementation "S" (ty "u32")]
  let mut caller := source [fnTree (some (short "Alias")) [stmt (lit "42")]]
  caller := named caller "Alias" (.item (keyOf declarations (declarations.src.nodes 0)[1]!))
  let sameModule : TFile := {caller with path := "extra.prvb",src := {caller.src with path := "extra.prvb"}}
  let (sameResults,_) := checkAll #[declarations,sameModule] false
  assertThat "another file in the same module retains identity"
    (sameResults.all (fun r => r.errors.isEmpty && r.skipped.isEmpty))
  let childModule : TFile := {caller with path := "child/main.prvb",src := {caller.src with path := "child/main.prvb"}}
  let (childResults,_) := checkAll #[declarations,childModule] false
  assertThat "cross-module short lookup is explicitly outside this slice"
    (!childResults[1]!.skipped.isEmpty)
  -- Candidate discovery must enforce the trait declaration's ordinary
  -- visibility before counting candidates. Associated members inherit it.
  let hidden := source [shape "Hidden",exported (data "S"),implementation "S" (ty "u32") "Hidden"]
  let hiddenCaller := named sameModule "Alias" (.item (keyOf hidden (hidden.src.nodes 0)[1]!))
  checkFiles "inaccessible sole trait is not a candidate" #[hidden,hiddenCaller] ["P0203"]
  checkFiles "inaccessible sole trait is independent of file order" #[hiddenCaller,hidden] ["P0203"]
  let competing := source [shape "Hidden",exported (data "S"),implementation "S" (ty "bool") "Hidden",
    exported (shape "Visible"),implementation "S" (ty "u32") "Visible"]
  let competingCaller := named sameModule "Alias" (.item (keyOf competing (competing.src.nodes 0)[1]!))
  checkFiles "hidden trait cannot make a visible output ambiguous" #[competing,competingCaller] []
  checkFiles "visibility filtering is independent of file order" #[competingCaller,competing] []
  let hiddenApplication := source [genericTrait,exported (data "S"),appliedImpl,
    exported shape,implementation "S" (ty "u32")]
  let hiddenApplicationCaller := named sameModule "Alias"
    (.item (keyOf hiddenApplication (hiddenApplication.src.nodes 0)[1]!))
  checkFiles "hidden unrepresented applications cannot conceal visible candidates"
    #[hiddenApplication,hiddenApplicationCaller] []
  let interface := source [exported shape,exported (data "S")]
  let rawImpl := source [implementation "S" (ty "u32")]
  let separateImpl := named (named rawImpl "Shape" (.item (keyOf interface (interface.src.nodes 0)[0]!)))
    "S" (.item (keyOf interface (interface.src.nodes 0)[1]!))
  let separateImpl : TFile := {separateImpl with path := "implementation.prvb",src := {separateImpl.src with path := "implementation.prvb"}}
  let inheritedCaller := named sameModule "Alias" (.item (keyOf interface (interface.src.nodes 0)[1]!))
  checkFiles "member inherits public trait visibility across implementation files"
    #[interface,separateImpl,inheritedCaller] []
  checkFiles "inherited member visibility is independent of file order"
    #[inheritedCaller,separateImpl,interface] []
  let childImpl := source [implementation "S" (ty "bool")]
  let childImpl := named (named childImpl "Shape" (.item (keyOf interface (interface.src.nodes 0)[0]!)))
    "S" (.item (keyOf interface (interface.src.nodes 0)[1]!))
  let childImpl : TFile := {childImpl with path := "child/implementation.prvb",src := {childImpl.src with path := "child/implementation.prvb"}}
  let (childImplResults,_) := checkAll #[interface,childImpl,inheritedCaller] false
  assertThat "foreign-module implementation asset remains explicit omitted coverage"
    (childImplResults[2]!.errors.isEmpty && !childImplResults[2]!.skipped.isEmpty)
  let wrapper := node "StructItem" [tok "Struct" "struct",tok "Ident" "Wrap",
    node "Generics" [node "GenericParam" [tok "Ident" "W"]],node "FieldList" []]
  let wrapped := node "PathType" [node "PathSeg" [tok "Ident" "Wrap",node "GenericArgs" [ty "T"]]]
  let genericCycle := node "ImplItem" [tok "Impl" "impl",
    node "Generics" [node "GenericParam" [tok "Ident" "T"]],ty "Shape",tok "For" "for",wrapped,
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Inner",tok "Eq" "=",short "Self"]]]
  let mut mixed := source [shape,data "S",implementation "S" (short "S"),wrapper,genericCycle]
  let genericNode := (mixed.src.nodes 0)[4]!
  let parameter := (mixed.src.nodes ((mixed.src.child genericNode "Generics").getD 0))[0]!
  mixed := named (named mixed "T" (.loc ((mixed.src.child parameter "Ident").getD 0) "generic")) "Self" .selfType
  let (mixedResults,_) := checkAll #[mixed] false
  assertThat "a generic definition naming its own head is an error too"
    (mixedResults[0]!.errors.toList.map Prod.fst == ["P0236","P0236"])
  IO.println "Concrete associated lookup and definition form reference tests passed"

#eval run
end Reference.AssociatedTypesTests
