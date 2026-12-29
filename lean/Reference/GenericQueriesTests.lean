import Reference.GenericQueries
import Reference.TypeDecisionsTests

namespace Reference.GenericQueriesTests
open Reference Reference.Types Reference.TypeDecisionsTests

private def applied (name : String) (args : List Tree) : Tree :=
  node "PathType" [node "PathSeg" [tok "Ident" name,node "GenericArgs" args]]
private def projected (name : String) : Tree :=
  node "PathType" [node "PathSeg" [tok "Ident" name],tok "ColonColon" "::",node "PathSeg" [tok "Ident" "Out"]]
private def associated (value : Tree) : Tree :=
  node "TypeItem" [tok "Type" "type",tok "Ident" "Out",tok "Eq" "=",value]
private def implementation (receiver value : Tree) : Tree :=
  node "ImplItem" [tok "Impl" "impl",ty "Family",tok "For" "for",receiver,node "ItemList" [associated value]]

private def prepare (w : World) : World :=
  (Founded.prepare w (Founded.tables w)).1

private def world (extra : List Tree := []) : World × String × String := Id.run do
  let trait := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Family",node "ItemList" [
    node "TypeItem" [tok "Type" "type",tok "Ident" "Out"]]]
  let wrap := node "StructItem" [tok "Struct" "struct",tok "Ident" "Wrap",node "Generics" [node "GenericParam" [tok "Ident" "W"]],
    node "FieldList" [node "Field" [tok "Ident" "value",ty "W"]]]
  let conditional := node "ImplItem" [tok "Impl" "impl",node "Generics" [node "GenericParam" [tok "Ident" "S",node "Bounds" [node "Bound" [ty "Family"]]]],
    ty "Family",tok "For" "for",applied "Wrap" [ty "S"],node "ItemList" [associated (projected "S")]]
  let mut f := sourceFile ([trait,wrap,implementation (ty "bool") (ty "u32"),conditional,
    implementation (ty "usize") (ty "bool"),implementation (ty "u64") (ty "u32")] ++ extra)
  let decls := f.src.nodes 0
  for (name,n) in [("W",decls[1]!),("S",decls[3]!)] do
    let p := (f.src.nodes ((f.src.child n "Generics").getD 0))[0]!
    let tok := (f.src.child p "Ident").getD 0
    f := named f name (.loc tok "generic")
  -- The type selected after a generic receiver is deliberately a member.
  f := named f "Out" .member
  return (prepare (build #[f]),keyOf f decls[0]!,keyOf f decls[1]!)

def run : IO Unit := do
  -- Two legal heads which differ only in the name of their constant
  -- overlap. Changing the ordinary trait argument still distinguishes one.
  let constParam := fun (n : String) =>
    node "ConstParam" [tok "Const" "const", tok "Ident" n, tok "Colon" ":", ty "usize"]
  let tag := node "TraitItem" [tok "Trait" "trait", tok "Ident" "Tag",
    node "Generics" [constParam "N", node "GenericParam" [tok "Ident" "T"]], node "ItemList" []]
  let implTag := fun (n arg : String) =>
    node "ImplItem" [tok "Impl" "impl", node "Generics" [constParam n],
      applied "Tag" [ty n, ty arg], tok "For" "for", ty "char", node "ItemList" []]
  let mut constFile := sourceFile [tag, implTag "K" "bool", implTag "M" "bool", implTag "P" "u32"]
  let sites := constFile.src.nodes 0
  for (n, site) in [("K", sites[1]!), ("M", sites[2]!), ("P", sites[3]!)] do
    let binder := (constFile.src.nodes ((constFile.src.child site "Generics").getD 0))[0]!
    constFile := named constFile n (.loc ((constFile.src.child binder "Ident").getD 0) "generic")
  let (overlaps, skipped) := coherenceErrors (build #[constFile])
  unless overlaps == #[(0, sites[2]!)] && skipped.isEmpty do
    throw (IO.userError s!"const arguments in trait heads: overlaps {overlaps}, skipped {skipped}")
  let (w,family,wrap) := world
  let scope : TyScope := {file := 0,generics := #[],selfTy := none}
  -- A nested nominal passes a logical binder and a runtime parameter
  -- in different slots. The type slot must retain its original number.
  let indexed := node "StructItem" [tok "Ident" "Sample", node "Generics" [
    node "GenericParam" [tok "Ident" "k", node "Bounds" [node "Bound" [ty "Nat"]]],
    node "GenericParam" [tok "Ident" "T"]]]
  let outer := node "StructItem" [tok "Ident" "Outer", node "Generics" [
    node "GenericParam" [tok "Ident" "U"]]]
  let input := sourceFile [indexed, outer]
  let sample := keyOf input (input.src.nodes 0)[0]!
  let container := keyOf input (input.src.nodes 0)[1]!
  let iw := prepare (build #[input])
  let ctx := {scope with generics := iw.adts[sample]!.generics}
  let query := fun i j => Queries.checkRequirements iw ctx #[]
    [(.adt container [.adt sample [.param i, .param j]], false, false)] #[]
  assertThat "nominal argument preserves the logical index" ((query 0 1).toOption == some none)
  assertThat "a type parameter is not an index" (!(query 1 1).isOk)
  assertThat "a logical index is not a type" ((query 0 0).toOption.any Option.isSome)
  -- A replacement model under a named index must substitute T, not k.
  let modelTrait := node "TraitItem" [tok "Ident" "Model",
    node "ItemList" [node "TypeItem" [tok "Ident" "M"]]]
  let relaxed := node "Bound" [tok "Question" "?", ty "Discard"]
  let impl := node "ImplItem" [tok "Impl" "impl", node "Generics" [
    node "GenericParam" [tok "Ident" "j", node "Bounds" [node "Bound" [ty "Nat"]]],
    node "GenericParam" [tok "Ident" "V", node "Bounds" [relaxed]]],
    ty "Model", tok "For" "for", applied "Sample" [ty "j", ty "V"],
    node "ItemList" [node "TypeItem" [tok "Ident" "M", tok "Eq" "=", ty "V"]]]
  let mut mf := named (sourceFile [indexed, modelTrait, impl]) "Discard" (.builtin "marker" "Discard")
  let implNode := (mf.src.nodes 0)[2]!
  for g in mf.src.nodes (mf.src.child implNode "Generics").get! do
    let tok := (mf.src.child g "Ident").get!
    mf := named mf (mf.src.text tok) (.loc tok "generic")
  let mk := keyOf mf (mf.src.nodes 0)[1]!
  let mw := build #[mf]
  let mw := {mw with lang := mw.lang.insert "model" mk}
  let abstractModel := Ty.assoc mk "M" [.param 0]
  assertThat "abstract model does not provide a snapshot"
    (!evalWorld mw (standsFor abstractModel (.snap (.param 0))))
  assertThat "an unrelated projection can still require elaboration"
    (evalWorld mw (standsFor (.assoc family "Out" [.param 0]) (.snap (.param 0))))
  let proj := Ty.assoc mk "M" [.adt sample [.param 0, .bool]]
  assertThat "uniform replacement at a nested type argument" (directProjection mw default 16 proj == .bool)
  -- The implementation is selected by its head alone, whether its
  -- parameter carries `?Discard` or the default bound.
  let ordinary := {mw with instances := mw.instances.map fun inst =>
    {inst with generics := inst.generics.modify 1 fun g => {g with boundNodes := #[]}}}
  assertThat "matching implicit Discard" (directProjection ordinary default 16 proj == .bool)
  let a := ordinary.adts[sample]!
  let linear := {a with generics := a.generics.modify 1 fun g => {g with maybeLinear := true}}
  let relaxedHead := {ordinary with adts := ordinary.adts.insert sample linear}
  assertThat "a declaration that accepts linear T has the same replacement"
    (directProjection relaxedHead default 16 proj == .bool)
  let ambiguous := {mw with instances := mw.instances ++ mw.instances}
  assertThat "ambiguous model remains abstract" (directProjection ambiguous default 16 proj == proj)
  -- The associated type can be selected only if all implementations
  -- meet the trait's Logical requirement, including unselected heads.
  let logical := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Family",
    node "Bounds" [node "Bound" [ty "Logical"]],
    node "ItemList" [node "TypeItem" [tok "Type" "type",tok "Ident" "Out"]]]
  let unitTy := node "TupleType" []
  let select := fun extra => Id.run do
    let f := named (sourceFile ([logical, implementation unitTy (ty "bool")] ++ extra))
      "Logical" (.builtin "marker" "Logical")
    let key := keyOf f (f.src.nodes 0)[0]!
    return Queries.protocolMember (prepare (build #[f])) scope #[] key "Out" (.tuple [])
  assertThat "unit satisfies Logical" ((select []).toOption == some (some .bool))
  for bad in [ty "u32", node "TupleType" [unitTy, ty "u32"]] do
    assertThat "reject a nonlogical candidate even when selecting unit"
      (!(select [implementation bad (ty "bool")]).isOk)
  assertThat "normalization requires implementation form checks"
    (!(Queries.normalize {w with invalidAssociated := none} scope #[] (.assoc family "Out" [.bool])).isOk)
  let out := fun t => Ty.assoc family "Out" [t]
  let check (label : String) (input expected : Ty) : IO Unit := do
    match Queries.normalize w scope #[] input with
    | .error e => throw (IO.userError s!"{label}: {e}")
    | .ok actual => assertThat label (actual == expected)
  check "concrete associated output" (out .bool) (.int "u32")
  check "conditional output normalization" (out (.adt wrap [.bool])) (.int "u32")
  check "source usize retains its own implementation" (out (.int "usize")) .bool
  check "source u64 retains its own implementation" (out (.int "u64")) (.int "u32")
  let scope : TyScope := {scope with generics := #[{decl := 0,name := "T",kind := .type}]}
  let requirement : TraitApplication := {key := family,receiver := .param 0}
  assertThat "declared parent keeps the output abstract"
    ((Queries.normalize w scope #[requirement] (out (.param 0))).toOption == some (out (.param 0)))
  assertThat "a missing parent bound cannot manufacture evidence"
    (!(Queries.normalize w scope #[] (out (.param 0))).isOk)
  let concrete : TraitApplication := {key := family,receiver := .bool}
  assertThat "concrete-looking declared parent remains abstract"
    ((Queries.normalize w scope #[concrete] (out .bool)).toOption == some (out .bool))
  let (bad,_,_) := world [implementation (ty "char") (ty "NotRepresented")]
  assertThat "an unsupported implementation is not omitted"
    (!(Queries.normalize bad scope #[] (out .bool)).isOk)
  let recursive := node "QualifiedType" [tok "Lt" "<",ty "char",tok "As" "as",ty "Family",tok "Gt" ">",tok "ColonColon" "::",tok "Ident" "Out"]
  let (cyclic,_,_) := world [implementation (ty "char") recursive]
  assertThat "an unused normalization cycle is rejected before the query"
    (!(Queries.normalize cyclic scope #[] (out .bool)).isOk)
  let constrained := node "ImplItem" [tok "Impl" "impl",ty "Family",tok "For" "for",ty "char",
    node "WhereClause" [tok "Where" "where",node "WherePred" [ty "char",node "Bounds" [node "Bound" [ty "Family"]]]],
    node "ItemList" [associated (ty "u32")]]
  let (unsupported,_,_) := world [constrained]
  assertThat "a where prerequisite is never silently dropped"
    (!(Queries.normalize unsupported scope #[] (out .bool)).isOk)
  let indexed := node "PathType" [node "PathSeg" [tok "Ident" "Wrap",node "GenericArgs" [ty "bool"]],
    node "ValueArgs" [lit "7"]]
  let (lostIndex,_,_) := world [implementation (ty "char") indexed]
  assertThat "an unrepresented value argument cannot disappear from a type"
    (!(Queries.normalize lostIndex scope #[] (out .bool)).isOk)
  let unresolved := Queries.normalize w scope #[] (out (.var 0))
  assertThat "an inference variable is not a concrete type" (!unresolved.isOk)
  let plainScope : TyScope := {file := 0,generics := #[],selfTy := none}
  let present : TraitApplication := {key := family,receiver := .bool}
  let absent : TraitApplication := {key := family,receiver := .char}
  assertThat "a present call requirement is discharged"
    ((Queries.checkRequirements w plainScope #[] [] #[present]).toOption == some none)
  assertThat "a missing call requirement is reported"
    ((Queries.checkRequirements w plainScope #[] [] #[absent]).toOption == some (some (.bound 0)))
  assertThat "an abstract declared requirement is usable"
    ((Queries.checkRequirements w scope #[requirement] [] #[requirement]).toOption == some none)
  assertThat "Copy cannot be inferred from an opaque type parameter"
    ((Queries.checkRequirements w scope #[] [(.param 0,true,true)] #[]).toOption == some (some (.copy 0)))
  assertThat "default Discard remains available for an ordinary parameter"
    ((Queries.checkRequirements w scope #[] [(.param 0,false,true)] #[]).toOption == some none)
  -- `values.drop.discharges`: a type that implements `Drop` is `Discard`
  -- though its field is linear, and is not without the implementation
  let share := node "StructItem" [tok "Struct" "struct",tok "Ident" "Share",
    node "Bounds" [node "Bound" [tok "Bang" "!",ty "Discard"]],node "FieldList" []]
  let auto := node "StructItem" [tok "Struct" "struct",tok "Ident" "Auto",
    node "FieldList" [node "Field" [tok "Ident" "share",ty "Share"]]]
  let dropTrait := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Drop",node "ItemList" []]
  let dropImpl := node "ImplItem" [tok "Impl" "impl",ty "Drop",tok "For" "for",ty "Auto",node "ItemList" []]
  let discards (extra : List Tree) : Except String (Option Queries.RequirementFailure) := Id.run do
    let f := named (sourceFile ([dropTrait,share,auto] ++ extra)) "Discard" (.builtin "marker" "Discard")
    let ds := f.src.nodes 0
    let w := prepare (build #[f])
    let w := {w with lang := w.lang.insert "drop" (keyOf f ds[0]!)}
    return Queries.checkRequirements w plainScope #[] [(.adt (keyOf f ds[2]!) [],false,true)] #[]
  assertThat "a linear field makes a type without Drop linear"
    ((discards []).toOption == some (some (.discard 0)))
  assertThat "a type that implements Drop is Discard whatever its fields are"
    ((discards [dropImpl]).toOption == some none)
  -- a proof field asks nothing; a `where` clause asks its bounds
  let small := node "StructItem" [tok "Struct" "struct",tok "Ident" "Small",
    node "FieldList" [node "Field" [tok "Ident" "n",ty "u32"],
      node "Field" [tok "Ident" "h",node "ProofType" [tok "At" "@",ty "True"]]]]
  let tag := node "TraitItem" [tok "Trait" "trait",tok "Ident" "Tag",node "ItemList" []]
  let tagImpl := node "ImplItem" [tok "Impl" "impl",ty "Tag",tok "For" "for",ty "u32",node "ItemList" []]
  let tagged := node "StructItem" [tok "Struct" "struct",tok "Ident" "Tagged",
    node "Generics" [node "GenericParam" [tok "Ident" "T"]],
    node "WhereClause" [tok "Where" "where",node "WherePred" [ty "T",node "Bounds" [node "Bound" [ty "Tag"]]]],
    node "FieldList" [node "Field" [tok "Ident" "t",ty "T"]]]
  let f := sourceFile [small,tag,tagImpl,tagged]
  let ds := f.src.nodes 0
  let p := (f.src.nodes ((f.src.child ds[3]! "Generics").getD 0))[0]!
  let f := named f "T" (.loc ((f.src.child p "Ident").getD 0) "generic")
  let w := prepare (build #[f])
  let discard (t : Ty) := Queries.checkRequirements w plainScope #[] [(t,false,true)] #[]
  assertThat "a proof field leaves its struct Discard"
    ((discard (.adt (keyOf f ds[0]!) [])).toOption == some none)
  assertThat "a type meeting its where clause is a type"
    ((discard (.adt (keyOf f ds[3]!) [.int "u32"])).toOption == some none)
  assertThat "a type not meeting its where clause is refused"
    ((discard (.adt (keyOf f ds[3]!) [.bool])).toOption != some none)
  -- `T: Logical` is asked where the type is written: it adds nothing to the
  -- data's other classes, and hides no requirement written next to it
  let marked (bounds : List Tree) (arg : Ty) := Id.run do
    let data := node "StructItem" [tok "Struct" "struct",tok "Ident" "Marked",
      node "Generics" [node "GenericParam" [tok "Ident" "T",node "Bounds" (bounds.map fun b => node "Bound" [b])]],
      node "FieldList" [node "Field" [tok "Ident" "mark",ty "u8"]]]
    let f := named (sourceFile [data,tag,tagImpl]) "Logical" (.builtin "marker" "Logical")
    let ds := f.src.nodes 0
    let w := prepare (build #[f])
    return Queries.checkRequirements w plainScope #[] [(.adt (keyOf f ds[0]!) [arg],false,true)] #[]
  assertThat "a logical type parameter leaves its struct Discard"
    ((marked [ty "Logical"] .nat).toOption == some none)
  assertThat "a trait next to Logical is still required"
    ((marked [ty "Logical",ty "Tag"] .nat).toOption != some none)
  -- `Ambient` is checked on the declaration, as `Phantom` is
  let ambient := node "StructItem" [tok "Struct" "struct",tok "Ident" "Empty",
    node "Bounds" [node "Bound" [ty "Ambient"]],node "FieldList" []]
  let f := named (sourceFile [ambient]) "Ambient" (.builtin "marker" "Ambient")
  let w := prepare (build #[f])
  assertThat "an ambient struct is Discard"
    ((Queries.checkRequirements w plainScope #[] [(.adt (keyOf f (f.src.nodes 0)[0]!) [],false,true)] #[]).toOption == some none)
  IO.println "Source generic query adapter regressions passed"

#eval run
end Reference.GenericQueriesTests
