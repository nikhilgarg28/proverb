/-
Writes core programs in the serialized form of
`compiler/crates/core/SCHEMA.md`, with what the model says about each.

  export litmus <dir>        one file per litmus program
  export chapter13 <dir>     the chapter 13 programs (`CoreSpec.Export`), each
                             with its text (`CoreSpec.Print`): a
                             prelude and one file per program
  export fuzz <n> <file>     n random programs, one per line
  export search <n> <file>   n random questions for the proof search, one per line

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/
import Proverb
open Proverb

namespace Export

def jstr (s : String) : String :=
  let esc := s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if c.toNat < 32 then
      let low := c.toNat % 16
      let hex := Char.ofNat (if low < 10 then 48 + low else 87 + low)
      "\\u00" ++ toString (c.toNat / 16) ++ String.singleton hex
    else String.singleton c
  "\"" ++ String.join esc ++ "\""

def jarr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def jobj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => jstr k ++ ":" ++ v) ++ "}"

def jbool (b : Bool) : String := if b then "true" else "false"

def jopt (o : Option String) : String := o.getD "null"

/-- A constructor with its fields. -/
def con (name : String) (fields : List String) : String :=
  match fields with
  | [] => jstr name
  | [x] => jobj [(name, x)]
  | xs => jobj [(name, jarr xs)]

def mode : Mode → String
  | .val => jstr "Val" | .shr => jstr "Shr" | .mut => jstr "Mut"

partial def term : Term → String
  | .var x => con "Var" [jstr x]
  | .nat n => if n < 2^64 then con "Nat" [toString n] else con "BigNat" [jstr (toString n)]
  | .bool b => con "Bool" [jbool b]
  | .const c => con "Const" [jstr c]
  | .bytes text => con "Bytes" [jstr text]
  | .app f a => con "App" [term f, term a]

partial def ty : Ty → String
  | .param n => con "Param" [jstr n]
  | .apply n ts is => con "Apply" [jstr n,jarr (ts.map ty),jarr (is.map term)]
  | .assoc n s ts is m js => con "Assoc" [jstr n,ty s,jarr (ts.map ty),
      jarr (is.map term),jstr m,jarr (js.map term)]
  | .int b => con "Int" [toString b]
  | .sint b => con "SInt" [toString b]
  | .targetInt b sign => con "TargetInt" [toString b,jbool sign]
  | .bool => jstr "Bool"
  | .char => jstr "Char"
  | .float w => con "Float" [toString w]
  | .unit => jstr "Unit"
  | .ptr t => con "Ptr" [ty t]
  | .named n => con "Named" [jstr n]
  | .indexed n is => con "Indexed" [jstr n, jarr (is.map term)]
  | .perm k i => con "Perm" [jstr k, term i]
  | .array t n => con "Array" [ty t, toString n]
  | .slice t => con "Slice" [ty t]
  | .str => jstr "Str"
  | .fnPtr ps r => con "FnPtr" [jarr (ps.map fun (m, t) => jarr [mode m, ty t]), ty r]
  | .externFn ps r => con "ExternFn" [jarr (ps.map ty), ty r]

def application (a : TraitApplication) : String := jobj [
  ("name",jstr a.name),("receiver",ty a.receiver),
  ("types",jarr (a.types.map ty)),("indices",jarr (a.indices.map term))]

def target : CallTarget → String
  | .function n ts is => con "Function" [jstr n,jarr (ts.map ty),jarr (is.map term)]
  | .member a n ts is => con "Member" [application a,jstr n,jarr (ts.map ty),jarr (is.map term)]

def root : Root → String
  | .loc x => con "Loc" [jstr x]
  | .stat x => con "Stat" [jstr x]

def ix : Ix → String
  | .loc x => con "Loc" [jstr x]
  | .lit n => con "Lit" [toString n]

def place : Place → String
  | .loc x => con "Loc" [jstr x]
  | .field x f => con "Field" [jstr x, jstr f]
  | .elem r i => con "Elem" [root r, ix i]
  | .range r lo hi => con "Range" [root r, ix lo, ix hi]
  | .stat x => con "Stat" [jstr x]

def operand : Operand → String
  | .copy p => con "Copy" [place p]
  | .move p => con "Move" [place p]
  | .nat n => con "Nat" [toString n]
  | .integer w sign n => con "Integer" [toString w, jbool sign, jstr (toString n)]
  | .targetInteger w sign n => con "TargetInteger" [toString w,jbool sign,jstr (toString n)]
  | .char n => con "Char" [toString n]
  | .bool b => con "Bool" [jbool b]
  | .unit => jstr "Unit"
  | .fnAddr f => con "FnAddr" [jstr f]
  | .fnInstance t => con "FnInstance" [target t]

def arg : Arg → String
  | .val o => con "Val" [operand o]
  | .shr p => con "Shr" [place p]
  | .mut p => con "Mut" [place p]

def larg : LArg → String
  | .own k => con "Own" [jstr k]
  | .shr k => con "Shr" [jstr k]
  | .mut k => con "Mut" [jstr k]

def strs (xs : List String) : String := jarr (xs.map jstr)

def unary : UnaryOp → String
  | .charCode => jstr "CharCode"
  | .charFrom => jstr "CharFrom"
  | .floatFromBits => jstr "FloatFromBits"
  | .floatToBits => jstr "FloatToBits"

def rval : RVal → String
  | .unary op o => con "Unary" [unary op, operand o]
  | .use o => con "Use" [operand o]
  | .prim op a b => con "Prim" [jstr op, operand a, operand b]
  | .call f args largs binds => con "Call" [jstr f, jarr (args.map arg), jarr (largs.map larg), strs binds]
  | .instance t args largs binds => con "Instance" [target t,jarr (args.map arg),jarr (largs.map larg),strs binds]
  | .construct t fs => con "Construct" [ty t,jarr (fs.map fun (n,o) => jarr [jstr n,operand o])]
  | .variant t v os => con "Variant" [ty t,jstr v,jarr (os.map operand)]
  | .struct n fields => con "Struct" [jstr n, jarr (fields.map fun (f, o) => jarr [jstr f, operand o])]
  | .enum n v args => con "Enum" [jstr n, jstr v, jarr (args.map operand)]
  | .array os => con "Array" [jarr (os.map operand)]
  | .emptyArray t => con "EmptyArray" [ty t]
  | .arrayRepeat o n => con "ArrayRepeat" [operand o, toString n]
  | .len p => con "Len" [place p]
  | .callPtr o args => con "CallPtr" [operand o, jarr (args.map arg)]

private def deedProof (proof : DeedProof) : String :=
  let predicate := (Lean.toJson proof.predicate).compress
  if proof.captures.isEmpty then predicate
  else jobj [("predicate",predicate),("captures",strs proof.captures)]

private def deedInput : DeedInput → String
  | .term proof => (Lean.toJson proof).compress
  | .required site proof => jobj [("required",jstr site),("proof",deedProof proof)]

private def deedIndex (index : DeedIndex) : String :=
  jobj [("value", (Lean.toJson index.value).compress),
    ("equality", jopt (index.equality.map fun proof => (Lean.toJson proof).compress))]

private def deedType (t : DeedType) : String := jobj [("carrier",ty t.carrier),
  ("asset",(Lean.toJson t.asset).compress), ("stake",(Lean.toJson t.stake).compress)]

private def packProofs (proofs : List (String × DeedEquality)) : String :=
  jarr (proofs.map fun (field,p) => jarr [jstr field,
    jobj [("asset",jopt (p.asset.map fun e => (Lean.toJson e).compress)),
      ("stake",jopt (p.stake.map fun e => (Lean.toJson e).compress))]])

private def deedRecord : DeedRecordStep → String
  | .declare name fields => con "Declare" [jstr name,
      jarr (fields.map fun (field,t) => jarr [jstr field,deedType t])]
  | .declareLinear name fields => con "DeclareLinear" [jstr name,
      jarr (fields.map fun (field,t) => jarr [jstr field,deedType t])]
  | .end_ name => con "End" [jstr name]
  | .put name field deed => con "Put" [jstr name,jstr field,jstr deed]
  | .take name field deed => con "Take" [jstr name,jstr field,jstr deed]
  | .pack name proofs => con "Pack" [jstr name,packProofs proofs]
  | .packAs name permission values proofs => con "PackAs"
      [jstr name,ty permission,jarr (values.map fun value => (Lean.toJson value).compress),packProofs proofs]
  | .unpack name => con "Unpack" [jstr name]
  | .move source destination => con "Move" [jstr source, jstr destination]
  | .borrow name field destination => con "Borrow" [jstr name, jstr field, jstr destination]
  | .borrowMut name field destination => con "BorrowMut" [jstr name, jstr field, jstr destination]
  | .borrowAs name permission field destination m => con "BorrowAs"
      [jstr name,ty permission,jstr field,jstr destination,mode m]
  | .release loan => con "Release" [jstr loan]

mutual
partial def stmt : Stmt → String
  | .skip => jstr "Skip"
  | .seq a b => jobj [("Block", jarr (flat (.seq a b)))]
  | .var x t => con "Var" [jstr x, ty t]
  | .assign p r => con "Assign" [place p, rval r]
  | .step g largs binds => con "Step" [jstr g, jarr (largs.map larg), strs binds]
  | .stepInstance f largs binds => con "StepInstance" [target f, jarr (largs.map larg), strs binds]
  | .logicalIf condition yes no =>
      con "LogicalIf" [(Lean.toJson condition).compress, stmt yes, stmt no]
  | .deedStep (.snapshot name t) => con "DeedStep" [con "Snapshot" [jstr name, ty t]]
  | .deedStep (.captureSnapshot name t capture) =>
      con "DeedStep" [con "CaptureSnapshot" [jstr name, ty t, jstr capture]]
  | .deedStep (.create carrier value validity asset deed) =>
      con "DeedStep" [con "Create" [ty carrier, (Lean.toJson value).compress,
        deedInput validity, jstr asset, jstr deed]]
  | .deedStep (.split deed left right first second) =>
      con "DeedStep" [con "Split" [jstr deed, (Lean.toJson left).compress,
        (Lean.toJson right).compress, jstr first, jstr second]]
  | .deedStep (.join first second deed) => con "DeedStep" [con "Join" [jstr first, jstr second, jstr deed]]
  | .deedStep (.transfer source indices destination) =>
      con "DeedStep" [con "Transfer" [jstr source,
        jopt (indices.map fun (asset, stake) => jarr [deedIndex asset, deedIndex stake]),
        jstr destination]]
  | .deedStep (.record operation) => con "DeedStep" [con "Record" [deedRecord operation]]
  | .deedStep (.validate deed proof) => con "DeedStep" [con "Validate" [jstr deed, jstr proof]]
  | .deedStep (.validateProof deed proof predicate) =>
      con "DeedStep" [con "ValidateProof" [jstr deed, jstr proof, deedProof predicate]]
  | .deedStep (.exportProof name evidence predicate) =>
      con "DeedStep" [con "ExportProof" [jstr name, (Lean.toJson evidence).compress, deedProof predicate]]
  | .deedStep (.exportValue name index domain) =>
      con "DeedStep" [con "ExportValue" [jstr name, toString index, deedProof domain]]
  | .deedStep (.importProof site name predicate) =>
      con "DeedStep" [con "ImportProof" [jstr site, jstr name, deedProof predicate]]
  | .deedStep (.update deed value frame result) =>
      con "DeedStep" [con "Update" [jstr deed, (Lean.toJson value).compress,
        deedInput frame, jstr result]]
  | .deedStep (.validateTwo first second distinct proof) =>
      con "DeedStep" [con "ValidateTwo" [jstr first, jstr second, deedInput distinct, jstr proof]]
  | .deedStep (.validateTwoProof first second distinct proof predicate) =>
      con "DeedStep" [con "ValidateTwoProof" [jstr first, jstr second, deedInput distinct,
        jstr proof, deedProof predicate]]
  | .deedStep (.call name arguments deeds results) =>
      con "DeedStep" [con "Call" [jstr name, jarr (arguments.map fun arg => (Lean.toJson arg).compress),
        jarr (deeds.map larg), strs results]]
  | .deedStep (.callInstance f arguments deeds results) =>
      con "DeedStep" [con "CallInstance" [target f, jarr (arguments.map fun arg => (Lean.toJson arg).compress),
        jarr (deeds.map larg), strs results]]
  | .deedStep (.runtimeCall destination name runtime logical deeds results) =>
      con "DeedStep" [con "RuntimeCall" [place destination, jstr name, jarr (runtime.map arg),
        jarr (logical.map fun value => (Lean.toJson value).compress), jarr (deeds.map larg), strs results]]
  | .deedStep (.runtimeCallInstance destination receiver runtime logical deeds results) =>
      con "DeedStep" [con "RuntimeCallInstance" [place destination, target receiver, jarr (runtime.map arg),
        jarr (logical.map fun value => (Lean.toJson value).compress), jarr (deeds.map larg), strs results]]
  | .deedStep (.return_ values deeds) =>
      con "DeedStep" [con "Return" [jarr (values.map fun value => (Lean.toJson value).compress), strs deeds]]
  | .deedStep (.runtimeReturn value logical deeds) =>
      con "DeedStep" [con "RuntimeReturn" [operand value,
        jarr (logical.map fun result => (Lean.toJson result).compress), strs deeds]]
  | .take k p => con "Take" [jstr k, place p]
  | .put p k => con "Put" [place p, jstr k]
  | .unpack x => con "Unpack" [jstr x]
  | .destruct x => con "Destruct" [jstr x]
  | .pack x => con "Pack" [jstr x]
  | .caseE o as => con "CaseE" [operand o, jarr (arms as)]
  | .casePlace m p as => con "CasePlace" [match m with | .borrow m => mode m | .moveBound => jstr "MoveBound" | .shareBound => jstr "ShareBound", place p, jarr (arms as)]
  | .loop l b => con "Loop" [jstr l, stmt b]
  | .brk l => con "Brk" [jstr l]
  | .cont l => con "Cont" [jstr l]
  | .ret o gives => con "Ret" [operand o, strs gives]
  | .returnPlace p gives => con "ReturnPlace" [place p, strs gives]
  | .eliminateFalse => jstr "EliminateFalse"
  | .abort => jstr "Abort"
  | .end_ x => con "End" [jstr x]
  | .drop p => con "Drop" [place p]
  | .let_ h p => con "Let" [jstr h, term p]
  | .hold x m p => con "Hold" [jstr x, mode m, place p]
  | .holdCall x f args largs binds => con "HoldCall" [jstr x, jstr f, jarr (args.map arg), jarr (largs.map larg), strs binds]
  | .holdCallInstance x f args largs binds => con "HoldCallInstance" [jstr x, target f, jarr (args.map arg), jarr (largs.map larg), strs binds]
  | .release x => con "Release" [jstr x]
  | .enter v f x binds => con "Enter" [jstr v, jstr f, jstr x, strs binds]
  | .enterInstance v enter exit x binds =>
      con "EnterInstance" [jstr v, target enter, target exit, jstr x, strs binds]
/-- A chain of `seq` as a list. -/
partial def flat : Stmt → List String
  | .seq a b => flat a ++ flat b
  | .skip => []
  | s => [stmt s]
partial def arms : Arms → List String
  | .nil => []
  | .cons v binds s rest =>
      jobj [("variant", jstr v), ("binds", strs binds), ("body", stmt s)] :: arms rest
end

def param (p : Param) : String := jobj [("name", jstr p.name), ("mode", mode p.mode), ("ty", ty p.ty)]

def linkage : Linkage → String
  | .internal => jstr "Internal"
  | .c => jstr "C"
  | .exported name => jobj [("Export", jstr name)]

def intrinsic : Intrinsic → String
  | .readSharedRef => jstr "ReadSharedRef"
  | .borrowSharedRef => jstr "BorrowSharedRef"
  | .beginSharedLifetime => jstr "BeginSharedLifetime"
  | .beginMutableLifetime => jstr "BeginMutableLifetime"
  | .endMutableLifetime => jstr "EndMutableLifetime"
  | .borrowMutableRef => jstr "BorrowMutableRef"
  | .freezeMutableRef => jstr "FreezeMutableRef"
  | .endSharedLifetime => jstr "EndSharedLifetime"

def fnDecl (f : FnDecl) : String := jobj ([
  ("name", jstr f.name),
  ("params", jarr (f.params.map param)),
  ("lparams", strs f.lparams),
  ("needs", jarr (f.needs.map param)),
  ("needs_p", jarr (f.needsP.map term)),
  ("ret", ty f.ret),
  ("gives", jarr (f.gives.map fun (k, t) => jarr [jstr k, ty t])),
  ("gives_p", jarr (f.givesP.map term)),
  ("body", jopt (f.body.map stmt))] ++
  (f.trusted.toList.map fun reason => ("trusted",jstr reason)) ++
  (f.intrinsic.toList.map fun binding => ("intrinsic",intrinsic binding)) ++
  (if f.permissionStep then [("permission_step","true")] else []) ++
  (f.deedContract.toList.map fun c =>
    ("deed_contract", jobj ([
      ("domains",jarr (c.domains.map fun d => (Lean.toJson d).compress)),
      ("needs",jarr (c.needs.map fun n => jobj [("name",jstr n.name),("mode",mode n.mode),("ty",deedType n.ty)])),
      ("gives",jarr (c.gives.map deedType))] ++
      (if c.sharedRecords.isEmpty then [] else [("shared_records",jarr (c.sharedRecords.map fun (n,t) => jarr [jstr n,ty t]))]) ++
      (if c.ownedRecords.isEmpty then [] else [("owned_records",jarr (c.ownedRecords.map fun (n,t) => jarr [jstr n,ty t]))]) ++
      (if c.mutableRecords.isEmpty then [] else [("mutable_records",jarr (c.mutableRecords.map fun (n,t) => jarr [jstr n,ty t]))]) ++
      (if c.postRecordDomains.isEmpty then [] else [("post_record_domains",jarr (c.postRecordDomains.map fun t => (Lean.toJson t).compress))]) ++
      (if c.results.isEmpty then [] else [("results",jarr (c.results.map fun t => (Lean.toJson t).compress))]) ++
      (if c.recordGives.isEmpty then [] else [("record_gives",jarr (c.recordGives.map ty))]) ++
      (if c.recordResultIndices.isEmpty then [] else [("record_result_indices",
        jarr (c.recordResultIndices.map fun (name,i) => jarr [jstr name,toString i]))]) ++
      (if c.indexInputs.isEmpty then [] else [("index_inputs",strs c.indexInputs)])))) ++
  (if f.lresults.isEmpty then [] else [("lresults", strs f.lresults)]) ++
  (if f.retMode == .val then [] else [("ret_mode", mode f.retMode)]) ++
  (f.typedPostcondition.toList.map fun p => ("typed_postcondition", jobj ([
    ("condition",(Lean.toJson p.condition).compress),
    ("proof",(Lean.toJson p.proof).compress)] ++
    (p.requirement.toList.map fun r => ("requirement",(Lean.toJson r).compress)) ++
    (if p.entryRangeParameters.isEmpty then [] else [("entry_range_parameters",jarr (p.entryRangeParameters.map toString))]) ++
    (if p.entryRangeFields.isEmpty then [] else [("entry_range_fields",(Lean.toJson p.entryRangeFields).compress)]) ++
    (if p.models.isEmpty then [] else [("models",jarr (p.models.map ty))]) ++
    (if p.evidence.isEmpty then [] else [("evidence",jarr (p.evidence.map application))]) ++
    (p.proofArguments.toList.map fun a => ("proof_arguments",jobj [
      ("models",jarr (a.models.map ty)),("evidence",jarr (a.evidence.map application))]))))) ++
  (if f.linkage == .internal then [] else [("linkage", linkage f.linkage)]))

def typeParameter (a : TypeParameter) : String := jobj [
  ("name",jstr a.name),("copy",jbool a.copy),("discard",jbool a.discard)]

def genericFn (f : GenericFnDecl) : String := jobj [
  ("parameters",jarr (f.parameters.map typeParameter)),
  ("bounds",jarr (f.bounds.map application)),
  ("equalities",jarr (f.equalities.map fun (a,b) => jarr [ty a,ty b])),
  ("definition",fnDecl f.definition),("logical",jbool f.logical)]

private def modelOriginFields (origin : Option ModelOrigin) : List (String × String) :=
  origin.toList.map fun value => ("model_origin",jobj [
    ("name",jstr value.name),("arguments",(Lean.toJson value.arguments).compress)])

def structDecl (d : StructDecl) : String := jobj ([
  ("name",jstr d.name),("linkage",linkage d.linkage),
  ("fields",jarr (d.fields.map fun (n,t) => jarr [jstr n,ty t])),
  ("copy",jbool d.copy),("plain",jbool d.plain),("linear",jbool d.linear),
  ("invariants",jarr (d.invariants.map term))] ++
  (if d.sharedReference then [("representation",jstr "SharedReference")]
   else if d.mutableReference then [("representation",jstr "MutableReference")] else []) ++
  modelOriginFields d.modelOrigin)

def enumDecl (d : EnumDecl) : String := jobj ([
  ("name",jstr d.name),("linkage",linkage d.linkage),
  ("variants",jarr (d.variants.map fun (n,ts) => jarr [jstr n,jarr (ts.map ty)])),
  ("copy",jbool d.copy),("plain",jbool d.plain)] ++ modelOriginFields d.modelOrigin)

def genericStruct (d : GenericStructDecl) : String := jobj [
  ("parameters",jarr (d.parameters.map typeParameter)),("indices",strs d.indices),
  ("bounds",jarr (d.bounds.map application)),("definition",structDecl d.definition)]

def genericEnum (d : GenericEnumDecl) : String := jobj [
  ("parameters",jarr (d.parameters.map typeParameter)),("indices",strs d.indices),
  ("bounds",jarr (d.bounds.map application)),("linear",jbool d.linear),("definition",enumDecl d.definition)]

def traitDecl (d : TraitDecl) : String := jobj (
  (if d.charter then [("charter",jbool true)] else []) ++
  (d.charterAsset.toList.map fun name => ("charter_asset",jstr name)) ++
  (if d.logicalModels.isEmpty then [] else [("logical_models",strs d.logicalModels)]) ++
  (if d.logicalSelfSnapshot then [("logical_self_snapshot",jbool true)] else []) ++
  (d.logicalInterface.toList.map fun t => ("logical_interface", (Lean.toJson t).compress)) ++ [
  ("name",jstr d.name),("parameters",jarr (d.parameters.map typeParameter)),
  ("indices",strs d.indices),("bounds",jarr (d.bounds.map application)),
  ("members",jarr (d.members.map genericFn)),
  ("associated",jarr (d.associated.map fun a => jobj [
    ("name",jstr a.name),("indices",strs a.indices),("copy",jbool a.copy),
    ("discard",jbool a.discard),("bounds",jarr (a.bounds.map application))]))])

def implDecl (d : ImplDecl) : String := jobj (
  (d.logicalWitness.toList.map fun t => ("logical_witness", (Lean.toJson t).compress)) ++ [
  ("name",jstr d.name),("parameters",jarr (d.parameters.map typeParameter)),
  ("indices",strs d.indices),("application",application d.application),
  ("bounds",jarr (d.bounds.map application)),
  ("equalities",jarr (d.equalities.map fun (a,b) => jarr [ty a,ty b])),
  ("members",jarr (d.members.map genericFn)),
  ("associated",jarr (d.associated.map fun a => jobj [
    ("name",jstr a.name),("indices",strs a.indices),("value",ty a.value)]))])

private def permissionLayout (layout : PermissionRecordLayout) : String := jobj [
  ("indices",jarr (layout.indices.map fun ty => (Lean.toJson ty).compress)),
  ("values",jarr (layout.values.map fun (name,ty) => jarr [jstr name,(Lean.toJson ty).compress])),
  ("fields",jarr (layout.fields.map fun (name,ty) => jarr [jstr name,deedType ty]))]

private def genericPermission (d : GenericPermissionDecl) : String := jobj ([
  ("name",jstr d.name), ("parameters",jarr (d.parameters.map typeParameter)),
  ("indices",strs d.indices), ("discard",jbool d.discard)] ++
  (if d.bounds.isEmpty then [] else [("bounds",jarr (d.bounds.map application))]) ++
  (d.layout.toList.map fun layout => ("layout",permissionLayout layout)))

def generics (p : Program) : String := jobj ([
  ("functions",jarr (p.genericFns.map genericFn)),("structs",jarr (p.genericStructs.map genericStruct)),
  ("enums",jarr (p.genericEnums.map genericEnum)),("traits",jarr (p.traits.map traitDecl)),
  ("impls",jarr (p.impls.map implDecl))] ++
  (if p.genericPermissions.isEmpty then [] else [("permissions",jarr (p.genericPermissions.map genericPermission))]))

def program (p : Program) : String := jobj ([
  ("structs", jarr (p.structs.map fun d => jobj ([
    ("name", jstr d.name),
    ("fields", jarr (d.fields.map fun (f, t) => jarr [jstr f, ty t])),
    ("copy", jbool d.copy), ("plain", jbool d.plain), ("linear", jbool d.linear), ("invariants", jarr (d.invariants.map term))] ++
    (if d.sharedReference then [("representation",jstr "SharedReference")]
   else if d.mutableReference then [("representation",jstr "MutableReference")] else []) ++
    modelOriginFields d.modelOrigin ++
    (if d.linkage == .internal then [] else [("linkage", linkage d.linkage)])))),
  ("enums", jarr (p.enums.map fun d => jobj ([
    ("name", jstr d.name),
    ("variants", jarr (d.variants.map fun (v, ts) => jarr [jstr v, jarr (ts.map ty)])),
    ("copy", jbool d.copy), ("plain", jbool d.plain)] ++
    modelOriginFields d.modelOrigin ++
    (if d.linkage == .internal then [] else [("linkage", linkage d.linkage)])))),
  ("perms", jarr (p.perms.map fun (k, l) => jarr [jstr k, jbool l])),
  ("fns", jarr (p.fns.map fnDecl))] ++
  (match p.pointerBits with
    | some bits => [("target", jobj [("pointer_width", jstr (if bits == 32 then "W32" else "W64")), ("endian", jstr "Little")])]
    | none => []) ++
  (if p.logicalDefinitions.isEmpty then [] else
    [("logical_definitions", (Lean.toJson p.logicalDefinitions).compress)]) ++
  (if p.genericFns.isEmpty && p.genericStructs.isEmpty && p.genericEnums.isEmpty && p.genericPermissions.isEmpty &&
      p.traits.isEmpty && p.impls.isEmpty then [] else [("generics",generics p)]) ++
  (if p.typeExports.isEmpty then [] else
    [("type_exports", jarr (p.typeExports.map fun (n, t) => jarr [jstr n, ty t]))]) ++
  (if p.scopes.isEmpty then [] else
    [("scopes", jarr (p.scopes.map fun (e, x) => jarr [jstr e, jstr x]))]) ++
  (if p.statics.isEmpty then [] else
    [("statics", jarr (p.statics.map fun d => jobj [("name", jstr d.name), ("ty", ty d.ty),
      ("init", term d.init), ("mut", jbool d.isMut)]))]))

def outcome : Outcome → String
  | .returned v => s!"returns {v}"
  | .aborted => "aborts"
  | .stuck why => s!"stuck: {why}"
  | .outOfFuel => "out of fuel"

def verdict (r : Except String Unit) : String × Option String :=
  match r with
  | .ok _ => ("accept", none)
  | .error e => ("reject", some e)

/-- A file name from a test's name. -/
def slug (s : String) : String :=
  let cs := s.toList.map fun c => if c.isAlphanum then c.toLower else '-'
  let rec squeeze : List Char → List Char
    | '-' :: '-' :: rest => squeeze ('-' :: rest)
    | c :: rest => c :: squeeze rest
    | [] => []
  String.ofList (((squeeze cs).dropWhile (· == '-')).reverse.dropWhile (· == '-')).reverse

def fixture (t : Litmus.Test) (kernelEnvironment : Option Lean.Environment := none) : String :=
  let (v, e) := verdict (checkProgram t.prog kernelEnvironment)
  jobj [
    ("name", jstr t.name),
    ("rule", jstr t.rule),
    ("expect", jstr (if t.accept then "accept" else "reject")),
    ("run", jopt (t.run.map fun o => jstr (outcome o))),
    ("lean", jobj [
      ("verdict", jstr v),
      ("error", jopt (e.map jstr)),
      ("outcome", jstr (outcome (runMain t.prog)))]),
    ("program", program t.prog)]

def fuzzLine (seed : Nat) (env : Lean.Environment) : String :=
  let p := Fuzz.genProgram seed
  let (v, e) := verdict (checkProgram p (some env))
  jobj [("seed", toString seed), ("verdict", jstr v), ("error", jopt (e.map jstr)),
    ("outcome", jstr (outcome (runMain p))), ("program", program p)]

/-! Random questions for the proof search: some facts and a goal, built from
a few variables, small and large literals, sums, differences, products, and
one function the search knows nothing of. -/

def rnd (s n : Nat) : Nat × Nat :=
  let s := (s * 1103515245 + 12345) % 2147483648
  ((s / 65536) % (max n 1), s)

def searchVars : List Term := ["a", "b", "c", "d"].map Term.var

/-- With `big`, sometimes a large literal: about the largest `u64`, about the
largest `i128`, where the compiler's arithmetic changes representation, or
past the largest `u128`. -/
def genLit (s : Nat) (big : Bool) : Term × Nat :=
  let (k, s) := rnd s 40
  if big && k == 0 then (.nat (2^64 - 1), s)
  else if big && k == 1 then (.nat (2^127 - 1), s)
  else if big && k == 4 then (.nat (2^127), s)
  else if big && k == 2 then (.nat (2^128 + 17), s)
  else if k == 2 then (.nat 2147483648, s)
  else let (n, s) := rnd s 5; (.nat n, s)

/-- Products and rewritten equalities include large literals, exercising
unbounded evaluation and numbers of any size in `linear`. -/
partial def genArith (s depth : Nat) (big : Bool) : Term × Nat :=
  let (k, s) := rnd s (if depth == 0 then 4 else 12)
  if k < 3 then let (i, s) := rnd s 4; (searchVars.getD i (.nat 0), s)
  else if k == 3 then genLit s big
  else if k < 9 then
    let (x, s) := genArith s (depth - 1) big
    let (y, s) := genArith s (depth - 1) big
    (Term.mk2 (if k < 7 then "add" else "sub") x y, s)
  else
    let (x, s) := genArith s (depth - 1) big
    let (y, s) := genArith s (depth - 1) big
    if k == 9 then let (n, s) := genLit s big; (Term.mk2 "mul" n x, s)
    else if k == 10 then (Term.mk2 "mul" x y, s)
    else (.app (.const "f") x, s)

partial def genProp (s depth : Nat) : Term × Nat :=
  let (k, s) := rnd s 16
  if k == 0 then (.var "p", s)
  else if k == 1 && depth > 0 then let (q, s) := genProp s (depth - 1); (q.not_, s)
  else if k == 2 then (.app (.const "even") (.var "a"), s)
  else
    let (o, s) := rnd s 4
    let op := ["lt", "le", "eq", "ne"].getD o "lt"
    let (x, s) := genArith s 2 true
    let (y, s) := genArith s 2 true
    let (neg, s) := rnd s 5
    let q := Term.mk2 op x y
    (if neg == 0 then q.not_ else q, s)

def genQuestion (seed : Nat) : List Term × Term :=
  let (n, s) := rnd (seed * 7919 + 17) 7
  let (facts, s) := (List.range n).foldl (fun (acc : List Term × Nat) _ =>
    let (f, s) := genProp acc.2 1
    (acc.1 ++ [f], s)) ([], s)
  (facts, (genProp s 1).1)

def searchLine (seed : Nat) : String :=
  let (facts, goal) := genQuestion seed
  jobj [("seed", toString seed), ("facts", jarr (facts.map term)), ("goal", term goal),
    ("proved", jbool (Term.provable facts goal)),
    ("linear", jbool (Term.Lin.linear (facts.map (Term.norm facts)) (Term.norm facts goal)))]

end Export

def main (args : List String) : IO UInt32 := do
  match args with
  | ["litmus", dir] =>
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      IO.FS.createDirAll dir
      let tests := Litmus.tests ++ GenericLitmus.tests ++ SignedModelLitmus.tests ++ AggregateModelLitmus.tests ++ EnumModelLitmus.tests ++ EnumMatchLitmus.tests ++ EnumLoopLitmus.tests ++ TypedPostconditionLitmus.tests ++ TypedRequirementLitmus.tests ++ LogicalWitnessLitmus.tests ++ LogicalEvidenceLitmus.tests ++ MemberCertificateLitmus.tests
      for t in tests do
        let kind := if t.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug t.name}.{kind}.json" (Export.fixture t (some env) ++ "\n")
      IO.println s!"wrote {tests.length} programs to {dir}"
      pure 0
  | ["chapter13", dir] =>
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      IO.FS.createDirAll dir
      let base := CoreSpec.Kernel.Lists.withLists (CoreSpec.Kernel.Integers.withIntegers (CoreSpec.Kernel.Pointers.withPointers (CoreSpec.Kernel.DeedLitmus.withWitnesses (CoreSpec.Kernel.Deeds.withDeeds {env}))))
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let programs := CoreSpec.Kernel.DeedLitmus.programs base ++ CoreSpec.Kernel.KernelLitmus.programs base
        ++ CoreSpec.Kernel.PrimRunLitmus.programs base
        ++ CoreSpec.Kernel.GenericRunLitmus.programs base
        ++ CoreSpec.Kernel.TraitValueLitmus.programs base
        ++ CoreSpec.Kernel.ScopeLitmus.programs base
      for (name, P) in programs do
        let f ← match CoreSpec.Kernel.fixture prelude name P with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" (CoreSpec.Print.program f.program)
      let fills := CoreSpec.Kernel.KernelLitmus.fillPrograms base
      for (name, P) in fills do
        let f ← match CoreSpec.Kernel.fillFixture prelude name P with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" (CoreSpec.Print.program f.program)
      IO.println s!"wrote {programs.length + fills.length} programs to {dir}"
      pure 0
  | ["fuzz", n, file] =>
      let some count := n.toNat? | do IO.eprintln "fuzz: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        h.putStrLn (Export.fuzzLine seed env)
      IO.println s!"wrote {count} random programs to {file}"
      pure 0
  | ["witness", n, file] =>
      let some count := n.toNat? | do IO.eprintln "witness: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := LogicalWitnessLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"witness seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated logical witnesses to {file}"
      pure 0
  | ["generic-witness", n, file] =>
      let some count := n.toNat? | do IO.eprintln "generic-witness: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := LogicalWitnessLitmus.generatedGeneric seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"generic-witness seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated generic logical witnesses to {file}"
      pure 0
  | ["certificate", n, file] =>
      let some count := n.toNat? | do IO.eprintln "certificate: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := TypedPostconditionLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"certificate seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated generic certificates to {file}"
      pure 0
  | ["comparison-certificate", n, file] =>
      let some count := n.toNat? | do IO.eprintln "comparison-certificate: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := TypedPostconditionLitmus.generatedComparison seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"comparison-certificate seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated comparison certificates to {file}"
      pure 0
  | ["signed-model", n, file] =>
      let some count := n.toNat? | do IO.eprintln "signed-model: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := SignedModelLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"signed-model seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated signed model certificates to {file}"
      pure 0
  | ["aggregate-model", n, file] =>
      let some count := n.toNat? | do IO.eprintln "aggregate-model: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := AggregateModelLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"aggregate-model seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated aggregate model certificates to {file}"
      pure 0
  | ["enum-model", n, file] =>
      let some count := n.toNat? | do IO.eprintln "enum-model: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := EnumModelLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"enum-model seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated enum model certificates to {file}"
      pure 0
  | ["enum-match", n, file] =>
      let some count := n.toNat? | do IO.eprintln "enum-match: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := EnumMatchLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"enum-match seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated enum match certificates to {file}"
      pure 0
  | ["enum-loop", n, file] =>
      let some count := n.toNat? | do IO.eprintln "enum-loop: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := EnumLoopLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"enum-loop seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated enum loop certificates to {file}"
      pure 0
  | ["evidence", n, file] =>
      let some count := n.toNat? | do IO.eprintln "evidence: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := LogicalEvidenceLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"evidence seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated logical-evidence certificates to {file}"
      pure 0
  | ["member-certificate", n, file] =>
      let some count := n.toNat? | do IO.eprintln "member-certificate: the count is not a number"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        let (p,expected) := MemberCertificateLitmus.generated seed
        let (v,e) := Export.verdict (checkProgram p (some env))
        if (v == "accept") != expected then
          IO.eprintln s!"member-certificate seed {seed} disagrees with its planted expectation"
          return 1
        h.putStrLn (Export.jobj [("seed",toString seed),("verdict",Export.jstr v),
          ("error",Export.jopt (e.map Export.jstr)),("program",Export.program p)])
      IO.println s!"wrote {count} generated member certificates to {file}"
      pure 0
  | ["search", n, file] =>
      let some count := n.toNat? | do IO.eprintln "search: the count is not a number"; pure 1
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        h.putStrLn (Export.searchLine seed)
      IO.println s!"wrote {count} random questions to {file}"
      pure 0
  | _ =>
      IO.eprintln "usage: export litmus <dir> | export fuzz <n> <file> | export witness <n> <file> | export certificate <n> <file> | export evidence <n> <file> | export search <n> <file>"
      pure 1
