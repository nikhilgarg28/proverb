import Proverb.TypedPostcondition
import Lean.Data.Json

/-! Independent comparison adapter for the optional P1 proof-site model.
Input uses SCHEMA.md's core encoding; output is tooling metadata only. This
adapter does not admit a program or validate a source-to-core location map. -/
namespace Reference.ProofPlan
open Lean Proverb Proverb.TypedPostcondition

private def fields (j : Json) (allowed : List String) : Except String Unit := do
  for (name,_) in (← j.getObj?).toList do
    unless allowed.contains name do throw s!"unsupported: unknown metadata field {name}"
private def field (j : Json) (name : String) (fallback : Json := .null) : Json :=
  (j.getObjVal? name).toOption.getD fallback
private def list (parse : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM parse
private def items (parse : Json → Except String α) (j : Json) (name : String) : Except String (List α) :=
  list parse (field j name (.arr #[]))
private def optional (parse : Json → Except String α) (j : Json) : Except String (Option α) :=
  if j.isNull then .ok none else some <$> parse j
private def pair (left : Json → Except String α) (right : Json → Except String β)
    (j : Json) : Except String (α × β) := do
  let a ← j.getArr?
  unless a.size == 2 do throw "invalid: expected a pair"
  return (← left a[0]!,← right a[1]!)
private def tag (j : Json) : Except String (String × Json) := do
  if let Json.str name := j then return (name,.null)
  let [(name,payload)] := (← j.getObj?).toList | throw "invalid: expected one constructor"
  return (name,payload)
private def args (j : Json) (n : Nat) : Except String (Array Json) := do
  let a ← j.getArr?
  unless a.size == n do throw "invalid: wrong constructor arity"
  return a

private partial def legacy (j : Json) : Except String Proverb.Term := do
  match ← tag j with
  | ("Var",v) => return .var (← v.getStr?)
  | ("Const",v) => return .const (← v.getStr?)
  | ("Nat",v) => return .nat (← v.getNat?)
  | ("BigNat",v) =>
    let some n := (← v.getStr?).toNat? | throw "invalid: natural decimal expected"
    return .nat n
  | ("Bool",v) => return .bool (← v.getBool?)
  | ("App",v) => let a ← args v 2; return .app (← legacy a[0]!) (← legacy a[1]!)
  | (name,_) => throw s!"unsupported: logical-index constructor {name}"

private partial def ty (j : Json) : Except String Ty := do
  match ← tag j with
  | ("Bool",_) => return .bool
  | ("Char",_) => return .char
  | ("Unit",_) => return .unit
  | ("Int",v) => return .int (← v.getNat?)
  | ("SInt",v) => return .sint (← v.getNat?)
  | ("Float",v) => return .float (← v.getNat?)
  | ("TargetInt",v) => let a ← args v 2; return .targetInt (← a[0]!.getNat?) (← a[1]!.getBool?)
  | ("Param",v) => return .param (← v.getStr?)
  | ("Named",v) => return .named (← v.getStr?)
  | ("Ptr",v) => return .ptr (← ty v)
  | ("Slice",v) => return .slice (← ty v)
  | ("Array",v) => let a ← args v 2; return .array (← ty a[0]!) (← a[1]!.getNat?)
  | ("Indexed",v) => let a ← args v 2; return .indexed (← a[0]!.getStr?) (← list legacy a[1]!)
  | ("Perm",v) => let a ← args v 2; return .perm (← a[0]!.getStr?) (← legacy a[1]!)
  | ("Apply",v) =>
    let a ← args v 3
    return .apply (← a[0]!.getStr?) (← list ty a[1]!) (← list legacy a[2]!)
  | ("Assoc",v) =>
    let a ← args v 6
    return .assoc (← a[0]!.getStr?) (← ty a[1]!) (← list ty a[2]!) (← list legacy a[3]!)
      (← a[4]!.getStr?) (← list legacy a[5]!)
  | (name,_) => throw s!"unsupported: runtime type constructor {name}"

private def mode (j : Json) : Except String Mode := do
  match ← j.getStr? with
  | "Val" => return .val
  | "Shr" => return .shr
  | "Mut" => return .mut
  | _ => throw "invalid: unknown argument mode"
private def linkage (j : Json) : Except String Linkage := do
  match ← tag j with
  | ("Internal",_) => return .internal
  | ("C",_) => return .c
  | ("Export",v) => return .exported (← v.getStr?)
  | _ => throw "invalid: unknown linkage"
private def parameter (j : Json) : Except String Param := do
  fields j ["name","mode","ty"]
  return {name := ← (← j.getObjVal? "name").getStr?,mode := ← mode (field j "mode" (Json.str "Val")),ty := ← ty (← j.getObjVal? "ty")}
private def typeParameter (j : Json) : Except String TypeParameter := do
  fields j ["name","copy","discard"]
  return {name := ← (← j.getObjVal? "name").getStr?,copy := ← (field j "copy" (.bool false)).getBool?,discard := ← (field j "discard" (.bool true)).getBool?}
private def application (j : Json) : Except String TraitApplication := do
  fields j ["name","receiver","types","indices"]
  return {name := ← (← j.getObjVal? "name").getStr?,receiver := ← ty (← j.getObjVal? "receiver"),types := ← items ty j "types",indices := ← items legacy j "indices"}
private def target (j : Json) : Except String CallTarget := do
  match ← tag j with
  | ("Function",v) => let a ← args v 3; return .function (← a[0]!.getStr?) (← list ty a[1]!) (← list legacy a[2]!)
  | ("Member",v) => let a ← args v 4; return .member (← application a[0]!) (← a[1]!.getStr?) (← list ty a[2]!) (← list legacy a[3]!)
  | _ => throw "invalid: unknown call target"
private def placeRoot (j : Json) : Except String Root := do
  match ← tag j with
  | ("Loc",v) => return .loc (← v.getStr?)
  | ("Stat",v) => return .stat (← v.getStr?)
  | _ => throw "invalid: unknown place root"
private def placeIndex (j : Json) : Except String Ix := do
  match ← tag j with
  | ("Loc",v) => return .loc (← v.getStr?)
  | ("Lit",v) => return .lit (← v.getNat?)
  | _ => throw "invalid: unknown place index"
private def place (j : Json) : Except String Place := do
  match ← tag j with
  | ("Loc",v) => return .loc (← v.getStr?)
  | ("Field",v) => let a ← args v 2; return .field (← a[0]!.getStr?) (← a[1]!.getStr?)
  | ("Stat",v) => return .stat (← v.getStr?)
  | ("Elem",v) => let a ← args v 2; return .elem (← placeRoot a[0]!) (← placeIndex a[1]!)
  | ("Range",v) => let a ← args v 3; return .range (← placeRoot a[0]!) (← placeIndex a[1]!) (← placeIndex a[2]!)
  | (name,_) => throw s!"unsupported: place constructor {name}"
private def operand (j : Json) : Except String Operand := do
  match ← tag j with
  | ("Copy",v) => return .copy (← place v)
  | ("Move",v) => return .move (← place v)
  | ("Nat",v) => return .nat (← v.getNat?)
  | ("Char",v) => return .char (← v.getNat?)
  | ("Bool",v) => return .bool (← v.getBool?)
  | ("Unit",_) => return .unit
  | ("Integer",v) | ("TargetInteger",v) =>
    let a ← args v 3
    let some n := (← a[2]!.getStr?).toInt? | throw "invalid: integer decimal expected"
    if (← tag j).1 == "Integer" then return .integer (← a[0]!.getNat?) (← a[1]!.getBool?) n
    else return .targetInteger (← a[0]!.getNat?) (← a[1]!.getBool?) n
  | ("FnAddr",v) => return .fnAddr (← v.getStr?)
  | ("FnInstance",v) => return .fnInstance (← target v)
  | (name,_) => throw s!"unsupported: operand constructor {name}"
private def arg (j : Json) : Except String Arg := do
  match ← tag j with
  | ("Val",v) => return .val (← operand v)
  | ("Shr",v) => return .shr (← place v)
  | ("Mut",v) => return .mut (← place v)
  | _ => throw "invalid: unknown call argument"
private def larg (j : Json) : Except String LArg := do
  match ← tag j with
  | ("Own",v) => return .own (← v.getStr?)
  | ("Shr",v) => return .shr (← v.getStr?)
  | ("Mut",v) => return .mut (← v.getStr?)
  | _ => throw "invalid: unknown logical argument"
private def unary (j : Json) : Except String UnaryOp := do
  match ← j.getStr? with
  | "CharCode" => return .charCode
  | "CharFrom" => return .charFrom
  | "FloatFromBits" => return .floatFromBits
  | "FloatToBits" => return .floatToBits
  | _ => throw "invalid: unknown unary operation"
private def rval (j : Json) : Except String RVal := do
  match ← tag j with
  | ("Use",v) => return .use (← operand v)
  | ("Unary",v) =>
    let a ← args v 2
    return .unary (← unary a[0]!) (← operand a[1]!)
  | ("Array",v) => return .array (← list operand v)
  | ("EmptyArray",v) => return .emptyArray (← ty v)
  | ("ArrayRepeat",v) => let a ← args v 2; return .arrayRepeat (← operand a[0]!) (← a[1]!.getNat?)
  | ("Len",v) => return .len (← place v)
  | ("Struct",v) => let a ← args v 2; return .struct (← a[0]!.getStr?) (← list (pair Json.getStr? operand) a[1]!)
  | ("Construct",v) => let a ← args v 2; return .construct (← ty a[0]!) (← list (pair Json.getStr? operand) a[1]!)
  | ("Enum",v) => let a ← args v 3; return .enum (← a[0]!.getStr?) (← a[1]!.getStr?) (← list operand a[2]!)
  | ("Variant",v) => let a ← args v 3; return .variant (← ty a[0]!) (← a[1]!.getStr?) (← list operand a[2]!)
  | ("Prim",v) => let a ← args v 3; return .prim (← a[0]!.getStr?) (← operand a[1]!) (← operand a[2]!)
  | ("Call",v) => let a ← args v 4; return .call (← a[0]!.getStr?) (← list arg a[1]!) (← list larg a[2]!) (← list Json.getStr? a[3]!)
  | ("Instance",v) => let a ← args v 4; return .instance (← target a[0]!) (← list arg a[1]!) (← list larg a[2]!) (← list Json.getStr? a[3]!)
  | (name,_) => throw s!"unsupported: runtime operation {name}"

def decodeCaseAccess (j : Json) : Except String CaseAccess := do
  if (← j.getStr?) == "MoveBound" then return .moveBound
  if (← j.getStr?) == "ShareBound" then return .shareBound
  return .borrow (← mode j)

private def tokenProof (j : Json) : Except String TokenProof := do
  if let .ok predicate := j.getObjVal? "predicate" then
    fields j ["predicate","captures"]
    return ⟨← fromJson? predicate, ← items Json.getStr? j "captures"⟩
  return ⟨← fromJson? j, []⟩

private def tokenInput (j : Json) : Except String TokenInput := do
  if let .ok site := j.getObjVal? "required" then
    fields j ["required","proof"]
    return .required (← site.getStr?) (← tokenProof (← j.getObjVal? "proof"))
  return .term (← fromJson? j)

private def tokenIndices (j : Json) : Except String (TokenIndex × TokenIndex) := do
  let pair ← args j 2
  let index (value : Json) : Except String TokenIndex := do
    fields value ["value", "equality"]
    return ⟨← fromJson? (← value.getObjVal? "value"), ← optional fromJson? (field value "equality")⟩
  return (← index pair[0]!, ← index pair[1]!)

private def tokenType (j : Json) : Except String TokenType := do
  fields j ["carrier","location","contribution"]
  return {
    carrier := ← ty (field j "carrier")
    location := ← fromJson? (field j "location")
    contribution := ← fromJson? (field j "contribution") }

private def packProofs (j : Json) : Except String (List (String × TokenEquality)) := do
  let proof (v : Json) : Except String TokenEquality := do
    fields v ["location", "contribution"]
    return ⟨← optional fromJson? (field v "location"), ← optional fromJson? (field v "contribution")⟩
  list (pair Json.getStr? proof) j

private def tokenRecord (j : Json) : Except String TokenRecordStep := do
  match ← tag j with
  | ("Declare",payload) =>
    let a ← args payload 2
    return .declare (← a[0]!.getStr?) (← list (pair Json.getStr? tokenType) a[1]!)
  | ("DeclareLinear",payload) =>
    let a ← args payload 2
    return .declareLinear (← a[0]!.getStr?) (← list (pair Json.getStr? tokenType) a[1]!)
  | ("End",payload) => return .end_ (← payload.getStr?)
  | ("Put",payload) =>
    let a ← args payload 3
    return .put (← a[0]!.getStr?) (← a[1]!.getStr?) (← a[2]!.getStr?)
  | ("Take",payload) =>
    let a ← args payload 3
    return .take (← a[0]!.getStr?) (← a[1]!.getStr?) (← a[2]!.getStr?)
  | ("Pack",payload) =>
    let a ← args payload 2
    return .pack (← a[0]!.getStr?) (← packProofs a[1]!)
  | ("PackAs",payload) =>
    let a ← args payload 4
    return .packAs (← a[0]!.getStr?) (← ty a[1]!) (← list fromJson? a[2]!) (← packProofs a[3]!)
  | ("Unpack",payload) => return .unpack (← payload.getStr?)
  | ("Move",payload) =>
    let a ← args payload 2
    return .move (← a[0]!.getStr?) (← a[1]!.getStr?)
  | ("Borrow",payload) =>
    let a ← args payload 3
    return .borrow (← a[0]!.getStr?) (← a[1]!.getStr?) (← a[2]!.getStr?)
  | ("BorrowMut",payload) =>
    let a ← args payload 3
    return .borrowMut (← a[0]!.getStr?) (← a[1]!.getStr?) (← a[2]!.getStr?)
  | ("BorrowAs",payload) =>
    let a ← args payload 5
    return .borrowAs (← a[0]!.getStr?) (← ty a[1]!) (← a[2]!.getStr?) (← a[3]!.getStr?) (← mode a[4]!)
  | ("Release",payload) => return .release (← payload.getStr?)
  | (name,_) => throw s!"unsupported token record operation {name}"

private partial def statement (j : Json) : Except String Stmt := do
  let cases (value : Json) : Except String Arms := do
    let arms ← (← value.getArr?).toList.mapM fun arm => do
      fields arm ["variant","binds","body"]
      return (← (← arm.getObjVal? "variant").getStr?,← items Json.getStr? arm "binds",
        ← statement (← arm.getObjVal? "body"))
    return arms.foldr (fun (name,binds,body) rest => .cons name binds body rest) .nil
  match ← tag j with
  | ("Skip",_) => return .skip
  | ("EliminateFalse",_) => return .eliminateFalse
  | ("Abort",_) => return .abort
  | ("Let",v) => let a ← args v 2; return .let_ (← a[0]!.getStr?) (← legacy a[1]!)
  | ("Prove",v) => return .let_ "$source proof" (← legacy v)
  | ("Assert",v) => return .caseE (← operand v) (.cons "true" [] .skip (.cons "false" [] .abort .nil))
  | ("Block",v) => return blk (← list statement v)
  | ("Var",v) => let a ← args v 2; return .var (← a[0]!.getStr?) (← ty a[1]!)
  | ("Assign",v) => let a ← args v 2; return .assign (← place a[0]!) (← rval a[1]!)
  | ("Step",v) =>
    let a ← args v 3
    return .step (← a[0]!.getStr?) (← list larg a[1]!) (← list Json.getStr? a[2]!)
  | ("StepInstance",v) =>
    let a ← args v 3
    return .stepInstance (← target a[0]!) (← list larg a[1]!) (← list Json.getStr? a[2]!)
  | ("LogicalIf",v) =>
    let a ← args v 3
    return .logicalIf (← fromJson? a[0]!) (← statement a[1]!) (← statement a[2]!)
  | ("TokenStep", v) =>
    match ← tag v with
    | ("Snapshot", payload) =>
      let a ← args payload 2
      return .tokenStep (.snapshot (← a[0]!.getStr?) (← ty a[1]!))
    | ("CaptureSnapshot", payload) =>
      let a ← args payload 3
      return .tokenStep (.captureSnapshot (← a[0]!.getStr?) (← ty a[1]!) (← a[2]!.getStr?))
    | ("Create", payload) =>
      let a ← args payload 5
      return .tokenStep (.create (← ty a[0]!) (← fromJson? a[1]!) (← tokenInput a[2]!)
        (← a[3]!.getStr?) (← a[4]!.getStr?))
    | ("Validate", payload) =>
      let a ← args payload 2
      return .tokenStep (.validate (← a[0]!.getStr?) (← a[1]!.getStr?))
    | ("ValidateProof", payload) =>
      let a ← args payload 3
      return .tokenStep (.validateProof (← a[0]!.getStr?) (← a[1]!.getStr?) (← tokenProof a[2]!))
    | ("ExportProof", payload) =>
      let a ← args payload 3
      return .tokenStep (.exportProof (← a[0]!.getStr?) (← fromJson? a[1]!) (← tokenProof a[2]!))
    | ("ExportValue", payload) =>
      let a ← args payload 3
      return .tokenStep (.exportValue (← a[0]!.getStr?) (← a[1]!.getNat?) (← tokenProof a[2]!))
    | ("ImportProof", payload) =>
      let a ← args payload 3
      return .tokenStep (.importProof (← a[0]!.getStr?) (← a[1]!.getStr?) (← tokenProof a[2]!))
    | ("Split", payload) =>
      let a ← args payload 5
      return .tokenStep (.split (← a[0]!.getStr?) (← fromJson? a[1]!) (← fromJson? a[2]!)
        (← a[3]!.getStr?) (← a[4]!.getStr?))
    | ("Join", payload) =>
      let a ← args payload 3
      return .tokenStep (.join (← a[0]!.getStr?) (← a[1]!.getStr?) (← a[2]!.getStr?))
    | ("Transfer", payload) =>
      let a ← args payload 3
      return .tokenStep (.transfer (← a[0]!.getStr?) (← optional tokenIndices a[1]!) (← a[2]!.getStr?))
    | ("Record", payload) => return .tokenStep (.record (← tokenRecord payload))
    | ("Update", payload) =>
      let a ← args payload 4
      return .tokenStep (.update (← a[0]!.getStr?) (← fromJson? a[1]!) (← tokenInput a[2]!) (← a[3]!.getStr?))
    | ("ValidateTwo", payload) =>
      let a ← args payload 4
      return .tokenStep (.validateTwo (← a[0]!.getStr?) (← a[1]!.getStr?) (← tokenInput a[2]!) (← a[3]!.getStr?))
    | ("ValidateTwoProof", payload) =>
      let a ← args payload 5
      return .tokenStep (.validateTwoProof (← a[0]!.getStr?) (← a[1]!.getStr?) (← tokenInput a[2]!)
        (← a[3]!.getStr?) (← tokenProof a[4]!))
    | ("Call", payload) =>
      let a ← args payload 4
      return .tokenStep (.call (← a[0]!.getStr?) (← list fromJson? a[1]!) (← list larg a[2]!) (← list Json.getStr? a[3]!))
    | ("CallInstance", payload) =>
      let a ← args payload 4
      return .tokenStep (.callInstance (← target a[0]!) (← list fromJson? a[1]!) (← list larg a[2]!) (← list Json.getStr? a[3]!))
    | ("RuntimeCall", payload) =>
      let a ← args payload 6
      return .tokenStep (.runtimeCall (← place a[0]!) (← a[1]!.getStr?) (← list arg a[2]!)
        (← list fromJson? a[3]!) (← list larg a[4]!) (← list Json.getStr? a[5]!))
    | ("RuntimeCallInstance", payload) =>
      let a ← args payload 6
      return .tokenStep (.runtimeCallInstance (← place a[0]!) (← target a[1]!) (← list arg a[2]!)
        (← list fromJson? a[3]!) (← list larg a[4]!) (← list Json.getStr? a[5]!))
    | ("Return", payload) =>
      let a ← args payload 2
      return .tokenStep (.return_ (← list fromJson? a[0]!) (← list Json.getStr? a[1]!))
    | ("RuntimeReturn", payload) =>
      let a ← args payload 3
      return .tokenStep (.runtimeReturn (← operand a[0]!) (← list fromJson? a[1]!)
        (← list Json.getStr? a[2]!))
    | (name, _) => throw s!"unsupported token step {name}"
  | ("Hold",v) => let a ← args v 3; return .hold (← a[0]!.getStr?) (← mode a[1]!) (← place a[2]!)
  | ("HoldCall",v) =>
    let a ← args v 5
    return .holdCall (← a[0]!.getStr?) (← a[1]!.getStr?) (← list arg a[2]!)
      (← list larg a[3]!) (← list Json.getStr? a[4]!)
  | ("HoldCallInstance",v) =>
    let a ← args v 5
    return .holdCallInstance (← a[0]!.getStr?) (← target a[1]!) (← list arg a[2]!)
      (← list larg a[3]!) (← list Json.getStr? a[4]!)
  | ("Release",v) => return .release (← v.getStr?)
  | ("EnterInstance",v) =>
    let a ← args v 5
    return .enterInstance (← a[0]!.getStr?) (← target a[1]!) (← target a[2]!) (← a[3]!.getStr?) (← list Json.getStr? a[4]!)
  | ("Drop",v) => return .drop (← place v)
  | ("End",v) => return .end_ (← v.getStr?)
  | ("Unpack",v) => return .unpack (← v.getStr?)
  | ("Destruct",v) => return .destruct (← v.getStr?)
  | ("Pack",v) => return .pack (← v.getStr?)
  | ("ReturnPlace",v) => let a ← args v 2; return .returnPlace (← place a[0]!) (← list Json.getStr? a[1]!)
  | ("Ret",v) => let a ← args v 2; return .ret (← operand a[0]!) (← list Json.getStr? a[1]!)
  | ("Ite",v) =>
    let a ← args v 3
    return .caseE (← operand a[0]!) (.cons "true" [] (← statement a[1]!)
      (.cons "false" [] (← statement a[2]!) .nil))
  | ("CaseE",v) => let a ← args v 2; return .caseE (← operand a[0]!) (← cases a[1]!)
  | ("CasePlace",v) => let a ← args v 3; return .casePlace (← decodeCaseAccess a[0]!) (← place a[1]!) (← cases a[2]!)
  | ("Loop",v) => let a ← args v 2; return .loop (← a[0]!.getStr?) (← statement a[1]!)
  | ("Brk",v) => return .brk (← v.getStr?)
  | ("Cont",v) => return .cont (← v.getStr?)
  | (name,_) => throw s!"unsupported: statement constructor {name}"

private def proofArguments (j : Json) : Except String ProofArguments := do
  fields j ["models","evidence"]
  return {models := ← items ty j "models",evidence := ← items application j "evidence"}
private def postcondition (j : Json) : Except String Proverb.TypedPostcondition := do
  fields j ["models","evidence","condition","proof","proof_arguments","requirement","entry_range_parameters","entry_range_fields"]
  return {
    models := ← items ty j "models"
    evidence := ← items application j "evidence"
    condition := ← fromJson? (← j.getObjVal? "condition")
    proof := ← fromJson? (← j.getObjVal? "proof")
    requirement := ← optional fromJson? (field j "requirement")
    entryRangeParameters := ← items Json.getNat? j "entry_range_parameters"
    entryRangeFields := ← items fromJson? j "entry_range_fields"
    proofArguments := ← optional proofArguments (field j "proof_arguments")}
private def intrinsic (j : Json) : Except String Intrinsic := do
  match ← j.getStr? with
  | "ReadSharedRef" => return .readSharedRef
  | "BorrowSharedRef" => return .borrowSharedRef
  | "BeginSharedLifetime" => return .beginSharedLifetime
  | "EndSharedLifetime" => return .endSharedLifetime
  | "BorrowMutableRef" => return .borrowMutableRef
  | "BeginMutableLifetime" => return .beginMutableLifetime
  | "EndMutableLifetime" => return .endMutableLifetime
  | "FreezeMutableRef" => return .freezeMutableRef
  | name => throw s!"unsupported: intrinsic {name}"

private def tokenContract (j : Json) : Except String TokenContract := do
  fields j ["domains","index_inputs","needs","shared_records","owned_records","mutable_records",
    "post_record_domains","results","gives","record_gives","record_result_indices"]
  let needs : List TokenParam ← items (fun param => do
    fields param ["name","mode","ty"]
    return {
      name := ← (field param "name").getStr?
      mode := ← mode (field param "mode")
      ty := ← tokenType (field param "ty") }) j "needs"
  return {
    domains := ← items fromJson? j "domains"
    indexInputs := ← items Json.getStr? j "index_inputs"
    needs
    sharedRecords := ← items (pair Json.getStr? ty) j "shared_records"
    ownedRecords := ← items (pair Json.getStr? ty) j "owned_records"
    mutableRecords := ← items (pair Json.getStr? ty) j "mutable_records"
    postRecordDomains := ← items fromJson? j "post_record_domains"
    results := ← items fromJson? j "results"
    gives := ← items tokenType j "gives"
    recordGives := ← items ty j "record_gives"
    recordResultIndices := ← items (pair Json.getStr? Json.getNat?) j "record_result_indices" }

private def function (j : Json) : Except String FnDecl := do
  fields j ["name","linkage","params","lparams","needs","needs_p","ret","gives","gives_p","typed_postcondition","body","lresults","ret_mode","trusted","intrinsic","resource_step","token_contract"]
  return {
    name := ← (← j.getObjVal? "name").getStr?
    linkage := ← linkage (field j "linkage" (Json.str "Internal"))
    trusted := ← optional Json.getStr? (field j "trusted")
    intrinsic := ← optional intrinsic (field j "intrinsic")
    resourceStep := ← (field j "resource_step" (.bool false)).getBool?
    tokenContract := ← optional tokenContract (field j "token_contract")
    params := ← items parameter j "params"
    lparams := ← items Json.getStr? j "lparams"
    needs := ← items parameter j "needs"
    needsP := ← items legacy j "needs_p"
    ret := ← ty (← j.getObjVal? "ret")
    gives := ← items (pair Json.getStr? ty) j "gives"
    givesP := ← items legacy j "gives_p"
    typedPostcondition := ← optional postcondition (field j "typed_postcondition")
    body := ← optional statement (field j "body")
    lresults := ← items Json.getStr? j "lresults"
    retMode := ← mode (field j "ret_mode" (Json.str "Val"))}
private def genericFunction (j : Json) : Except String GenericFnDecl := do
  fields j ["parameters","bounds","equalities","definition","logical"]
  return {
    parameters := ← items typeParameter j "parameters"
    bounds := ← items application j "bounds"
    equalities := ← items (pair ty ty) j "equalities"
    definition := ← function (← j.getObjVal? "definition")
    logical := ← (field j "logical" (.bool false)).getBool?}
private def associatedDecl (j : Json) : Except String AssociatedDecl := do
  fields j ["name","indices","copy","discard","bounds"]
  return {
    name := ← (← j.getObjVal? "name").getStr?
    indices := ← items Json.getStr? j "indices"
    copy := ← (field j "copy" (.bool false)).getBool?
    discard := ← (field j "discard" (.bool true)).getBool?
    bounds := ← items application j "bounds"}
private def traitDecl (j : Json) : Except String TraitDecl := do
  fields j ["name","resource","resource_location","logical_interface","logical_models","logical_self_snapshot","parameters","indices","bounds","associated","members"]
  return {
    name := ← (← j.getObjVal? "name").getStr?
    resource := ← (field j "resource" (.bool false)).getBool?
    logicalInterface := ← optional (fromJson? (α := ProofKernel.Term)) (field j "logical_interface")
    resourceLocation := ← optional Json.getStr? (field j "resource_location")
    logicalModels := ← items Json.getStr? j "logical_models"
    logicalSelfSnapshot := ← (field j "logical_self_snapshot" (.bool false)).getBool?
    parameters := ← items typeParameter j "parameters"
    indices := ← items Json.getStr? j "indices"
    bounds := ← items application j "bounds"
    associated := ← items associatedDecl j "associated"
    members := ← items genericFunction j "members"}
private def associatedDefinition (j : Json) : Except String AssociatedDefinition := do
  fields j ["name","indices","value"]
  return {name := ← (← j.getObjVal? "name").getStr?,indices := ← items Json.getStr? j "indices",value := ← ty (← j.getObjVal? "value")}
private def implementation (j : Json) : Except String ImplDecl := do
  fields j ["name","logical_witness","parameters","indices","application","bounds","equalities","associated","members"]
  return {
    name := ← (← j.getObjVal? "name").getStr?
    logicalWitness := ← optional (fromJson? (α := ProofKernel.Term)) (field j "logical_witness")
    parameters := ← items typeParameter j "parameters"
    indices := ← items Json.getStr? j "indices"
    application := ← application (← j.getObjVal? "application")
    bounds := ← items application j "bounds"
    equalities := ← items (pair ty ty) j "equalities"
    associated := ← items associatedDefinition j "associated"
    members := ← items genericFunction j "members"}

private def origin (j : Json) : Except String ModelOrigin := do
  fields j ["name","arguments"]
  return {name := ← (← j.getObjVal? "name").getStr?,arguments := ← items (fromJson? (α := ProofKernel.Term)) j "arguments"}
private def structDecl (j : Json) : Except String StructDecl := do
  fields j ["name","representation","linkage","model_origin","fields","copy","plain","linear","invariants"]
  let representation ← (field j "representation" (.str "Ordinary")).getStr?
  unless ["Ordinary","SharedReference","MutableReference"].contains representation do
    throw s!"unsupported: struct representation {representation}"
  return {
    name := ← (← j.getObjVal? "name").getStr?
    linkage := ← linkage (field j "linkage" (.str "Internal"))
    modelOrigin := ← optional origin (field j "model_origin")
    sharedReference := representation == "SharedReference"
    mutableReference := representation == "MutableReference"
    fields := ← list (pair Json.getStr? ty) (← j.getObjVal? "fields")
    copy := ← (field j "copy" (.bool false)).getBool?
    plain := ← (field j "plain" (.bool false)).getBool?
    linear := ← (field j "linear" (.bool false)).getBool?
    invariants := ← items legacy j "invariants"}
private def genericStruct (j : Json) : Except String GenericStructDecl := do
  fields j ["parameters","indices","bounds","definition"]
  return {
    parameters := ← items typeParameter j "parameters"
    indices := ← items Json.getStr? j "indices"
    bounds := ← items application j "bounds"
    definition := ← structDecl (← j.getObjVal? "definition")}

private def enumDecl (j : Json) : Except String EnumDecl := do
  fields j ["name","linkage","model_origin","variants","copy","plain"]
  return {
    name := ← (← j.getObjVal? "name").getStr?
    linkage := ← linkage (field j "linkage" (.str "Internal"))
    modelOrigin := ← optional origin (field j "model_origin")
    variants := ← list (pair Json.getStr? (list ty)) (← j.getObjVal? "variants")
    copy := ← (field j "copy" (.bool false)).getBool?
    plain := ← (field j "plain" (.bool false)).getBool?}
private def genericEnum (j : Json) : Except String GenericEnumDecl := do
  fields j ["parameters","indices","bounds","linear","definition"]
  return {
    parameters := ← items typeParameter j "parameters"
    indices := ← items Json.getStr? j "indices"
    bounds := ← items application j "bounds"
    linear := ← (field j "linear" (.bool false)).getBool?
    definition := ← enumDecl (← j.getObjVal? "definition")}

private def permissionLayout (j : Json) : Except String PermissionRecordLayout := do
  fields j ["indices","values","fields"]
  return {
    indices := ← items fromJson? j "indices"
    values := ← items (pair Json.getStr? fromJson?) j "values"
    fields := ← items (pair Json.getStr? tokenType) j "fields" }

private def genericPermission (j : Json) : Except String GenericPermissionDecl := do
  fields j ["name","parameters","indices","discard","bounds","layout"]
  return {
    name := ← (field j "name").getStr?
    parameters := ← items typeParameter j "parameters"
    indices := ← items Json.getStr? j "indices"
    bounds := ← items application j "bounds"
    layout := ← optional permissionLayout (field j "layout")
    discard := ← (field j "discard" (.bool false)).getBool? }

private def requireEmpty (j : Json) (names : List String) : Except String Unit := do
  for name in names do
    unless (← (field j name (.arr #[])).getArr?).isEmpty do
      throw s!"unsupported: nonempty {name} metadata"
private def program (j : Json) : Except String Program := do
  fields j ["logical_definitions","generics","target","type_exports","structs","enums","perms","fns","scopes","statics"]
  requireEmpty j ["type_exports","statics"]
  let generic := field j "generics" (Json.mkObj [])
  fields generic ["functions","structs","enums","permissions","traits","impls"]
  let target := field j "target"
  let pointerBits ← if target.isNull then pure none else do
    fields target ["pointer_width","endian"]
    unless ["Little","Big"].contains (← (← target.getObjVal? "endian").getStr?) do
      throw "invalid: unknown target endianness"
    match ← (← target.getObjVal? "pointer_width").getStr? with
    | "W32" => pure (some 32)
    | "W64" => pure (some 64)
    | _ => throw "invalid: unknown target pointer width"
  return {
    pointerBits := pointerBits
    perms := ← items (pair Json.getStr? Json.getBool?) j "perms"
    scopes := ← items (pair Json.getStr? Json.getStr?) j "scopes"
    structs := ← items structDecl j "structs"
    genericStructs := ← items genericStruct generic "structs"
    enums := ← items enumDecl j "enums"
    genericEnums := ← items genericEnum generic "enums"
    genericPermissions := ← items genericPermission generic "permissions"
    logicalDefinitions := ← items (fromJson? (α := ProofKernel.Definition)) j "logical_definitions"
    fns := ← items function j "fns"
    genericFns := ← items genericFunction generic "functions"
    traits := ← items traitDecl generic "traits"
    impls := ← items implementation generic "impls"}

private def con (name : String) (payload : Json) : Json := Json.mkObj [(name,payload)]
private partial def writeLegacy : Proverb.Term → Json
  | .var n => con "Var" (Json.str n)
  | .const n => con "Const" (Json.str n)
  | .nat n => if n < 2^64 then con "Nat" (toJson n) else con "BigNat" (Json.str (toString n))
  | .bool b => con "Bool" (.bool b)
  | .bytes text => con "Bytes" (Json.str text)
  | .app f a => con "App" (toJson [writeLegacy f,writeLegacy a])
private partial def writeTy : Ty → Json
  | .bool => Json.str "Bool"
  | .char => Json.str "Char"
  | .str => Json.str "Str"
  | .unit => Json.str "Unit"
  | .int w => con "Int" (toJson w)
  | .sint w => con "SInt" (toJson w)
  | .float w => con "Float" (toJson w)
  | .targetInt w s => con "TargetInt" (toJson [toJson w,toJson s])
  | .param n => con "Param" (Json.str n)
  | .named n => con "Named" (Json.str n)
  | .ptr t => con "Ptr" (writeTy t)
  | .slice t => con "Slice" (writeTy t)
  | .array t n => con "Array" (toJson [writeTy t,toJson n])
  | .indexed n is => con "Indexed" (toJson [Json.str n,toJson (is.map writeLegacy)])
  | .perm n i => con "Perm" (toJson [Json.str n,writeLegacy i])
  | .apply n ts is => con "Apply" (toJson [Json.str n,toJson (ts.map writeTy),toJson (is.map writeLegacy)])
  | .assoc n r ts is m js => con "Assoc" (toJson [Json.str n,writeTy r,toJson (ts.map writeTy),
      toJson (is.map writeLegacy),Json.str m,toJson (js.map writeLegacy)])
  | .fnPtr ps r => con "FnPtr" (toJson [toJson (ps.map fun (m,t) => toJson [
      Json.str (match m with | .val => "Val" | .shr => "Shr" | .mut => "Mut"),writeTy t]),writeTy r])
  | .externFn ps r => con "ExternFn" (toJson [toJson (ps.map writeTy),writeTy r])
private def writeApplication (a : TraitApplication) : Json := Json.mkObj [
  ("name",Json.str a.name),("receiver",writeTy a.receiver),("types",toJson (a.types.map writeTy)),("indices",toJson (a.indices.map writeLegacy))]
private def writePoint (index : Nat) (s : PointState) : Json := Json.mkObj [
  ("boundary",toJson index),("domains",toJson (s.telescope.map (·.domain))),
  ("locals",toJson ((s.locals.mergeSort (fun a b => a.name ≤ b.name)).map fun l => Json.mkObj [
    ("name",Json.str l.name),("type",writeTy l.ty),("value",toJson l.value),("readable",.bool (s.readable.contains l.name)),
    ("exclusive_parent",toJson (s.exclusiveParents.lookup l.name))])),
  ("models",toJson (s.models.map fun (n,t) => toJson [Json.str n,toJson t])),
  ("evidence",toJson (s.evidence.map fun (a,t) => toJson [writeApplication a,toJson t])),
  ("entry_inputs",toJson (s.entryInputs.map fun (n,t) => toJson [Json.str n,toJson t]))]

/- Shared serialization only. The P2 reference derives its own source control
view from the model; these wrappers do not share Rust checking algorithms. -/
def decodeFunction := function
def decodeProgram := program
def decodeStatement := statement
def decodeOperand := operand
def decodeMode := mode
def decodePlace := place
def decodeLegacy := legacy
def decodeParameters (request : Json) := items typeParameter request "parameters"
def decodeBounds (request : Json) := items application request "bounds"
def encodeState (s : PointState) : Json :=
  let j := writePoint 0 s
  Json.mkObj (((j.getObj?).toOption.map (·.toList)).getD [] |>.filter (·.1 != "boundary"))

def compare (request : Json) : Except String Json := do
  fields request ["program","function","parameters","bounds","boundaries"]
  let targetJson ← request.getObjVal? "function"
  let bodyJson ← targetJson.getObjVal? "body"
  let roots ← match ← tag bodyJson with
    | ("Block",v) => v.getArr?
    | _ => pure #[bodyJson]
  for root in roots do
    let constructor := (← tag root).1
    if ["Block","CaseE","Ite","Loop","Brk","Cont"].contains constructor then
      throw "unsupported: P1 requires a root straight-line block without nested scopes"
  let p ← program (← request.getObjVal? "program")
  let f ← function targetJson
  let some post := f.typedPostcondition | throw "invalid: target has no typed postcondition"
  let parameters ← items typeParameter request "parameters"
  let bounds ← items application request "bounds"
  let boundaries ← items Json.getNat? request "boundaries"
  let plan ← obligationPlan p.fns f post parameters p.genericFns p bounds
  let mut output : List Json := []
  for index in boundaries do
    unless index < roots.size do throw "invalid: boundary is outside the root statement list"
    let path := List.replicate index PathStep.seqRight ++ if index+1 < roots.size then [.seqLeft] else []
    let found := plan.plan.points.filter fun (b,_) => b.path == path && b.phase == .before
    let [(_,state)] := found | throw "invalid: boundary is unreachable or not unique"
    output := output ++ [writePoint index state]
  let entryDomains := (plan.plan.points.head?.map (fun (_,s) => s.telescope.map (·.domain))).getD []
  return Json.mkObj [("ok",.bool true),("condition_type",toJson plan.conditionType),("goal",toJson plan.plan.erase),
    ("entry_domains",toJson entryDomains),("points",toJson output)]

def response (request : Json) : Json := match compare request with
  | .ok result => result
  | .error why => Json.mkObj [("ok",.bool false),
      ("kind",Json.str (if why.startsWith "unsupported:" || (why.splitOn "not represented").length > 1 then "unsupported" else "invalid")),
      ("error",Json.str why)]
end Reference.ProofPlan
