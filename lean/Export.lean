/-
Writes core programs in the serialized form of
`compiler/crates/core/SCHEMA.md`, with what the model says about each.

  export litmus <dir>        one file per litmus program
  export fuzz <n> <file>     n random programs, one per line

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
    else if c.toNat < 32 then " " else String.singleton c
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
  | .nat n => con "Nat" [toString n]
  | .bool b => con "Bool" [jbool b]
  | .const c => con "Const" [jstr c]
  | .app f a => con "App" [term f, term a]

partial def ty : Ty → String
  | .int b => con "Int" [toString b]
  | .sint b => con "SInt" [toString b]
  | .bool => jstr "Bool"
  | .unit => jstr "Unit"
  | .ptr t => con "Ptr" [ty t]
  | .named n => con "Named" [jstr n]
  | .indexed n is => con "Indexed" [jstr n, jarr (is.map term)]
  | .perm k i => con "Perm" [jstr k, term i]
  | .array t n => con "Array" [ty t, toString n]
  | .slice t => con "Slice" [ty t]
  | .fnPtr ps r => con "FnPtr" [jarr (ps.map fun (m, t) => jarr [mode m, ty t]), ty r]
  | .externFn ps r => con "ExternFn" [jarr (ps.map ty), ty r]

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
  | .bool b => con "Bool" [jbool b]
  | .unit => jstr "Unit"
  | .fnAddr f => con "FnAddr" [jstr f]

def arg : Arg → String
  | .val o => con "Val" [operand o]
  | .shr p => con "Shr" [place p]
  | .mut p => con "Mut" [place p]

def larg : LArg → String
  | .own k => con "Own" [jstr k]
  | .shr k => con "Shr" [jstr k]
  | .mut k => con "Mut" [jstr k]

def strs (xs : List String) : String := jarr (xs.map jstr)

def rval : RVal → String
  | .use o => con "Use" [operand o]
  | .prim op a b => con "Prim" [jstr op, operand a, operand b]
  | .call f args largs binds => con "Call" [jstr f, jarr (args.map arg), jarr (largs.map larg), strs binds]
  | .struct n fields => con "Struct" [jstr n, jarr (fields.map fun (f, o) => jarr [jstr f, operand o])]
  | .enum n v args => con "Enum" [jstr n, jstr v, jarr (args.map operand)]
  | .array os => con "Array" [jarr (os.map operand)]
  | .len p => con "Len" [place p]
  | .callPtr o args => con "CallPtr" [operand o, jarr (args.map arg)]

mutual
partial def stmt : Stmt → String
  | .skip => jstr "Skip"
  | .seq a b => jobj [("Block", jarr (flat (.seq a b)))]
  | .var x t => con "Var" [jstr x, ty t]
  | .assign p r => con "Assign" [place p, rval r]
  | .step g largs binds => con "Step" [jstr g, jarr (largs.map larg), strs binds]
  | .take k p => con "Take" [jstr k, place p]
  | .put p k => con "Put" [place p, jstr k]
  | .unpack x => con "Unpack" [jstr x]
  | .destruct x => con "Destruct" [jstr x]
  | .pack x => con "Pack" [jstr x]
  | .caseE o as => con "CaseE" [operand o, jarr (arms as)]
  | .loop l b => con "Loop" [jstr l, stmt b]
  | .brk l => con "Brk" [jstr l]
  | .cont l => con "Cont" [jstr l]
  | .ret o gives => con "Ret" [operand o, strs gives]
  | .abort => jstr "Abort"
  | .end_ x => con "End" [jstr x]
  | .let_ h p => con "Let" [jstr h, term p]
  | .hold x m p => con "Hold" [jstr x, mode m, place p]
  | .holdCall x f args largs binds => con "HoldCall" [jstr x, jstr f, jarr (args.map arg), jarr (largs.map larg), strs binds]
  | .release x => con "Release" [jstr x]
  | .enter v f x binds => con "Enter" [jstr v, jstr f, jstr x, strs binds]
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
  (if f.lresults.isEmpty then [] else [("lresults", strs f.lresults)]) ++
  (if f.retMode == .val then [] else [("ret_mode", mode f.retMode)]) ++
  (if f.linkage == .internal then [] else [("linkage", linkage f.linkage)]))

def program (p : Program) : String := jobj ([
  ("structs", jarr (p.structs.map fun d => jobj ([
    ("name", jstr d.name),
    ("fields", jarr (d.fields.map fun (f, t) => jarr [jstr f, ty t])),
    ("copy", jbool d.copy), ("plain", jbool d.plain), ("linear", jbool d.linear), ("invariants", jarr (d.invariants.map term))] ++
    (if d.linkage == .internal then [] else [("linkage", linkage d.linkage)])))),
  ("enums", jarr (p.enums.map fun d => jobj ([
    ("name", jstr d.name),
    ("variants", jarr (d.variants.map fun (v, ts) => jarr [jstr v, jarr (ts.map ty)])),
    ("copy", jbool d.copy), ("plain", jbool d.plain)] ++
    (if d.linkage == .internal then [] else [("linkage", linkage d.linkage)])))),
  ("perms", jarr (p.perms.map fun (k, l) => jarr [jstr k, jbool l])),
  ("fns", jarr (p.fns.map fnDecl))] ++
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

def fixture (t : Litmus.Test) : String :=
  let (v, e) := verdict (checkProgram t.prog)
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

def fuzzLine (seed : Nat) : String :=
  let p := Fuzz.genProgram seed
  let (v, e) := verdict (checkProgram p)
  jobj [("seed", toString seed), ("verdict", jstr v), ("error", jopt (e.map jstr)),
    ("outcome", jstr (outcome (runMain p))), ("program", program p)]

end Export

def main (args : List String) : IO UInt32 := do
  match args with
  | ["litmus", dir] =>
      IO.FS.createDirAll dir
      for t in Litmus.tests do
        let kind := if t.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug t.name}.{kind}.json" (Export.fixture t ++ "\n")
      IO.println s!"wrote {Litmus.tests.length} programs to {dir}"
      pure 0
  | ["fuzz", n, file] =>
      let some count := n.toNat? | do IO.eprintln "fuzz: the count is not a number"; pure 1
      let h ← IO.FS.Handle.mk file .write
      for seed in [0:count] do
        h.putStrLn (Export.fuzzLine seed)
      IO.println s!"wrote {count} random programs to {file}"
      pure 0
  | _ =>
      IO.eprintln "usage: export litmus <dir> | export fuzz <n> <file>"
      pure 1
