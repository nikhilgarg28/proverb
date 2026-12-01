/-
The reference implementations of the stages of the compiler, run on what
`cargo xtask lean-compare` writes.

  reference resolve <in> <out>    name resolution
  reference types <in> <out>      type checking

The input is the trees of the standard library and of each case, as
`compiler/xtask/src/reference.rs` writes them; the output is what the
reference says of each case.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/
import Reference.Resolve
import Reference.Types
open Lean Reference

def jstr (s : String) : Json := Json.str s

def resolveCase (kinds : Array String) (tokens : Array Bool) (std : SPackage)
    (planned : Array (String × String)) (c : Json) : Except String Json := do
  let name ← c.getObjValAs? String "name"
  let pkgs ← (← c.getObjVal? "packages").getArr?
  let pkgs ← pkgs.mapM (packageOfJson kinds tokens)
  -- the standard library, unless the case is it
  let all := if pkgs.any (·.standard) then pkgs else #[std] ++ pkgs
  let (files, unsupported) := Resolve.resolveAll all planned
  let files := files.map fun r => Json.mkObj
    [("package", jstr r.pkg), ("path", jstr r.path),
     ("uses", Json.arr (r.uses.map fun (t, d) => Json.arr #[toJson t, jstr d])),
     ("errors", Json.arr (r.errors.map fun (code, line) => Json.arr #[jstr code, toJson line]))]
  return Json.mkObj
    [("name", jstr name), ("files", Json.arr files),
     ("unsupported", Json.arr (unsupported.map jstr))]

def resolve (input : Json) : Except String Json := do
  let kinds ← (← input.getObjVal? "kinds").getArr?
  let kinds ← kinds.mapM (·.getStr?)
  let tokens ← (← input.getObjVal? "tokens").getArr?
  let tokens ← tokens.mapM (·.getBool?)
  let planned ← (← input.getObjVal? "planned").getArr?
  let planned ← planned.mapM fun p => do
    let p ← p.getArr?
    return (← p[0]!.getStr?, ← p[1]!.getStr?)
  let std ← packageOfJson kinds tokens (← input.getObjVal? "std")
  let cases ← (← input.getObjVal? "cases").getArr?
  let cases ← cases.mapM (resolveCase kinds tokens std planned)
  return Json.mkObj
    [("codes", Json.arr (Resolve.codes.toArray.map jstr)), ("cases", Json.arr cases)]

/-- What the compiler's resolver made of each file of a case. -/
def namesOf (c : Json) : Except String (Std.HashMap String (Std.HashMap Nat Types.RDef)) := do
  let files ← (← c.getObjVal? "names").getArr?
  let mut out := {}
  for f in files do
    let key := s!"{← f.getObjValAs? String "package"}/{← f.getObjValAs? String "path"}"
    let mut m : Std.HashMap Nat Types.RDef := {}
    for u in ← (← f.getObjVal? "uses").getArr? do
      let u ← u.getArr?
      m := m.insert (← u[0]!.getNat?) (Types.RDef.parse (← u[1]!.getStr?))
    out := out.insert key m
  return out

def typesCase (kinds : Array String) (tokens : Array Bool) (std : SPackage) (c : Json) :
    Except String Json := do
  let name ← c.getObjValAs? String "name"
  let pkgs ← (← c.getObjVal? "packages").getArr?
  let pkgs ← pkgs.mapM (packageOfJson kinds tokens)
  let all := if pkgs.any (·.standard) then pkgs else #[std] ++ pkgs
  let names ← namesOf c
  let files := all.flatMap fun p => p.files.map fun f =>
    ({ pkg := p.name, path := f.path, standard := p.standard, src := f,
       names := names[s!"{p.name}/{f.path}"]?.getD {} } : Types.TFile)
  let (results, unsupported) := Types.checkAll files (pkgs.isEmpty)
  let files := results.map fun r => Json.mkObj
    [("package", jstr r.pkg), ("path", jstr r.path),
     ("uses", Json.arr (r.uses.map fun (t, d) => Json.arr #[toJson t, jstr d])),
     ("errors", Json.arr (r.errors.map fun (code, line) => Json.arr #[jstr code, toJson line])),
     ("skipped", Json.arr (r.skipped.map fun (a, b, l1, l2, why) =>
        Json.arr #[toJson a, toJson b, toJson l1, toJson l2, jstr why]))]
  return Json.mkObj
    [("name", jstr name), ("files", Json.arr files),
     ("unsupported", Json.arr (unsupported.map jstr))]

def types (input : Json) : Except String Json := do
  let kinds ← (← input.getObjVal? "kinds").getArr?
  let kinds ← kinds.mapM (·.getStr?)
  let tokens ← (← input.getObjVal? "tokens").getArr?
  let tokens ← tokens.mapM (·.getBool?)
  let std ← packageOfJson kinds tokens (← input.getObjVal? "std")
  let cases ← (← input.getObjVal? "cases").getArr?
  let cases ← cases.mapM (typesCase kinds tokens std)
  return Json.mkObj
    [("codes", Json.arr (Types.codes.toArray.map jstr)), ("cases", Json.arr cases)]

def run (stage : Json → Except String Json) (inp out : String) : IO UInt32 := do
  let text ← IO.FS.readFile inp
  match Json.parse text >>= stage with
  | .ok j =>
    IO.FS.writeFile out j.compress
    return 0
  | .error e =>
    IO.eprintln s!"reference: {e}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["resolve", inp, out] => run resolve inp out
  | ["types", inp, out] => run types inp out
  | _ =>
    IO.eprintln "usage: reference resolve|types <in> <out>"
    return 2
