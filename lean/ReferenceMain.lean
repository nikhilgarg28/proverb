/-
The reference implementations of the stages of the compiler, run on what
`cargo xtask lean-compare` writes.

  reference resolve <in> <out>    name resolution

The input is the trees of the standard library and of each case, as
`compiler/xtask/src/reference.rs` writes them; the output is what the
reference says of each case.

This is tooling. It is not part of what is proved, and its functions need
not be total.
-/
import Reference.Resolve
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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["resolve", inp, out] =>
    let text ← IO.FS.readFile inp
    match Json.parse text >>= resolve with
    | .ok j =>
      IO.FS.writeFile out j.compress
      return 0
    | .error e =>
      IO.eprintln s!"reference: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: reference resolve <in> <out>"
    return 2
