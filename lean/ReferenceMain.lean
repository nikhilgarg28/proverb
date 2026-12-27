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
import Reference.Parse.Lex
import Reference.Parse.Grammar
import Reference.Check
import Reference.ContractLookup
import Reference.DependentRewrite
import Reference.Unfolding
import Reference.Organization.Checks
import Reference.Organization.Compare
open Lean Reference

def jstr (s : String) : Json := Json.str s

/-- A case's packages with the libraries every program is resolved with,
unless it brings its own: `foundation`, then `std` (RFC 0082), before the
case's own packages, as the compiler's `with_std_for_target` puts them. -/
def withLibraries (foundation std : SPackage) (pkgs : Array SPackage) : Array SPackage :=
  let isFoundation (p : SPackage) := p.standard && p.name == "foundation"
  let isStd (p : SPackage) := p.standard && p.name != "foundation"
  let all := (if pkgs.any isFoundation then #[] else #[foundation]) ++
    (if pkgs.any isStd then #[] else #[std]) ++ pkgs
  all.filter isFoundation ++ all.filter isStd ++ all.filter (!·.standard)

def resolveCase (kinds : Array String) (tokens : Array Bool) (foundation std : SPackage)
    (planned : Array (String × String)) (c : Json) : Except String Json := do
  let name ← c.getObjValAs? String "name"
  let pkgs ← (← c.getObjVal? "packages").getArr?
  let pkgs ← pkgs.mapM (packageOfJson kinds tokens)
  -- the standard library, unless the case is it
  let all := withLibraries foundation std pkgs
  let (files, unsupported) := Resolve.resolveAll all planned
  let files := files.map fun r => Json.mkObj
    [("package", jstr r.pkg), ("path", jstr r.path),
     ("trust_sites", toJson r.trustSites),
     ("owned_assumptions", toJson r.ownedAssumptions),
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
  let foundation ← packageOfJson kinds tokens (← input.getObjVal? "foundation")
  let std ← packageOfJson kinds tokens (← input.getObjVal? "std")
  let cases ← (← input.getObjVal? "cases").getArr?
  let cases ← cases.mapM (resolveCase kinds tokens foundation std planned)
  return Json.mkObj
    [("codes", Json.arr (Resolve.codes.toArray.map jstr)), ("cases", Json.arr cases)]

/-- What the compiler's resolver made of each file of a case. -/
def namesIn (files : Array Json) : Except String (Std.HashMap String (Std.HashMap Nat Types.RDef)) := do
  let mut out := {}
  for f in files do
    let key := s!"{← f.getObjValAs? String "package"}/{← f.getObjValAs? String "path"}"
    let mut m : Std.HashMap Nat Types.RDef := {}
    for u in ← (← f.getObjVal? "uses").getArr? do
      let u ← u.getArr?
      m := m.insert (← u[0]!.getNat?) (Types.RDef.parse (← u[1]!.getStr?))
    out := out.insert key m
  return out

def namesOf (c : Json) : Except String (Std.HashMap String (Std.HashMap Nat Types.RDef)) := do
  namesIn (← (← c.getObjVal? "names").getArr?)

def typesCase (kinds : Array String) (tokens : Array Bool) (foundation std : SPackage) (c : Json)
    (std32 : Option SPackage := none)
    (stdNames : Std.HashMap String (Std.HashMap Nat Types.RDef) := {}) :
    Except String Json := do
  let name ← c.getObjValAs? String "name"
  -- A missing field is the legacy 64-bit target. An explicit malformed or
  -- unsupported target is not silently replaced by that default (T12).
  let pointerBits ← match c.getObjVal? "pointer_bits" with
    | .error _ => pure 64
    | .ok value => value.getNat?
  if pointerBits != 32 && pointerBits != 64 then
    throw s!"case {name}: pointer_bits must be 32 or 64"
  let pkgs ← (← c.getObjVal? "packages").getArr?
  let pkgs ← pkgs.mapM (packageOfJson kinds tokens)
  let selectedStd := if pointerBits == 32 then std32.getD std else std
  let all := withLibraries foundation selectedStd pkgs
  let alone ← match c.getObjVal? "alone" with
    | .error _ => pure (pkgs.isEmpty || pkgs.all (·.standard))
    | .ok value => value.getBool?
  let names ← namesOf c
  let unresolved := (c.getObjValAs? (Array String) "unresolved").toOption.getD #[]
  -- the shipped library's names are given once, beside the cases
  let shared := !pkgs.any (·.standard)
  let nameOf (key : String) :=
    match names[key]? with
    | some m => m
    | none => if shared then stdNames[key]?.getD {} else {}
  let files := all.flatMap fun p => p.files.map fun f =>
    ({ pkg := p.name, path := f.path, standard := p.standard, src := f,
       names := nameOf s!"{p.name}/{f.path}", unresolved := unresolved.contains s!"{p.name}/{f.path}" } : Types.TFile)
  let dependencies ← match c.getObjVal? "dependencies" with
    | .ok edges => fromJson? edges
    | .error _ => pure #[]
  let (results, unsupported) := Types.checkAll files alone pointerBits dependencies
  let files := results.map fun r => Json.mkObj
    [("package", jstr r.pkg), ("path", jstr r.path),
     ("uses", Json.arr (r.uses.map fun (t, d) => Json.arr #[toJson t, jstr d])),
     -- the comparison reads warnings with the errors, by code
     ("errors", Json.arr ((r.errors ++ r.warnings).map fun (code, line) => Json.arr #[jstr code, toJson line])),
     ("skipped", Json.arr (r.skipped.map fun (a, b, l1, l2, why, includeRoot) =>
        Json.arr (#[toJson a, toJson b, toJson l1, toJson l2, jstr why] ++
          if includeRoot then #[Json.bool true] else #[])))]
  return Json.mkObj
    [("name", jstr name), ("files", Json.arr files),
     ("unsupported", Json.arr (unsupported.map jstr))]

def types (input : Json) : Except String Json := do
  let kinds ← (← input.getObjVal? "kinds").getArr?
  let kinds ← kinds.mapM (·.getStr?)
  let tokens ← (← input.getObjVal? "tokens").getArr?
  let tokens ← tokens.mapM (·.getBool?)
  let foundation ← packageOfJson kinds tokens (← input.getObjVal? "foundation")
  let std ← packageOfJson kinds tokens (← input.getObjVal? "std")
  -- The target-specialized library is shared by cases, rather than
  -- embedding a copy of the whole library in every case's packages.
  let std32 ← match input.getObjVal? "std32" with
    | .error _ => pure std
    | .ok value => packageOfJson kinds tokens value
  let stdNames ← match input.getObjVal? "std_names" with
    | .error _ => pure {}
    | .ok value => namesIn (← value.getArr?)
  let cases ← (← input.getObjVal? "cases").getArr?
  -- each case is checked on its own: in parallel
  let tasks := cases.map fun c => Task.spawn fun _ => typesCase kinds tokens foundation std c (some std32) stdNames
  let cases ← tasks.mapM Task.get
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
  | ["configuration", inp, out] => run (fun input => do
      let requests ← input.getArr?
      return toJson (← requests.mapM fun request => do
        let c ← fromJson? (← request.getObjVal? "configuration") (α := Organization.Configuration)
        let p ← fromJson? (← request.getObjVal? "predicate") (α := Organization.Predicate)
        return match Organization.evaluate c p with
          | .ok b => Json.mkObj [("selected", toJson b)]
          | .error e => Json.mkObj [("error", toJson e)])) inp out
  | ["organization", inp, out] => run Organization.compareCases inp out
  | ["lex", inp, out] => run (fun input => do
      let texts ← input.getArr?
      return Json.arr (← texts.mapM fun t => do
        let text ← t.getStr?
        let (toks, errs, covered) := Parse.lex text.toUTF8
        return Json.mkObj [
          ("covered", toJson covered),
          ("tokens", Json.arr (toks.map fun k => Json.arr #[jstr k.kind, toJson k.start, toJson k.stop])),
          ("errors", Json.arr (errs.map fun e => Json.arr #[toJson e.code, toJson e.at_]))])) inp out
  | ["parse", inp, out] => run (fun input => do
      let texts ← input.getArr?
      return Json.arr (← texts.mapM fun t => do
        let text ← t.getStr?
        let src := text.toUTF8
        let (toks, errs, covered) := Parse.lex src
        if !covered || !errs.isEmpty then
          return Json.mkObj [("covered", toJson false)]
        match Parse.Grammar.parse src toks with
        | .ok elems => return Json.mkObj [("covered", toJson true),
            ("tree", Json.arr (elems.map fun e =>
              Json.arr #[jstr e.kind, toJson e.start, toJson e.stop, toJson e.next]))]
        | .error e => return Json.mkObj [("covered", toJson true),
            ("error", Json.arr #[toJson e.code, toJson e.at_])])) inp out
  | ["unfolding", inp, out] => run (fun input => do
      let requests ← fromJson? input (α := Array Unfolding.Request)
      return toJson (requests.map Unfolding.permits)) inp out
  | _ =>
    IO.eprintln "usage: reference resolve|types|unfolding|configuration|organization|lex|parse <in> <out>"
    return 2
