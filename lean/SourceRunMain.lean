import Reference.Source

/-! A JSON array of {name, source} in. One observation per request out.
The two-argument command executes isolated modules. With a library input
the command stops at the first rejecting stage or at the type boundary.
The library input contains source, module layout, and the inventory of
reserved names. No trees, resolutions or type decisions cross this boundary. -/
open Lean Reference Reference.Source Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- plumbing: encode the observable return value
private def render : Run.Outcome → Except String String
  | .returned [.int v] => .ok s!"returns {v}"
  | .returned [] => .ok "returns ()"
  | .returned [.bool b] => .ok s!"returns {b}"
  | .stuck why => .error s!"stuck: {why}"
  | .outOfFuel => .error "out of fuel"
  | _ => .error "expected a scalar result"

-- spec: core.dyn.steps core.dyn.erasure
private def execute (threshold : Nat) (program : Program) : Except String (List (String × Json)) := do
  if let .error e := program.check then throw s!"invalid translation: {repr e}"
  let outcome ← render (Run.run program "main")
  let erase (policy : Erase.Specialization) : Except String String := do
    let ir ← (Erase.link program policy).mapError (·.message)
    render (IRRun.run ir)
  return [("outcome", toJson outcome), ("erased", toJson (← erase .alwaysSpecialize)),
    ("erasedShared", toJson (← erase .alwaysShare)), ("erasedThreshold", toJson (← erase (.threshold threshold)))]

-- plumbing: use the diagnostic code spelling of the litmus files
private def code (k : Nat) : String :=
  "P" ++ (String.ofList (List.replicate (4 - (toString k).length) '0')) ++ toString k

-- spec: syntax.lex.tokens syntax.fn
private def parseFile (path source : String) (block : Option String := none) :
    Except (String × String × Nat) SFile := do
  let bytes := source.toUTF8
  let lines := lineStarts bytes
  let atLine := fun (offset : Nat) => (lines.filter (· ≤ offset)).size
  let (toks, errors, covered) := Parse.lex bytes
  unless covered do throw ("gap", "lexer outside coverage", 0)
  if let some e := errors[0]? then throw ("lex", code e.code, atLine e.at_)
  let elems ← match Parse.Grammar.parse bytes toks with
    | .error e => throw ("parse", code e.code, atLine e.at_)
    | .ok es => pure (es.map fun e => (⟨e.kind, e.token, e.start, e.stop, e.next⟩ : Elem))
  return {path, bytes, elems, lines, block}

structure Libraries where
  packages : Array SPackage := #[]
  planned : Array (String × String) := #[]
  files : Array Types.TFile := #[]

-- plumbing: convert the reference resolver’s output into the type checker’s input
private def bindings (r : Resolve.FileResult) : Std.HashMap Nat Types.RDef :=
  r.uses.foldl (fun m (t,d) => m.insert t (Types.RDef.parse d)) {}

-- spec: mod.prelude mod.std
private def libraries (input : Json) : Except String Libraries := do
  let planned ← input.getObjValAs? (Array (String × String)) "planned"
  let packages ← (← (← input.getObjVal? "packages").getArr?).mapM fun p => do
    let name ← p.getObjValAs? String "name"
    let files ← (← (← p.getObjVal? "files").getArr?).mapM fun f => do
      let path ← f.getObjValAs? String "path"
      let text ← f.getObjValAs? String "text"
      (parseFile path text (f.getObjValAs? String "block").toOption).mapError fun e => s!"{name}/{path}: {e}"
    return (⟨name, true, files⟩ : SPackage)
  unless packages.map (·.name) == #["foundation", "std"] && packages.all (!·.files.isEmpty) do
    throw "expected foundation and std sources"
  let (rs, gaps) := Resolve.resolveAll packages planned
  unless gaps.isEmpty do throw s!"library resolution gaps: {repr gaps}"
  let mut files := #[]
  for p in packages do
    for f in p.files do
      let some r := rs.find? fun r => r.pkg == p.name && r.path == f.path | throw s!"missing {f.path}"
      unless r.errors.isEmpty do throw s!"library errors: {r.pkg}/{r.path} {repr r.errors}"
      files := files.push ({pkg := r.pkg, path := r.path, standard := true, src := f, names := bindings r} : Types.TFile)
  return { packages, planned, files }

-- spec: mod.names.lookup mod.prelude types.primitive
private def observe (libs : Libraries) (threshold : Nat) (env : Environment) (source : String) : Except String (List (String × Json)) := do
  let reject := fun (stage : String) (errors : Array (String × Nat)) =>
    [("stage", toJson stage), ("error", toJson errors[0]!.1), ("line",toJson errors[0]!.2), ("errors",toJson errors)]
  let f ← match parseFile "main.prvb" source with
    | .error ("gap", why, _) => throw why
    | .error (stage, err, line) => return reject stage #[(err, line)]
    | .ok f => pure f
  let (rs, gaps) := Resolve.resolveAll (libs.packages.push ⟨"example", false, #[f]⟩) libs.planned
  unless gaps.isEmpty do throw s!"resolution gaps: {repr gaps}"
  let #[r] := rs | throw "expected one resolved file"
  unless r.errors.isEmpty do return reject "resolve" r.errors
  let names := bindings r
  let (cs, gaps) := Types.checkAll (libs.files.push {pkg := r.pkg, path := r.path, standard := false, src := f, names}) false 64
  let #[c] := cs | throw "expected one checked file"
  unless gaps.isEmpty do throw s!"type gaps: {repr gaps}"
  unless c.skipped.isEmpty do
    if libs.files.isEmpty then throw s!"partial typing: {repr c.skipped}"
    return [("gap", toJson "partial typing"),
            ("reasons", toJson (c.skipped.map fun (_, _, _, _, why, _) => why))]
  unless c.errors.isEmpty do return reject "types" c.errors
  -- The corpus survey runs unwrapped files. It cannot claim that a well
  -- typed module would elaborate, prove its contracts or run correctly.
  unless libs.files.isEmpty do return [("stage", toJson "checked")]
  let (program, state) ← (translate env ⟨f, names, Std.HashMap.ofList c.uses.toList⟩).run {}
  return [("names", toJson r.uses), ("types", toJson c.uses), ("steps", toJson state.steps)] ++
    (← execute threshold program)

-- plumbing: batched JSON input and output
def main (args : List String) : IO Unit := do
  let path :: n :: rest := args | throw (IO.userError "usage: source-run <requests.json> <threshold> [libraries.json]")
  let some threshold := n.toNat? | throw (IO.userError "expected a numeric threshold")
  let .ok requests := Json.parse (← IO.FS.readFile path) >>= Json.getArr?
    | throw (IO.userError "expected JSON array")
  let libs ← match rest with
    | [lib] => IO.ofExcept (Json.parse (← IO.FS.readFile lib) >>= libraries)
    | [] => pure {}
    | _ => throw (IO.userError "expected at most one library file")
  let env ← Proverb.ProofKernel.initial
  for request in requests do
    let .ok name := request.getObjValAs? String "name" | throw (IO.userError "missing name")
    let .ok text := request.getObjValAs? String "source" | throw (IO.userError "missing source")
    match observe libs threshold env text with
    | .error why =>
      if libs.files.isEmpty then throw (IO.userError s!"{name}: {why}")
      IO.println (Json.mkObj [("name", toJson name), ("gap", toJson why)]).compress
    | .ok fields => IO.println (Json.mkObj (("name", toJson name) :: fields)).compress
