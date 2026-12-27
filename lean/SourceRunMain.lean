import Reference.Source

/-! A JSON array of {name, source} in. One observation per request out.
Only a successful check and execution can produce a return value. -/
open Lean Reference Reference.Source Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- plumbing: encode the observable return value
private def render : Run.Outcome → Except String String
  | .returned [.int v] => .ok s!"returns {v}"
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

-- spec: syntax.lex.tokens syntax.fn mod.names.lookup types.primitive
private def observe (threshold : Nat) (env : Environment) (source : String) : Except String (List (String × Json)) := do
  let bytes := source.toUTF8
  let reject := fun (stage err : String) => [("stage", toJson stage), ("error", toJson err)]
  let (toks, errors, covered) := Parse.lex bytes
  unless covered do throw "lexer outside coverage"
  if let some e := errors[0]? then return reject "lex" (code e.code)
  let elems ← match Parse.Grammar.parse bytes toks with
    | .error e => return reject "parse" (code e.code)
    | .ok es => pure (es.map fun e => (⟨e.kind, e.token, e.start, e.stop, e.next⟩ : Elem))
  let f : SFile := ⟨"main.prvb", bytes, elems, lineStarts bytes, none⟩
  let (rs, gaps) := Resolve.resolveAll #[⟨"example", false, #[f]⟩] #[]
  unless gaps.isEmpty do throw s!"resolution gaps: {repr gaps}"
  let #[r] := rs | throw "expected one resolved file"
  if let some (err, _) := r.errors[0]? then return reject "resolve" err
  let names := r.uses.foldl (fun m (t,d) => m.insert t (Types.RDef.parse d)) ({} : Std.HashMap Nat Types.RDef)
  let (cs, gaps) := Types.checkAll #[{pkg := r.pkg, path := r.path, standard := false, src := f, names}] false 64
  let #[c] := cs | throw "expected one checked file"
  unless gaps.isEmpty && c.skipped.isEmpty do throw s!"type gaps: {repr gaps} {repr c.skipped}"
  if let some (err, _) := c.errors[0]? then return reject "types" err
  let (program, state) ← (translate env ⟨f, names, Std.HashMap.ofList c.uses.toList⟩).run {}
  return [("names", toJson r.uses), ("types", toJson c.uses), ("steps", toJson state.steps)] ++
    (← execute threshold program)

-- plumbing: batched JSON input and output
def main (args : List String) : IO Unit := do
  let [path, n] := args | throw (IO.userError "usage: source-run <requests.json> <threshold>")
  let some threshold := n.toNat? | throw (IO.userError "expected a numeric threshold")
  let .ok requests := Json.parse (← IO.FS.readFile path) >>= Json.getArr?
    | throw (IO.userError "expected JSON array")
  let env ← Proverb.ProofKernel.initial
  for request in requests do
    let .ok name := request.getObjValAs? String "name" | throw (IO.userError "missing name")
    let .ok text := request.getObjValAs? String "source" | throw (IO.userError "missing source")
    match observe threshold env text with
    | .error why => throw (IO.userError s!"{name}: {why}")
    | .ok fields => IO.println (Json.mkObj (("name", toJson name) :: fields)).compress
