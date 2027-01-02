import Reference.OwnedMutations

/-! Exercise accepted emitted bodies. Construct each argument twice from one
description: a Core initializer and the corresponding source expression.
The driver can then observe actual destructor order in a compiled caller. -/
open Reference Proverb.CoreSpec Proverb.CoreSpec.Kernel

namespace OwnedCorpus

abbrev Op := Operand KTm KTy
structure Builder where
  seed : Nat
  next : Nat := 65
  choices : Nat := 1
  wrap : Owned.Body → Owned.Body := id

abbrev Make := StateT Builder (Except String)

def choose (count : Nat) : Make Nat := do
  if count == 0 then throw "empty type"
  let b ← get
  set {b with seed := b.seed / count, choices := b.choices * count}
  return b.seed % count

def bindValue (ty : Ty) (rhs : RVal KTm KTy) (src : String) : Make (Op × String) := do
  let b ← get
  let x := "$input" ++ toString b.next
  set {b with next := b.next+1, wrap := fun k => b.wrap (.var x ty (.assign (.loc x) rhs k))}
  return (.move (.loc x),src)

def make (w : Shared.World) : Nat → Shared.Ty → Make (Op × String)
  | 0, _ => throw "input depth"
  | n+1, t => do
    match t with
    | .unit => return (.const .unit,"()")
    | .bool =>
      let b := (← choose 2) == 1
      return (.const (.bool b),toString b)
    | .int width signed word =>
      let i := (← get).next
      modify fun b => {b with next := i+1}
      let suffix := if word then "usize" else (if signed then "i" else "u") ++ toString width
      return (.const (.int i width signed word), toString i ++ suffix)
    | .record name =>
      let some d := w.records.lookup name | throw "record"
      let fields ← d.fields.mapM fun (f,u) => do
        let (o,s) ← make w n u
        return ((f,o), f ++ ": " ++ s)
      bindValue t.core (.struct t.core (fields.map Prod.fst) [])
        (name ++ " { " ++ String.intercalate ", " (fields.map Prod.snd) ++ " }")
    | .enumType name =>
      let some d := w.enums.lookup name | throw "enum"
      let some (v,ts) := d.variants[← choose d.variants.length]? | throw "variant"
      let vs ← ts.mapM (make w n)
      let payload := if vs.isEmpty then "" else "(" ++ String.intercalate ", " (vs.map Prod.snd) ++ ")"
      bindValue t.core (.variant t.core v (vs.map Prod.fst) []) (name ++ "::" ++ v ++ payload)
    | .tuple ts =>
      let vs ← ts.mapM (make w n)
      bindValue t.core (.tuple (vs.map Prod.fst))
        ("(" ++ String.intercalate ", " (vs.map Prod.snd) ++ (if vs.length == 1 then ",)" else ")"))
    | .array u len =>
      let vs ← (List.replicate len u).mapM (make w n)
      bindValue t.core (.array u.core (vs.map Prod.fst))
        ("[" ++ String.intercalate ", " (vs.map Prod.snd) ++ "]")

def witnesses (h : Shared.Header) : Except String (List (String × Nat)) := do
  let mut choices := [[]]
  for (x,_,_) in h.params do
    let mut domain := []
    for need in h.needs do
      match need with
      | .equal y n | .equalU32 y n => if x == y then domain := [n]
      | .bound y n => if x == y && domain.isEmpty then domain := List.range (min n 5)
      | _ => pure ()
    if !domain.isEmpty then
      choices := choices.flatMap fun a => domain.map fun n => (x,n)::a
  let some values := choices.find? (fun a => h.needs.all fun
    | .equal x n | .equalU32 x n => a.lookup x == some n
    | .bound x n => (a.lookup x).any (· < n)
    | .apart x y => (a.lookup x).any fun i => (a.lookup y).any (· != i)
    | .lt x y => (a.lookup x).any fun i => (a.lookup y).any (i < ·)
    -- This sampler only constructs index witnesses. Report a coverage
    -- gap for other contracts, even when the index constraints hold.
    | .conj .. | .disj .. | .imp .. | .neg .. | .falseProp
    | .above .. | .same .. => false)
    | throw "entry precondition"
  return values

def outputTy (h : Shared.Header) : Ty :=
  let ts := h.params.filterMap fun (_,m,t) => if m == .val then none else some t.core
  if ts.isEmpty then h.result.core else .tuple (h.result.core::ts)

def entry (w : Shared.World) (f : String) (h : Shared.Header) (seed : Nat) :
    Except String (Owned.Body × String × String × Nat) := do
  let required ← witnesses h
  let build : Make (List (Op × String)) := h.params.mapM fun (x,m,t) => do
    let some k := required.lookup x | do
      let (o,src) ← make w 16 t
      if m == .val then return (o,src)
      return ← bindValue t.core (.use o) src
    let .int width signed word := t | throw "entry precondition type"
    return (.const (.int k width signed word), toString k ++ (if word then "usize" else "u32"))
  let (vs,b) ← build.run {seed}
  let mut args := []
  let mut sources := []
  let mut setup := ""
  let mut outputs := []
  for ((_,m,_),(o,src)) in h.params.zip vs do
    if m == .val then
      args := Arg.val o::args
      sources := src::sources
    else
      let .move p := o | throw "borrow initializer"
      let name := s!"input{args.length}"
      let mode := if m == .mut then "mut " else ""
      setup := setup ++ s!"let {mode}{name} = {src}; "
      sources := ("&" ++ mode ++ name)::sources
      args := (if m == .mut then Arg.mut p else Arg.shr p)::args
      outputs := o::outputs
  let finish : Owned.Body := if outputs.isEmpty then .ret (.move (.loc "$r")) [] else
    .var "$out" (outputTy h) (.assign (.loc "$out")
      (.tuple (.move (.loc "$r")::outputs.reverse)) (.ret (.move (.loc "$out")) []))
  let body := b.wrap (.var "$r" h.result.core (.assign (.loc "$r")
    (.call {callee := .fn f} args.reverse [] [] []) finish))
  return (body,setup,f ++ "(" ++ String.intercalate ", " sources.reverse ++ ")", b.choices)

def cell : Run.Cell → String
  | .int v => toString v
  | .bool b => toString b
  | .tag n => "tag" ++ toString n
  | .empty => "_"
  | _ => "?"

def cells (P : Program) : Nat → Owned.Stored → Except String (List String)
  | 0, _ => throw "result depth"
  | _+1, .scalar c => pure [cell c]
  | n+1, .node name _ tag fs => do
    let fields := (← fs.mapM fun (_,v) => cells P n v).flatten
    let some t := tag | return fields
    let some d := P.enums.find? (·.name == name) | throw "result enum"
    let some i := d.variants.findIdx? (·.1 == t) | throw "result tag"
    let .ok size := Run.size P (.named name [] [] []) | throw "result size"
    return ("tag" ++ toString i)::fields ++ List.replicate (size-1-fields.length) "_"
  | _, _ => throw "missing result"

-- Emit only observable u32 and bool leaves. A mismatched enum arm writes
-- an invalid byte, even when the expected arm has no payload.
abbrev Output := String × List Nat

def combine (xs : List Output) : Output :=
  (String.join (xs.map Prod.fst), xs.flatMap Prod.snd)

def leaves (p : Program) : Nat → Ty → Owned.Stored → String → Except String Output
  | 0, _, _, _ => throw "observation depth"
  | n+1, t, v, path => do
    match t,v with
    | .int 32 false false, .scalar (.int i) => return ("emit_u32(" ++ path ++ ");", [i.toNat])
    | .bool, .scalar (.bool b) =>
      return ("emit_u32(if " ++ path ++ " { 1u32 } else { 0u32 });", [if b then 1 else 0])
    | .int .., .scalar _ => return ("",[])
    | .array u _, .node _ _ _ fs =>
      return combine (← fs.mapM fun (i,z) => leaves p n u z (path ++ "[" ++ i ++ "]"))
    | .tuple ts _, .node _ _ _ fs =>
      return combine (← (ts.zip fs).mapM fun (u,i,z) => leaves p n u z (path ++ "." ++ i))
    | .named name .., .node _ _ none fs =>
      let some d := p.structs.find? (·.name == name) | throw "unknown record"
      return combine (← (d.fields.zip fs).mapM fun ((f,u),_,z) => leaves p n u z (path ++ "." ++ f))
    | .named name .., .node _ _ (some tag) fs =>
      let some d := p.enums.find? (·.name == name) | throw "unknown enum"
      let mut arms := ""
      let mut values := []
      for (label,ts) in d.variants do
        let names := ts.zipIdx.map fun (_,i) => s!"leaf{n}_{i}"
        let args := if names.isEmpty then "" else "(" ++ String.intercalate ", " names ++ ")"
        arms := arms ++ name ++ "::" ++ label ++ args ++ " => {"
        if tag == label then
          let (src,vs) := combine (← ((ts.zip fs).zip names).mapM fun ((u,_,z),x) => leaves p n u z x)
          values := vs
          arms := arms ++ src
        else arms := arms ++ "let _ = putchar(33i32);"
        arms := arms ++ "},"
      return ("match &" ++ path ++ " {" ++ arms ++ "}",values)
    | _,_ => throw ("unexpected output at " ++ path)

def outputs (p : Program) (h : Shared.Header) (v : Owned.Stored) : Except String Output := do
  let loans := h.params.zipIdx.filterMap fun ((_,m,t),i) =>
    if m == .val then none else some ((t.core : Ty),s!"input{i}")
  if loans.isEmpty then return ← leaves p 64 h.result.core v "ANSWER"
  let .node _ _ _ fs := v | throw "output tuple"
  let paths := (h.result.core,"ANSWER")::loans
  unless paths.length == fs.length do throw "output arity"
  return combine (← (paths.zip fs).mapM fun ((t,x),_,z) => leaves p 64 t z x)

def observe (P : Program) (h : Shared.Header) (b : Owned.Body) : Except String Lean.Json := do
  let p := {P with fns := ("$entry",{ret := .owned (outputTy h)})::P.fns,
                   bodies := ("$entry",b)::P.bodies}
  let outcome ← (Owned.run p {pc := .exec b} 10000).mapError (·.form)
  let ref := Run.run p "$entry"
  match outcome,ref with
  | .aborted,.aborted => return Lean.Json.mkObj [("abort",.bool true)]
  | .returned v events,.returned cs =>
    let got ← cells p 64 v
    if got != cs.map cell then throw "MISMATCH return"
    let trace ← events.filterMapM fun
      | .drop _ name value => do return some (name, ← cells p 64 value)
      | _ => pure none
    let (src,values) ← outputs p h v
    return Lean.Json.mkObj [("result",Lean.toJson got), ("drops",Lean.toJson trace),
      ("print",.str src), ("leaves",Lean.toJson values)]
  | .stuck f,_ => throw s!"FAULT {repr f}"
  | _,.stuck msg => throw ("Run: " ++ msg)
  | _,.outOfFuel => throw "Run fuel"
  | _,_ => throw "MISMATCH outcome"

def test (base : Program) (xs : List Shared.Input) : Except String (Array Lean.Json × Nat) := do
  let p ← Owned.Input.project base xs
  let some x := xs.head? | throw "empty"
  let some (f,h) := x.world.functions.find? (fun (_,h) => !h.dropDef) | throw "no entry"
  let mut results := #[]
  let mut count := 1
  for i in [:32] do
    if i >= count then break
    let (b,setup,src,choices) ← entry x.world f h i
    count := max count choices
    let r ← match observe p h b with
      | .error "fuel" => continue
      | other => other
    results := results.push (Lean.Json.mkObj [("setup",.str setup),("call",.str src),("out",r)])
  if count > 32 then throw "input combinations"
  return (results,count - results.size)

def mutation (base : Program) (xs : List Shared.Input) (name : String) : Except String String := do
  let bug ← match name with
    | "movedField.prvb" => pure Owned.Mutations.Bug.movedField
    | "missingBranch.prvb" => pure .missingBranch
    | "reversed.prvb" => pure .reversed
    | _ => throw s!"unknown directed case {name}"
  let p ← Owned.Input.project base xs
  let some x := xs.getLast? | throw "empty mutation input"
  let (b,_,_,_) ← entry x.world "f" x.header 1
  Owned.Mutations.exercise bug p x b

open Lean in
def corpus (directed : Bool) (base : Program) (trees verdicts : Json) : Except String Json := do
  let kinds ← trees.getObjValAs? (Array String) "kinds"
  let tokens ← trees.getObjValAs? (Array Bool) "tokens"
  let cases ← (← trees.getObjVal? "cases").getArr?
  let statuses ← (← verdicts.getObjVal? "cases").getArr?
  unless cases.size == statuses.size do throw "verdict count"
  let mut rows := #[]
  for j in cases, status in statuses do
    let name ← j.getObjValAs? String "name"
    unless name == (← status.getObjValAs? String "name") do throw "verdict order"
    unless (← status.getObjValAs? String "verdict") == "accept" do continue
    let inputs ← Shared.JsonInput.isolated kinds tokens j
    let extra ← if directed then do
        let report ← mutation base inputs name
        pure [("mutation",Json.str report)]
      else pure []
    let row := match test base inputs with
      | .ok (runs,skipped) =>
        let calls := if runs.isEmpty then ("gap",Json.str "fuel") else ("runs",Json.arr runs)
        [calls, ("fuel",toJson skipped)]
      | .error why => [("gap", Json.str why)]
    rows := rows.push (Json.mkObj (("name",.str name)::(row ++ extra)))
  if directed && rows.size != 3 then throw "expected three accepted mutations"
  return .arr rows

end OwnedCorpus

def main (args : List String) : IO Unit := do
  let [input,verdicts,output] := args.take 3 | throw (IO.userError "expected trees, verdicts, output")
  let base : Program := {env := ← Proverb.ProofKernel.initial}
  let trees ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile input))
  let vs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile verdicts))
  let result ← IO.ofExcept (OwnedCorpus.corpus (args.contains "mutate") base trees vs)
  IO.FS.writeFile output result.compress
