import Reference.Owned
import Proverb.CoreSpec.Export

/-! Run complete callers from the compiler, including cleanup after the last
sample. No proof admission or Core rechecking is implied by this test. -/
open Lean Reference Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- Supply the stable primitive names omitted from the export.
def linkRuntime (raw : Program) : Program :=
  let u : Ty := .int 32 false false
  let op := fun (i : Intrinsic) (r : Ty) =>
    ({params := [("a",.val,u),("b",.val,u)], ret := .owned r, intrinsic := some i} : FnSig KTm KTy)
  let swap : FnSig KTm KTy := {params := [("a",.mut,u),("b",.mut,u)], ret := .owned (.tuple [])}
  {raw with
    fns := [("$drop",{intrinsic := some .drop}), ("std::mem::swap",swap),
      ("$lt.u32.u32",op (.cmp .lt) .bool), ("$eq.u32.u32",op (.cmp .eq) .bool),
      ("$add.proved.u32.u32",op (.arith .add .proved) u)] ++ raw.fns
    bodies := ("std::mem::swap",Owned.swapU32)::raw.bodies}

def executeCaller (p : Program) (name : String) : Except String (List (String × Int)) := do
  let some b := p.bodies.lookup name | throw "missing caller"
  match ← (Owned.run p {pc := .exec b} 100000).mapError (·.form) with
  | .returned _ events => events.filterMapM fun
    | .drop _ ty (.node _ _ _ [("n",.scalar (.int i))]) => return some (ty,i)
    | .drop .. => throw "unobservable destructor"
    | _ => return none
  | .stuck f => throw s!"FAULT {repr f}"
  | .aborted => throw "aborted"
  | .next _ => throw "unexpected step"

def main (args : List String) : IO Unit := do
  if let ["mutants",input,output] := args then
    let env ← Proverb.ProofKernel.initial
    let rows ← IO.FS.Handle.mk input .read
    let rules ← IO.FS.Handle.mk ((System.FilePath.mk input).withFileName "rules.txt") .read
    let out ← IO.FS.Handle.mk output .write
    repeat
      let line ← rows.getLine
      if line.isEmpty then break
      let json ← IO.ofExcept (Json.parse line)
      let data ← IO.ofExcept (json.getObjValAs? Exported "program")
      let p := linkRuntime (data.program env)
      let [(name,b)] := p.bodies.filter (·.1.endsWith "::exercise")
        | throw (IO.userError "expected one caller")
      let result := match Owned.run p {pc := .exec b} 10000 with
        | .ok (.returned ..) => "clean"
        | .ok (.stuck f) => "fault " ++ (((reprStr f.fault).splitOn " ").headD "?")
        | .ok .aborted => "abort"
        | .error g => "gap " ++ g.form
        | .ok (.next _) => "unexpected step"
      out.putStrLn (name ++ " " ++ result)
      let rule ← rules.getLine
      if rule.trimAscii == "accept".toSlice && result.startsWith "fault " then
        out.flush
        throw (IO.userError s!"accepted fault in {name}: {result}")
    return
  let [input,output] := args | throw (IO.userError "expected manifest, output")
  let env ← Proverb.ProofKernel.initial
  let files : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile input))))
  let mut results := #[]
  for file in files do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let exportData : Exported ← IO.ofExcept (json.getObjValAs? Exported "program")
    let raw := exportData.program env
    let p := linkRuntime raw
    for (name,_) in p.bodies do
      if name.endsWith "::exercise" then
        let row := match executeCaller p name with
          | .ok trace => ("complete",trace)
          | .error why => (why,[])
        results := results.push (name,row)
  IO.FS.writeFile output (toJson results).compress
