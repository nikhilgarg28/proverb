import Proverb.TermStore
import Proverb.CoreSpec.TermStore
import Proverb.CoreSpec.Export
open Lean Proverb.ProofKernel Proverb.ProofKernel.Store

/-- The Lean side of `cargo xtask diff-store`, one request and one answer
per line:

* `{"write": path, "terms": [term]}`: put the terms in an empty store in
  order, write it to `path`, answer `{"roots": [id]}` (or `{"error": e}`).
* `{"read": path, "roots": [id]}`: read the store at `path`, answer
  `{"accept": true, "terms": [term]}` with the terms the ids name, or
  `{"accept": false, "error": e}`.
* `{"add": [term]}`: put the terms in the one store kept across requests,
  answer `{"roots": [id]}`.
* `{"write combined": path}`: write the one store, answer `{"written": true}`.
* `{"core write": path, "terms": [Core term]}` and `{"core read": path,
  "roots": [id]}`: as `write` and `read`, for Core terms. -/
def answer (combined : IO.Ref Store) (line : String) : IO Json := do
  let some json := (Json.parse line).toOption | return Json.mkObj [("error", "not JSON")]
  if let .ok terms := json.getObjValAs? (Array Proverb.ProofKernel.Term) "add" then
    match (terms.mapM intern).run (← combined.get) with
    | .error e => return Json.mkObj [("error", .str e)]
    | .ok (roots, store) =>
      combined.set store
      return Json.mkObj [("roots", toJson (roots.map UInt32.toNat))]
  if let .ok path := json.getObjValAs? String "write combined" then
    IO.FS.writeBinFile path (write (← combined.get))
    return Json.mkObj [("written", true)]
  if let .ok path := json.getObjValAs? String "write" then
    let .ok terms := json.getObjValAs? (Array Proverb.ProofKernel.Term) "terms" | return Json.mkObj [("error", "no terms")]
    match (terms.mapM intern).run {} with
    | .error e => return Json.mkObj [("error", .str e)]
    | .ok (roots, store) =>
      IO.FS.writeBinFile path (write store)
      return Json.mkObj [("roots", toJson (roots.map UInt32.toNat))]
  if let .ok path := json.getObjValAs? String "core write" then
    let .ok terms := json.getObjValAs? (Array Proverb.CoreSpec.Kernel.KTm) "terms" | return Json.mkObj [("error", "no terms")]
    match (terms.mapM Proverb.CoreSpec.TermStore.internTm).run {} with
    | .error e => return Json.mkObj [("error", .str e)]
    | .ok (roots, store) =>
      IO.FS.writeBinFile path (write store)
      return Json.mkObj [("roots", toJson (roots.map UInt32.toNat))]
  if let .ok path := json.getObjValAs? String "core read" then
    let .ok roots := json.getObjValAs? (Array Nat) "roots" | return Json.mkObj [("error", "no roots")]
    match read (← IO.FS.readBinFile path) with
    | .error e => return Json.mkObj [("accept", false), ("error", .str e)]
    | .ok store =>
      match roots.mapM (Proverb.CoreSpec.TermStore.unfoldTm store ·.toUInt32) with
      | some terms => return Json.mkObj [("accept", true), ("terms", toJson terms)]
      | none => return Json.mkObj [("accept", true), ("error", "a root is not a term of the store")]
  let .ok path := json.getObjValAs? String "read" | return Json.mkObj [("error", "no request")]
  let .ok roots := json.getObjValAs? (Array Nat) "roots" | return Json.mkObj [("error", "no roots")]
  match read (← IO.FS.readBinFile path) with
  | .error e => return Json.mkObj [("accept", false), ("error", .str e)]
  | .ok store =>
    match roots.mapM (unfold store ·.toUInt32) with
    | some terms => return Json.mkObj [("accept", true), ("terms", toJson terms)]
    | none => return Json.mkObj [("accept", true), ("error", "a root is not in the store")]

def main : IO Unit := do
  let combined ← IO.mkRef ({} : Store)
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (← answer combined line).compress
    output.flush
