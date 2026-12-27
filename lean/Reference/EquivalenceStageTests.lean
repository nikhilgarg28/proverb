import Reference.Validity.EquivalenceSource
import Reference.Parse.Grammar

/-! Reachability checks for the source presence theorem. Read the public
trait interfaces and the real litmus files through the reference parser. -/
open Reference Reference.Validity.Equivalence Reference.Validity.EquivalenceSource

-- plumbing: feed actual fixture bytes to the Lean parser
private def parse (path src : String) : Except String SFile := do
  let bytes := src.toUTF8
  let (tokens, errors, covered) := Parse.lex bytes
  unless covered && errors.isEmpty do throw s!"lexer failed on {path}"
  let .ok es := Parse.Grammar.parse bytes tokens | throw s!"parser failed on {path}"
  return { path, bytes, lines := lineStarts bytes,
           elems := es.map fun e => ⟨e.kind, e.token, e.start, e.stop, e.next⟩ }

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
private def presence (traits : SFile) (l : Level) (name src : String) : Except String Bool := do
  let f ← parse name src
  let some decl := (traits.nodes 0).find? (fun d => traits.langAttr d == some l.signature.2.1)
    | throw s!"trait for {name} missing"
  let some traitName := (traits.child decl "Ident").map traits.text | throw "unnamed trait"
  let some impl := (f.nodes 0).find? (fun n => f.kind n == "ImplItem" &&
    (f.child n "PathType").map f.text == some traitName) | throw s!"impl for {name} missing"
  let some items := f.child impl "ItemList" | throw s!"impl members missing in {name}"
  let some i := fromTrees? l traits decl f items | throw s!"outside the proved interface in {name}"
  return (presenceStage.check i).isOk

-- plumbing: compare member-presence outcomes on decided source fixtures
private def fixtures : Except String Unit := do
  let traits ← parse "foundation/logical/mod.prvb" (include_str "../../foundation/logical/mod.prvb")
  let cases : List (Level × String × String × Bool) := [
    (.partialEquiv, "members-written", include_str "../../litmus/gen-equiv-laws/members-written.accept.prvb", true),
    (.partialEquiv, "symm-missing", include_str "../../litmus/gen-equiv-laws/symm-missing.reject.prvb", false),
    (.equiv, "refl-written", include_str "../../litmus/gen-exact-equiv/refl-written.accept.prvb", true),
    (.equiv, "refl-missing", include_str "../../litmus/gen-exact-equiv/refl-missing.reject.prvb", false),
    -- The exact member exists. The fixture rejects later because its law is false.
    (.exactEquiv, "key-only", include_str "../../litmus/gen-exact-equiv/key-only.reject.prvb", true)]
  for (level, name, src, expected) in cases do
    unless (← presence traits level name src) == expected do
      throw s!"wrong member-presence verdict in {name}"

run_cmd do
  if let .error why := fixtures then throwError "{why}"
