import Reference.Cst
import Reference.Parse.Grammar

namespace Reference

-- plumbing: feed actual fixture bytes to the Lean parser
def parseFixture (path src : String) : Except String SFile := do
  let bytes := src.toUTF8
  let (tokens, errors, covered) := Parse.lex bytes
  unless covered && errors.isEmpty do throw s!"lexer failed on {path}"
  let .ok es := Parse.Grammar.parse bytes tokens | throw s!"parser failed on {path}"
  return { path, bytes, lines := lineStarts bytes,
           elems := es.map fun e => ⟨e.kind, e.token, e.start, e.stop, e.next⟩ }

end Reference
