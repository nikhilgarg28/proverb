import Interfaces
import Widths
import Existing
import Selection

namespace Ground.Tests
open Reference.Organization Local

def syntaxOK (text : String) : Bool :=
  match Ports.lex ⟨"main.prvb", text.toUTF8, none⟩ with
  | .ok ts => match Ports.parse ts with
    | .ok tree => tree.bytes == ts.bytes && !tree.elems.isEmpty
    | _ => false
  | _ => false

#guard syntaxOK "fn main() -> u8 { 0u8 }"
#guard !syntaxOK "fn main( {"
#guard !syntaxOK "fn main() { \""
#guard (evaluate ⟨[], []⟩ (.any [.literal true, .atom (.flag "unknown")])).toOption.isNone
#guard lookupLexical [[], ["a","b"], ["c"]] == ["a","b"]
#guard (orphanCheck "C" "T" .other [.nominal "C", .parameter "P"]).toOption.isSome
#guard (orphanCheck "C" "T" .other [.parameter "P", .nominal "C"]).toOption.isNone
#guard (orphanCheck "C" "T" (.nominal "F") []).toOption.isNone
#guard (orphanCheck "T" "T" (.parameter "P") []).toOption.isSome
#guard (orphanStage.check ⟨"C", "T", .other, [.nominal "C", .parameter "P"]⟩).toOption.isSome
#guard (orphanStage.check ⟨"C", "T", .other, [.parameter "P", .nominal "C"]⟩).toOption.isNone
#guard Reference.Types.literalFits "i8" 128 true
#guard !Reference.Types.literalFits "i8" 129 true
#guard !Reference.Types.literalFits "u8" 0 true
#guard !Reference.Types.literalFits "usize" (2^32) false 32
#guard Reference.Types.literalFits "usize" (2^32) false 64
#guard (admit 32 32 false true 1).isSome
#guard (admit 32 64 false true 1).isNone

def ticket : Marks := ⟨false, true, false, false⟩
def plain : Marks := ⟨false, false, false, false⟩
def repeated : List Cmd := [.assign 6, .give, .give]

def verdict (a : Marks) (fields : List Field) (cmds : List Cmd) : String :=
  match compile.check ⟨a, fields, cmds⟩ with
  | .error (.inl _) => "bad class"
  | .error (.inr .unavailable) => "unavailable"
  | .error (.inr .unconsumed) => "unconsumed"
  | .error (.inr .reassigned) => "reassigned"
  | .ok _ => "ok"

#guard verdict ticket [] [.assign 6] == "unconsumed"
#guard verdict ticket [] [.assign 6, .snapshot, .give] == "ok"
#guard verdict ticket [] [.give, .assign 6] == "unavailable"
#guard verdict plain [] repeated == "unavailable"
#guard verdict {plain with copy := true} [] repeated == "ok"
#guard verdict ticket [] [.assign 6, .give, .assign 3] == "reassigned"
#guard verdict plain [⟨.linear, false⟩] [.give] == "bad class"
#guard verdict {ticket with copy := true} [] [] == "bad class"
#guard verdict {plain with logical := true} [⟨.plainMove, false⟩] [] == "bad class"
#guard !core .linear (some 1) [.endLocal]
#guard !core .linear (some 1) [.drop, .endLocal]
#guard !core .plainMove none [.move, .endLocal]
#guard !core .copy (some 1) [.store 2, .endLocal]
#guard core .plainMove (some 1) [.move, .store 2, .endLocal]
#guard (match compile.check ⟨{plain with drop := true}, [], [.assign 42, .snapshot]⟩ with
  | .ok code => code == [.store 42, .ghost, .drop, .endLocal] &&
      run 17 (erase code) == [.dropped 42]
  | _ => false)

end Ground.Tests

namespace Ground.Tests
open Ports

#guard agrees (observe .aborted) (observe .aborted)
#guard !agrees (observe .outOfFuel) (observe .outOfFuel)
#guard !agrees (observe (.returned [.ptr 1 0])) (observe (.returned [.ptr 1 0]))
#guard !agrees (observe (.returned [.int 256])) (observe (.returned [.int 0]))

-- Exercise the actual Lean pipeline from direct Core to both interpreters.
-- Compare with the expected value as well as with each other.
def interpreters : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  for (bits, w, z, n) in [(64, 8, false, 42), (32, 32, true, 65537), (64, 64, true, 2^32)] do
    let input := {sample env w z n with pointerWidth? := some bits}
    let .ok p := checkCore ⟨input, #[]⟩ | throw (IO.userError "Core rejected control")
    let src := observe (runCore p 100)
    unless agrees src (.ok (.returned n)) do throw (IO.userError "unexpected Core result")
    for policy in [Proverb.CoreSpec.Erase.Specialization.alwaysShare, .alwaysSpecialize] do
      let .ok q := erase p policy | throw (IO.userError "erasure failed")
      unless agrees src (observe (runIR q 100)) do throw (IO.userError "unexpected IR result")

#eval interpreters
end Ground.Tests
