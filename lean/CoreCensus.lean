/-
Counts, over the litmus corpus, what the model's core syntax has that
chapter 13 does not (`issues/core-conformance.md`, "Where they differ").
Each row is one departure, grouped under the step of that task that removes
it. A program with no row can be written in `CoreSpec.Syntax` form for
form; the others are the work list. Declarations count whether or not the
program's `main` reaches them.

  lake env lean --run CoreCensus.lean

This is tooling. It is not part of what is proved.
-/
import Proverb
open Proverb Proverb.Litmus

namespace CoreCensus

def placeTags : Place → List String
  | .elem .. | .range .. => ["3 bounds of an element or range place found by search"]
  | _ => []

def operandTags : Operand → List String
  | .copy p | .move p => placeTags p
  | _ => []

def argTags : Arg → List String
  | .val o => operandTags o
  | .shr p | .mut p => placeTags p

def callTags (prog : Program) (f : String) : List String :=
  match prog.fn? f with
  | some d =>
    (if d.needsP.isEmpty then [] else ["3 a callee's `needs` proposition found by search"]) ++
    (if d.lparams.isEmpty then [] else ["3 logical arguments of a call found by matching"])
  | none => []

def rvalTags (prog : Program) : RVal → List String
  | .unary _ o => "2 primitive operation as its own form, not a call" :: operandTags o
  | .prim _ a b => "2 primitive operation as its own form, not a call" :: (operandTags a ++ operandTags b)
  | .use o => operandTags o
  | .call f as _ _ => callTags prog f ++ as.flatMap argTags
  | .instance _ as _ _ => as.flatMap argTags
  | .construct _ fs | .struct _ fs => fs.flatMap (operandTags ·.2)
  | .variant _ _ os | .enum _ _ os | .array os => os.flatMap operandTags
  | .emptyArray _ => []
  | .arrayRepeat o _ => operandTags o
  | .len p => placeTags p
  | .callPtr o as => operandTags o ++ as.flatMap argTags

/-- Whether control can leave the statement at its end. -/
partial def fallsThrough : Stmt → Bool
  | .ret .. | .returnPlace .. | .abort | .eliminateFalse | .brk _ | .cont _ => false
  | .seq a b => fallsThrough a && fallsThrough b
  | _ => true

mutual
partial def stmtTags (prog : Program) : Stmt → List String
  | .skip | .var .. | .unpack _ | .destruct _ | .pack _ | .brk _ | .cont _ | .abort
  | .end_ _ | .release _ | .enter .. | .enterInstance .. => []
  | .seq a b =>
    (match a with
     | .caseE .. | .casePlace .. | .logicalIf .. =>
       if fallsThrough a then ["3 arms merge with no join point or jump"] else []
     | _ => []) ++ stmtTags prog a ++ stmtTags prog b
  | .assign p r => placeTags p ++ rvalTags prog r
  | .step g _ _ => callTags prog g
  | .stepInstance .. => []
  | .deedStep _ => ["2 deed step form (`DeedStep`, `DeedRecordStep`)"]
  | .logicalIf _ y n => "2 `logicalIf`" :: (stmtTags prog y ++ stmtTags prog n)
  | .take _ p | .put p _ => placeTags p
  | .caseE o arms => operandTags o ++ armsTags prog arms
  | .casePlace _ p arms => placeTags p ++ armsTags prog arms
  | .loop _ b => "3 loop with no head signature" :: stmtTags prog b
  | .ret o _ => operandTags o
  | .returnPlace p _ => placeTags p
  | .eliminateFalse => ["2 `eliminateFalse` justified by a whole-body certificate"]
  | .drop p => "2 `drop` as its own form, not a call" :: placeTags p
  | .let_ .. => ["3 `let` proved by search"]
  | .hold _ _ p => placeTags p
  | .holdCall _ f as _ _ => callTags prog f ++ as.flatMap argTags
  | .holdCallInstance _ _ as _ _ => as.flatMap argTags
partial def armsTags (prog : Program) : Arms → List String
  | .nil => []
  | .cons _ _ s rest => stmtTags prog s ++ armsTags prog rest
end

def fnTags (prog : Program) (d : FnDecl) : List String :=
  (if d.deedContract.isSome then ["2 second contract on a function (`deedContract`)"] else []) ++
  (if d.typedPostcondition.isSome then ["2 third contract on a function (`typedPostcondition`)"] else []) ++
  (if d.intrinsic.isSome then ["4 lifetime intrinsic"] else []) ++
  (if d.givesP.isEmpty || d.body.isNone then [] else ["3 a `gives` proposition found by search at `return`"]) ++
  (match d.body with
   | some b => stmtTags prog b
   | none => [])

def programTags (prog : Program) : List String :=
  let fns := prog.fns ++ prog.genericFns.map (·.definition) ++
    prog.impls.flatMap (·.members.map (·.definition))
  let structs := prog.structs ++ prog.genericStructs.map (·.definition)
  (fns.flatMap (fnTags prog) ++
    (if structs.any (fun s => s.sharedReference || s.mutableReference) then
      ["4 reference type known to the core"] else []) ++
    (if structs.any (!·.invariants.isEmpty) then
      ["3 struct invariant found by search at `pack`"] else [])).eraseDups

def allTests : List Test :=
  tests ++ GenericLitmus.tests ++ SignedModelLitmus.tests ++ AggregateModelLitmus.tests ++
  EnumModelLitmus.tests ++ EnumMatchLitmus.tests ++ EnumLoopLitmus.tests ++
  TypedPostconditionLitmus.tests ++ TypedRequirementLitmus.tests ++ LogicalWitnessLitmus.tests ++
  LogicalEvidenceLitmus.tests ++ MemberCertificateLitmus.tests

end CoreCensus

open CoreCensus in
def main : IO Unit := do
  let tagged := allTests.map fun t => programTags t.prog
  let tags := (tagged.flatMap id).eraseDups.toArray.qsort (· < ·)
  IO.println s!"{allTests.length} litmus programs"
  IO.println s!"{(tagged.filter (·.isEmpty)).length} use only forms of chapter 13"
  for step in ["2", "3", "4"] do
    let n := (tagged.filter (·.any (·.startsWith step))).length
    IO.println s!"\nstep {step}: {n} programs"
    for tag in tags do
      if tag.startsWith step then
        IO.println s!"  {(tagged.filter (·.contains tag)).length}\t{tag.drop 2}"
