import Proverb.CoreSpec.Examples

/-! Shared source state for the first slice. The fragment starts at resolved syntax.
The chapter 13 examples supply the term carrier and primitive projections.
Only hypotheses in scope are proofs. No default proposition is admitted.

Flow is an immutable snapshot. All nine CoreSpec.State fields are shared.

| Field | Source meaning |
|---|---|
| locals | types, access modes, whole, opened or moved content |
| holds | live loans |
| logic | versions, proof facts and logical bindings |
| known | variant known at a place |
| payloads | variant and payload terms at a place |
| opened | names from opened trait values |
| openParams | parameters without Closed |
| closedVars | names known Closed |
| module | module for privacy checks |

Only locals and logic change in these programs. Snapshots are stored
directly instead of indexing a separate flow arena. -/
namespace Reference.Shared
open Proverb.CoreSpec
open Proverb.CoreSpec.Examples (LTy Ty)

abbrev Flow := State String LTy
abbrev Body := Stmt String LTy
abbrev Sig := FnSig String LTy
abbrev Path := RPlace String
abbrev Binding := String
abbrev Site := String
abbrev At (α : Type) := List (Site × α)

-- spec: elab.decides elab.perm-search
structure Call where
  target : String
  permissions : List Binding
  before : Flow
  after : Flow

inductive Use where
  | copy (p : Path) | move (p : Path) | openPlace (p : Path) | close (p : Path)
  | call (selected : Call)

-- spec: elab.hold ops.using.order values.drop.call
inductive Cleanup where
  | drop (place : Path) (call : Call)
  | exitScope (call : Call)
  | release (loan : Hold String LTy)
  | endLocal (name : String)

structure Arrival where
  before : Flow
  cleanup : List Cleanup
  after : Flow

-- spec: logic.facts.exits elab.join.value
inductive Origin where
  | before (fact : Binding)
  | edges (proofs : At Binding)
  | conditional (place : Path)

structure JoinSummary where
  incoming : At Arrival
  written : List Path
  listed : List Path
  unavailable : List String
  facts : List (Binding × Origin)
  entry : Flow

structure Obligation where
  rule : String
  site : Site
  goal : LTy
  context : Flow

structure SourcePlan where
  uses : At Use
  joins : At JoinSummary
  exits : At (List Cleanup)
  goals : List Obligation

-- An unanswered premise is distinct from a diagnosed program error.
inductive Change (α : Type) where
  | blocked (dependency : String)
  | advance (next : α)
  | reject (rule : String) (site : Site)
  | gap (duty : Site)

inductive Verdict (α : Type) where
  | accept (output : α)
  | reject (rule : String) (site : Site)
  | unspecified (duty : Site)

namespace Finish

-- spec: types.array elab.target-width
def readerTy : Ty := .named "Reader" [] [] []
def word : Ty := .int 64 false true
def u32 : Ty := .int 32 false false
def unitTy : Ty := .tuple []
def arrayTy (n : Nat) : Ty := .array u32 (.lit n)

-- spec: core.check.call core.check.apart
-- Specialize swap's two postconditions at its actual old and final terms.
def logic : Logic String LTy := { Examples.toy with
  hasType := fun L t A => L.lookup t = some A
  subst := fun σ A =>
    let eq := fun x y => LTy.prop ((σ.terms.lookup (finalName x)).getD (finalName x) ++
       " === " ++ (σ.terms.lookup y).getD y)
    match A with
    | .prop "final a === b" => eq "a" "b"
    | .prop "final b === a" => eq "b" "a"
    | other => other }

def takesReader : Sig := { params := [("r", .val, readerTy)] }
def swapSig : Sig := { params := [("a", .mut, u32), ("b", .mut, u32)]
                       gives := [("left", .prop "final a === b"), ("right", .prop "final b === a")] }

-- Resolved declarations, including monomorphic drop glue and swap.
-- spec: core.syntax.decls values.drop types.class.copy
def decls : Decls String LTy := { Examples.decls with
  sig := fun f _ => match f with
    | .fn "consume" | .fn "drop<Reader>" => some takesReader
    | .fn "swap<u32>" => some swapSig
    | _ => none
  fields := fun T => match T with
    | .named "Reader" [] [] [] => some [("n", u32)]
    | _ => none
  plain := fun T => T = unitTy ∨ Examples.decls.plain T
  droppable := fun T => T = readerTy
  dropImpl := fun T => match T with
    | .named "Reader" [] [] [] => true
    | _ => false }

-- spec: core.syntax.functions fn.contract.discharge
def signature (n : Nat) (needs : List (NeedsParam LTy)) : Sig :=
  { params := [("c", .val, .bool), ("r", .val, readerTy), ("xs", .mut, arrayTy n),
               ("i", .val, word), ("j", .val, word)]
    needs }

def invoke (f : String) (args : List (Arg String LTy)) (binds apart : List String)
    (rest : Body) (permissions : List String := []) : Body :=
  .var "tmp" unitTy (.assign (.loc "tmp") (.call { callee := .fn f } args (permissions.map LArg.term) binds apart)
    (.endE "tmp" rest))

def consume (f x : String) (rest : Body) (perms : List String := []) : Body :=
  invoke f [.val (.move (.loc x))] [] [] rest perms

def exchange (xs i j pi pj pd : String) (perms : List String := []) : Body :=
  invoke "swap<u32>" [.mut (.elem (.loc xs) (.copy (.loc i)) pi),
                      .mut (.elem (.loc xs) (.copy (.loc j)) pj)]
    ["ha", "hb"] [pd] (.ret (.const .unit) []) perms

-- spec: elab.table
def branch (condition : String) (yes no : Body) : Body :=
  .case (.copy (.loc condition)) "arm" [("true", none, yes), ("false", none, no)]

end Finish
end Reference.Shared
