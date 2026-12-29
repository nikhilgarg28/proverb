import Reference.FinishCore
import Reference.FinishFixtures

namespace Reference.Shared.Sample
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

-- A file verdict requires a derivation for every body, including helpers.
inductive File (e : Enabled) : List Input → Status → Prop
  | nil : File e [] none
  | cons {v rest : Status} : Pipeline logic search e p v → File e ps rest →
      File e (p :: ps) (v.or rest)

def Verdict (ps : List Input) (r : Status) := ∃ v, File allRules ps v ∧ v = r

macro "deriveFile" : tactic => `(tactic| (
  apply Exists.intro
  apply And.intro
  · repeat first | apply File.nil | (apply File.cons; solve | deriveSlice)
  · rfl))

structure Case where
  inputs : List Input
  status : Status
  checked : Verdict inputs status

macro "witness " name:ident " from " ps:term " expect " v:term : command =>
  `(def $name : Case := ⟨$ps, $v, by deriveFile⟩)

-- The three files on #1004 and the seven edits in the review.
witness original from fixture% "finish/ok.prvb"
    expect none
witness missingApart from fixture% "finish/missing.prvb"
    expect (some (.reject "elab.hole"))
witness afterMove from fixture% "finish/read.prvb"
    expect (some (.reject "values.open.join"))
witness symmetric from fixture% "finish/ok.prvb" replacing "i !== j" with "j !== i"
    expect none
witness reversed from fixture% "finish/ok.prvb" replacing "&mut xs[i], &mut xs[j]" with "&mut xs[j], &mut xs[i]"
    expect none
witness missingBound from fixture% "finish/ok.prvb" replacing "@(i < N), " with ""
    expect (some (.reject "elab.hole"))
witness ordered from fixture% "finish/ok.prvb" replacing "i !== j" with "i < j"
    expect (some (.gap "linear"))
witness otherwise from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with "if c {} else { consume(r); }"
    expect none
witness unconditional from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with ""
    expect none
witness beforeMove from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with "let n = r.n; if c { consume(r); }"
    expect none

-- Existing litmus files. An expected gap is distinct from a rejection.
witness tooWide from fixture% "../../litmus/core-semantics/integer-out-of-range.reject.prvb"
    expect (some (.reject "types.literal.range"))
witness boundaries from fixture% "../../litmus/core-semantics/typed-integer-boundaries.accept.prvb"
    expect none
witness plainRead from fixture% "../../litmus/core-semantics/plain-join-read.reject.prvb"
    expect (some (.reject "values.open.join"))
witness plainUnused from fixture% "../../litmus/core-semantics/plain-join-unused.accept.prvb"
    expect none
witness missingField from fixture% "../../litmus/core-semantics/incomplete-whole.reject.prvb"
    expect (some (.reject "types.struct.literal"))
witness aggregate from fixture% "../../litmus/core-semantics/complete-whole.accept.prvb"
    expect (some (.gap "aggregate packing"))
witness pointerWidth from fixture% "../../litmus/type-numeric/target-type-identity.reject.prvb"
    expect (some (.reject "types.primitive"))
witness nonTail from fixture% "../../litmus/type-numeric/statement-result.reject.prvb"
    expect (some (.reject "ops.statement.result"))
witness discardIf from fixture% "../../litmus/type-numeric/statement-result.accept.prvb"
    expect (some (.gap "discarded conditional result"))
witness ignored from fixture% "../../litmus/ops-statement/ignored-variable.reject.prvb"
    expect (some (.reject "ops.statement.value"))
witness laterBinding from fixture% "../../litmus/name-binding/let-later.reject.prvb"
    expect (some (.gap "binding resolution"))
witness minusZero from fixture% "../../litmus/type-numeric/unsigned-negation.reject.prvb"
    expect (some (.reject "ops.int.neg"))
witness shadow from fixture% "../../litmus/name-binding/nearest-value.accept.prvb"
    expect none
witness inferred from fixture% "../../litmus/types-primitive/number-fixed-by-use.accept.prvb"
    expect none
witness beforeAssign from fixture% "../../litmus/values-local/read-before-assigned.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness twice from fixture% "../../litmus/values-local/assigned-twice.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness assigned from fixture% "../../litmus/values-local/assigned-later.accept.prvb"
    expect (some (.gap "deferred initialization"))
witness arrayMove from fixture% "../../litmus/values-element/move-out-of-element.reject.prvb"
    expect (some (.reject "values.element.move"))
witness dropField from fixture% "../../litmus/values-open/drop-type-field-moved.reject.prvb"
    expect (some (.reject "values.open.owned"))
witness identity from fixture% "../../litmus/logic-facts/helper-identity-statement-proofs.accept.prvb"
    expect none

def corpus := [original, missingApart, afterMove, symmetric, reversed, missingBound,
  ordered, otherwise, unconditional, beforeMove, tooWide, boundaries,
  plainRead, plainUnused, missingField, aggregate, pointerWidth, nonTail,
  discardIf, ignored, laterBinding, minusZero, shadow, inferred,
  beforeAssign, twice, assigned, arrayMove, dropField, identity]

def decided := corpus.filter fun c => match c.status with
  | some (.gap _) => false
  | _ => true

def ids (cases : List Case) :=
  ((cases.flatMap Case.inputs).flatMap fun p => (duties p).map Duty.id).eraseDups

-- Try every ID against a file that actually got a verdict. The theorem
-- remove_one supplies existence and uniqueness for each affected body.
def knockout (tag : String) : Bool :=
  decided.any fun c => c.inputs.any fun p =>
    (missing allRules p).isNone && missing (withoutRule tag) p == some tag

#guard corpus.length == 30
#guard decided.length == 23
#guard (ids corpus).all knockout
#guard (ids corpus).length == 37
end Reference.Shared.Sample
