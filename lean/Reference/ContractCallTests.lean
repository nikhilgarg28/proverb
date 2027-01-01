import Lean.Elab.Command
import Reference.ContractCall

namespace Reference.Shared.Contract.Tests
open Proverb.CoreSpec Sample

def u32 : CTy Term SortOf := .int 32 false false
def positive (x : Term) : SortOf := .lt (.numeral 0) x

-- fn keep(x: u32) -> (r: u32) needs(h: @(x > 0))
--     gives(eq: @(r === x), pos: @(r > 0)) { x }
def keep : FnSig Term SortOf :=
  { params := [("x",.val,u32)], ret := .owned u32, result := "r"
    needs := [⟨"h",positive (.var "x")⟩]
    gives := [("eq",.equal (.var "r") (.var "x")),("pos",positive (.var "r"))] }

def caller : FnSig Term SortOf :=
  { params := [("n",.val,u32)], ret := .owned u32
    needs := [⟨"p",positive (.var "n")⟩] }

def env : Decls Term SortOf :=
  {declarations logic {} with sig := fun f es => match f,es with
    | .fn "keep",[] => some keep
    | _,_ => none}

def start := entryState logic caller
def arg : Operand Term SortOf := .copy (.loc "n")
def p : Proof Term := .written (.var "p")

def testCall (input : Slots (Proof Term)) (out : Slots String := .named [("pos","known")])
    (a := arg) (s := search) :=
  call logic env (oracle {}) s start {} "c" "keep" [a] input out

def fails {α} (result : Outcome α) (reason : Stop) : Bool :=
  match result with
  | .error actual => decide (actual = reason)
  | .ok _ => false

-- Exercise the same contract through source selection, lowering and checkFn.
private def keepHeader : Header :=
  { params := [("x",.val,.int 32 false)], result := .int 32 false
    needs := [.positive "x"], needNames := [some "h"], resultName := "r"
    gives := [("eq",.same "r" "x"),("pos",.positive "r")] }

private def pipeline (needs : Slots (Option String)) (slot := "pos") (useProof := "known") :=
  let header : Header :=
    { params := [("n",.val,.int 32 false)], result := .int 32 false
      needs := [.positive "n"], needNames := [some "p"] }
  let call := Atom.passing "keep" [.val] [.localVar "n"]
    {needs, gives := .named [(slot,"known")]}
  checkedStatus ⟨{functions := [("keep",keepHeader)]},header,
    .bind "y" call (.statement (.prove (.positive "y") (some useProof)) (.ret (.localVar "y")))⟩

-- The caller may still use the old proposition after updating y, but
-- only a copy of the old value can use that proposition as evidence.
private def afterWrite (subject : String) :=
  let call := Atom.passing "keep" [.val] [.localVar "x"]
    {gives := .named [("pos","known")]}
  let finish := Tree.statement (.prove (.positive subject) (some "known")) (.ret (.localVar "old"))
  let body := Tree.bind "y" call
    (.bind "old" (.localVar "y") (.assign "y" (.num 0 32 false) finish)) true
  checkedStatus ⟨{functions := [("keep",keepHeader)]},{keepHeader with gives := []},body⟩

def check : Except String Unit := do
  unless (afterWrite "old").isNone do throw "old fact lost after write"
  let some (.reject "logic.prove") := afterWrite "y"
    | throw "fact for old capture applied after write"
  unless (checkedStatus ⟨{},keepHeader,.ret (.localVar "x")⟩).isNone do
    throw "failed to prove named return"
  let explicitReturn := fun (proofs : Slots (Option String)) =>
    checkedStatus ⟨{},keepHeader,.ret (.localVar "x") proofs⟩
  unless (explicitReturn (.named [("pos",some "h")])).isNone &&
      (explicitReturn (.positional [none,some "h"])).isNone do
    throw "failed to check supplied return evidence"
  let some (.reject "fn.contract.return") := explicitReturn (.positional [some "h",none])
    | throw "return evidence for the wrong slot silently replaced"
  let some (.reject "fn.contract.explicit") := explicitReturn (.positional [none])
    | throw "short positional return accepted"
  for args in [Slots.omitted,.positional [none],.positional [some "p"],
      .named [("h",some "p")],.named [("h",none)]] do
    unless (pipeline args).isNone do throw "call or postcondition failed Core checking"
  let some (.reject "fn.contract.discharge") := pipeline (.positional [some "n"])
    | throw "nonproof value used as evidence"
  let some (.reject "logic.prove") := pipeline .omitted "eq"
    | throw "wrong postcondition substituted"
  let some (.reject "logic.prove") := pipeline .omitted "pos" "absent"
    | throw "missing proof silently inferred"
  let body := Stmt.ret (.copy (.loc "x")) [.term (.reflexivity (.var "x")),.term (.var "h")]
  if let .error e := checkFn logic env (oracle {}) keep body then throw s!"callee: {e}"
  for input in [Slots.positional [p], .named [("h",p)], .positional [.hole], .omitted] do
    let .ok c := testCall input | throw "positive call rejected"
    let .call _ _ [.term (.var "p")] ["$post.c.0","known"] _ := c.code
      | throw "expected explicit p and ordered result bindings"
    unless c.after.logic.lookup "known" == some (positive c.result) &&
        c.after.logic.lookup "$post.c.0" == some (.equal c.result (.var "n")) do
      throw "postconditions must name the fresh result and original argument"
    let .ok (.var "known") := discharge (oracle {}) search c.after (positive c.result) .hole
      | throw "postcondition unavailable after call"
    let program := Stmt.var "y" u32 (.assign (.loc "y") c.code (.ret (.copy (.loc "y")) []))
    if let .error e := checkFn logic env (oracle {}) caller program then throw s!"caller: {e}"
  unless fails (testCall (.positional [])) (.rejected "fn.contract.explicit") &&
      fails (testCall (.named [("wrong",p)])) (.rejected "fn.contract.explicit.named") &&
      fails (testCall (.named [("h",p),("h",p)])) (.rejected "fn.contract.explicit.named") do
    throw "invalid input list accepted"
  unless fails (testCall .omitted (.positional ["a","a"])) (.rejected "core.check.call") &&
      fails (testCall .omitted (.named [("eq","n")])) (.rejected "core.check.call") do
    throw "nonfresh result binder"
  let .ok renamed := testCall .omitted (.named [("pos","a"),("eq","b")])
    | throw "reordered named results"
  unless renamed.after.logic.lookup "b" == some (.equal renamed.result (.var "n")) do
    throw "result order depends on spelling"
  -- A write replaces the current capture, not the entry assumption.
  let changed := start.setContent "n" (.whole (.value (.int 0 32 false false)))
  unless fails (call logic env (oracle {}) search changed {} "d" "keep" [arg]
      (.positional [p]) .omitted) (.rejected "fn.contract.discharge") do
    throw "accepted a stale proof"
  unless (discharge (oracle {}) search changed (positive (.var "n")) p).isOk do
    throw "lost a proof about the original capture"
  unless fails (testCall (.positional [.written (.var "bad")])) (.rejected "fn.contract.discharge") do
    throw "accepted unknown proof"
  let literal : Operand Term SortOf := .const (.int 4 32 false false)
  unless fails (testCall (.positional [p]) .omitted literal) (.rejected "fn.contract.discharge") do
    throw "written evidence silently replaced by compute"
  unless (testCall .omitted .omitted literal).isOk do throw "constant substitution"
  let unavailable := {search with fact := fun _ _ => none, compute := fun _ => none}
  unless fails (testCall .omitted .omitted literal unavailable) (.gap "logic.hole.linear") do
    throw "missing arithmetic procedure mistaken for a rejection"
  let bogus := {unavailable with linear := fun _ _ => some (.var "p")}
  unless fails (testCall .omitted .omitted literal bogus) (.gap "invalid proof candidate") do
    throw "trusted the procedure"
  let supplied := {unavailable with linear := fun _ _ => some (.boundProof 0 4)}
  unless (testCall .omitted .omitted literal supplied).isOk do throw "valid arithmetic term rejected"

run_cmd do
  if let .error e := check then throwError e

end Reference.Shared.Contract.Tests
