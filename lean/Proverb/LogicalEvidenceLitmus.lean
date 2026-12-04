import Proverb.Litmus

namespace Proverb.LogicalEvidenceLitmus
open Litmus
abbrev LTerm := ProofKernel.Term
private def c (n : String) : LTerm := .constant n []
private def app := ProofKernel.Term.app
private def apps (f : LTerm) (args : List LTerm) : LTerm := args.foldl app f
private def relation (a : Nat) : LTerm := .pi (.bound a) (.pi (.bound (a+1)) (.sort 0))
private def law (a : Nat) : LTerm :=
  .lam (relation a) (.pi (.bound (a+1)) (apps (.bound 1) [.bound 0,.bound 0]))
private def family : LTerm :=
  .lam (.sort 1) (apps (.constant "PSigma" [1,0]) [relation 0,law 0])
private def member (second : Bool) (a : Nat) (w : LTerm) : LTerm :=
  apps (.constant (if second then "PSigma.snd" else "PSigma.fst") [1,0]) [relation a,law a,w]
private def condition : LTerm :=
  .lam (.sort 1) (.lam (app family (.bound 0))
    (.lam (.bound 1) (.lam (.bound 2) (apps (member false 3 (.bound 2)) [.bound 1,.bound 0]))))
private def proof : LTerm :=
  .lam (.sort 1) (.lam (app family (.bound 0))
    (.lam (.bound 1) (app (member true 2 (.bound 1)) (.bound 0))))
private def application (receiver : Ty) : TraitApplication := {name := "Relation",receiver}
private def generic : GenericFnDecl := {
  parameters := [{name := "T"}]
  bounds := [application (.param "T")]
  definition := {
    name := "reflexive"
    params := [{name := "x",mode := .val,ty := .param "T"}]
    ret := .param "T"
    typedPostcondition := some {
      models := [.param "T"]
      evidence := [application (.param "T")]
      condition := condition
      proof := proof }
    body := some (.ret (mv "x") []) } }
private def equalityWitness : LTerm :=
  let rel : LTerm := .pi (c "Nat") (.pi (c "Nat") (.sort 0))
  let law : LTerm := .lam rel (.pi (c "Nat") (apps (.bound 1) [.bound 0,.bound 0]))
  let op : LTerm := .lam (c "Nat") (.lam (c "Nat") (apps (.constant "Eq" [1]) [c "Nat",.bound 1,.bound 0]))
  let proof : LTerm := .lam (c "Nat") (apps (.constant "Eq.refl" [1]) [c "Nat",.bound 0])
  apps (.constant "PSigma.mk" [1,0]) [rel,law,op,proof]
private def program : Program := {
  traits := [{name := "Relation",logicalModels := ["Self"],logicalInterface := some family}]
  impls := [{name := "relation-u32",application := application u32,logicalWitness := some equalityWitness}]
  genericFns := [generic]
  fns := [{name := "main",ret := u32,body := some (blk [
    letv "result" u32 (.instance (.function "reflexive" [u32] []) [.val (.nat 42)] [] []),
    .ret (mv "result") []])}]}

private def forwardProof : LTerm :=
  let premise := apps (member false 3 (.bound 2)) [.bound 1,.bound 0]
  .lam (.sort 1) (.lam (app family (.bound 0)) (.lam (.bound 1) (.lam (.bound 2) (.lam premise (.bound 0)))))
private def forwarding : GenericFnDecl := {
  generic with definition := {
    generic.definition with
    name := "forward"
    typedPostcondition := generic.definition.typedPostcondition.map fun p => {p with proof := forwardProof}
    body := some (blk [
      letv "result" (.param "T") (.instance (.function "reflexive" [.param "T"] []) [.val (mv "x")] [] []),
      .ret (mv "result") []])}}

private def concreteBound (forged : Bool) : GenericFnDecl :=
  let bareRefl : LTerm := .lam (.sort 1) (.lam (app family (.bound 0))
    (.lam (.bound 1) (apps (.constant "Eq.refl" [1]) [.bound 2,.bound 0])))
  {generic with
    bounds := [application u32]
    definition := {generic.definition with
      params := [{name := "x",mode := .val,ty := u32}]
      ret := u32
      typedPostcondition := some {models := [u32],evidence := [application u32],condition := condition,proof := if forged then bareRefl else proof}}}
private def twoWitnesses (wrong : Bool) : GenericFnDecl :=
  let predicate : LTerm := .lam (.sort 1) (.lam (app family (.bound 0))
    (.lam (app family (.bound 1)) (.lam (.bound 2) (.lam (.bound 3)
      (apps (member false 4 (.bound 3)) [.bound 1,.bound 0])))))
  let certificate : LTerm := .lam (.sort 1) (.lam (app family (.bound 0))
    (.lam (app family (.bound 1)) (.lam (.bound 2)
      (app (member true 3 (.bound (if wrong then 1 else 2))) (.bound 0)))))
  {generic with
    bounds := [application u32,application (.int 64)]
    definition := {generic.definition with
      params := [{name := "x",mode := .val,ty := u32}]
      ret := u32
      typedPostcondition := some {models := [u32],evidence := [application u32,application (.int 64)],condition := predicate,proof := certificate}}}
private def branchForward : GenericFnDecl :=
  let predicate : LTerm := .lam (.sort 1) (.lam (app family (.bound 0)) (.lam (.bound 1)
    (.lam (c "Bool") (.lam (.bound 3) (apps (member false 4 (.bound 3)) [.bound 2,.bound 0])))))
  let branch (truth : Bool) (lambda : Bool) : LTerm :=
    let binder := if lambda then ProofKernel.Term.lam else ProofKernel.Term.pi
    let premise := apps (.constant "Eq" [1]) [c "Bool",.bound 0,c (if truth then "Bool.true" else "Bool.false")]
    let guarantee := apps (member false 5 (.bound 4)) [.bound 3,.bound 0]
    let result := if lambda then ProofKernel.Term.bound 0 else apps (member false 6 (.bound 5)) [.bound 4,.bound 1]
    binder premise (binder (.bound 4) (binder guarantee result))
  let certificate : LTerm := .lam (.sort 1) (.lam (app family (.bound 0)) (.lam (.bound 1)
    (.lam (c "Bool") (apps (c "And.intro") [branch true false,branch false false,branch true true,branch false true]))))
  {generic with definition := {generic.definition with
    name := "branch"
    params := generic.definition.params ++ [{name := "b",mode := .val,ty := .bool}]
    typedPostcondition := some {models := [.param "T"],evidence := [application (.param "T")],condition := predicate,proof := certificate}
    body := some (blk [
      .caseE (.copy (.loc "b")) (.cons "true" [] .skip (.cons "false" [] .skip .nil)),
      letv "result" (.param "T") (.instance (.function "reflexive" [.param "T"] []) [.val (mv "x")] [] []),
      .ret (mv "result") []])}}

def tests : List Test := [
  {name := "a concrete-looking logical bound stays abstract in a generic body",rule := "core.check.generic-logic",accept := true,
    prog := {program with genericFns := [concreteBound false]},run := some (.returned "42")},
  {name := "a concrete implementation cannot replace abstract declared evidence",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [concreteBound true]}},
  {name := "two logical witnesses with the same Nat model retain separate binders",rule := "core.check.generic-logic",accept := true,
    prog := {program with genericFns := [twoWitnesses false],impls := program.impls ++ [{name := "relation-u64",application := application (.int 64),logicalWitness := some equalityWitness}]},run := some (.returned "42")},
  {name := "a certificate cannot exchange two declared logical witnesses",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [twoWitnesses true],fns := []}},
  {name := "a typed call after a branch retains its logical evidence binder",rule := "core.check.call",accept := true,
    prog := {program with genericFns := [generic,branchForward],fns := [{name := "main",ret := u32,body := some (blk [
      letv "result" u32 (.instance (.function "branch" [u32] []) [.val (.nat 42),.val (.bool true)] [] []),.ret (mv "result") []])}]},run := some (.returned "42")},

  {name := "a generic call uses its actual logical witness and callee guarantee",rule := "core.check.call",accept := true,
    prog := {program with genericFns := [generic,forwarding],fns := [{name := "main",ret := u32,body := some (blk [
      letv "result" u32 (.instance (.function "forward" [u32] []) [.val (.nat 42)] [] []),.ret (mv "result") []])}]},run := some (.returned "42")},

  {name := "a generic runtime certificate uses its declared logical trait law",rule := "core.check.generic-logic",accept := true,
    prog := program,run := some (.returned "42")},
  {name := "a runtime certificate cannot invent a logical trait bound",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [{generic with bounds := []}],fns := []}},
  {name := "a runtime certificate cannot replace its declared logical witness",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [{generic with definition := {generic.definition with typedPostcondition := generic.definition.typedPostcondition.map fun p =>
      {p with evidence := [{name := "Other",receiver := .param "T"}]}}}],fns := []}},
  {name := "a runtime certificate cannot omit a required logical witness argument",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [{generic with definition := {generic.definition with typedPostcondition := generic.definition.typedPostcondition.map fun p =>
      {p with evidence := []}}}],fns := []}},
  {name := "a generic runtime certificate must prove its relation guarantee",rule := "core.check.generic-logic",accept := false,
    prog := {program with genericFns := [{generic with definition := {generic.definition with typedPostcondition := generic.definition.typedPostcondition.map fun p =>
      {p with proof := .constant "True.intro" []}}}],fns := []}},
  {name := "a concrete runtime certificate selects a checked logical witness",rule := "core.check.instance",accept := true,
    prog := {program with genericFns := [],fns := [Generics.substFn [("T",u32)] [] generic.definition,
      {name := "main",ret := u32,body := some (blk [letv "result" u32 (.call "reflexive" [.val (.nat 42)] [] []),.ret (mv "result") []])}]},run := some (.returned "42")},
  {name := "a concrete runtime certificate cannot use an absent implementation",rule := "core.check.instance",accept := false,
    prog := {program with genericFns := [],impls := [],fns := [Generics.substFn [("T",u32)] [] generic.definition]}}
]
def generated (seed : Nat) : Program × Bool := Id.run do
  let mode := seed % 8
  let count := seed / 8 % 4
  let unused := (List.range count).map fun i => TypeParameter.mk s!"Unused{i}" false true
  let mut g := {generic with parameters := unused ++ generic.parameters}
  if mode == 1 then g := {g with bounds := []}
  let post := g.definition.typedPostcondition.get!
  let post := match mode with
    | 2 => {post with evidence := [{name := "Unknown",receiver := .param "T"}]}
    | 3 => {post with proof := c "True.intro"}
    | 5 => {post with evidence := []}
    | 6 => {post with models := [.bool]}
    | _ => post
  g := {g with definition := {g.definition with typedPostcondition := some post}}
  let d := program.impls.head!
  let d := if mode == 4 then {d with logicalWitness := some (c "True.intro")} else d
  let typeArgs := unused.map (fun _ => Ty.bool) ++ [u32]
  let main : FnDecl := {name := "main",ret := u32,body := some (blk [
    letv "result" u32 (.instance (.function "reflexive" typeArgs []) [.val (.nat 42)] [] []),.ret (mv "result") []])}
  return ({program with genericFns := [g],impls := [d],fns := [main]},mode == 0 || mode == 7)

def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,accept) := generated seed
    (checkProgram p (some env)).isOk == accept

end Proverb.LogicalEvidenceLitmus
