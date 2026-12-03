import Proverb.Litmus

namespace Proverb.MemberCertificateLitmus
open Litmus
abbrev LTerm := ProofKernel.Term
private def c (name : String) : LTerm := .constant name []
private def apps (f : LTerm) (args : List LTerm) : LTerm := args.foldl ProofKernel.Term.app f
private def predicate : LTerm := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1)
  (apps (.constant "Eq" [1]) [.bound 2,.bound 0,.bound 1])))
private def certificate : LTerm := .lam (.sort 1) (.lam (.bound 0)
  (apps (.constant "Eq.refl" [1]) [.bound 1,.bound 0]))
private def member : GenericFnDecl := {definition := {
  name := "identity",params := [{name := "x",mode := .val,ty := .param "Self"}],ret := .param "Self",
  typedPostcondition := some {models := [.param "Self"],condition := predicate,proof := certificate}}}
private def traitDecl : TraitDecl := {name := "Identity",members := [member]}
private def application (receiver : Ty) : TraitApplication := {name := "Identity",receiver}
private def implementation : ImplDecl := {
  name := "identity-u32",application := application u32,
  members := [{definition := Generics.substFn [("Self",u32)] [] {member.definition with body := some (.ret (mv "x") [])}}]}
private def forward : GenericFnDecl := {
  parameters := [{name := "T",discard := false}],bounds := [application (.param "T")]
  definition := {
    name := "forward",params := [{name := "x",mode := .val,ty := .param "T"}],ret := .param "T",
    typedPostcondition := some {
      models := [.param "T"],condition := predicate
      proof := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1)
        (.lam (apps (.constant "Eq" [1]) [.bound 2,.bound 0,.bound 1]) (.bound 0))))}
    body := some (blk [
      letv "result" (.param "T") (.instance (.member (application (.param "T")) "identity" [] []) [.val (mv "x")] [] []),
      .ret (mv "result") []])}}
private def program : Program := {
  traits := [traitDecl],impls := [implementation],genericFns := [forward]
  fns := [{name := "main",ret := u32,body := some (blk [
    letv "result" u32 (.instance (.function "forward" [u32] []) [.val (.nat 42)] [] []),
    .ret (mv "result") []])}]}
private def changed (f : FnDecl → FnDecl) : Program :=
  {program with impls := [{implementation with members := implementation.members.map fun m => {m with definition := f m.definition}}]}

private def genericMemberProgram : Program :=
  let declared : GenericFnDecl := {
    parameters := [{name := "B",discard := false}]
    definition := {member.definition with
      name := "keep",params := [{name := "x",mode := .val,ty := .param "B"}],ret := .param "B"
      typedPostcondition := member.definition.typedPostcondition.map fun p => {p with models := [.param "B"]}}}
  let app (receiver : Ty) : TraitApplication := {name := "Family",receiver,types := [Ty.int 64]}
  let supplied : GenericFnDecl := {
    parameters := [{name := "Renamed",discard := false}]
    definition := {Generics.substFn [("B",.param "Renamed")] [] declared.definition with
      params := [{name := "renamed",mode := .val,ty := .param "Renamed"}]
      body := some (.ret (mv "renamed") [])}}
  let caller : GenericFnDecl := {
    parameters := [{name := "T",discard := false},{name := "U",discard := false}]
    bounds := [app (.param "T")]
    definition := {Generics.substFn [("T",.param "U")] [] forward.definition with
      body := some (blk [
        letv "result" (.param "U") (.instance (.member (app (.param "T")) "keep" [.param "U"] []) [.val (mv "x")] [] []),
        .ret (mv "result") []])}}
  {traits := [{name := "Family",parameters := [{name := "A"}],members := [declared]}]
   impls := [{name := "family-bool",application := app Ty.bool,members := [supplied]}]
   genericFns := [caller]
   fns := [{name := "main",ret := u32,body := some (blk [
     letv "result" u32 (.instance (.function "forward" [Ty.bool,u32] []) [.val (.nat 42)] [] []),
     .ret (mv "result") []])}]}

private def privateCertificateProgram : Program :=
  let p := Generics.substFn [("Self",u32)] [] member.definition
  let post := {p.typedPostcondition.get! with
    proof := .lam (.sort 1) (.lam (c "Nat") (.lam (c "Nat")
      (apps (.constant "Eq.refl" [1]) [c "Nat",.bound 0])))
    proofArguments := some {models := [.param "T"],evidence := [{name := "Fact",receiver := .param "T"}]}}
  let app : TraitApplication := {name := "StaticIdentity",receiver := .apply "Wrap" [.param "T"] []}
  {genericStructs := [{parameters := [{name := "T"}],definition := {name := "Wrap",fields := [("value",.param "T")]}}]
   traits := [{name := "StaticIdentity",members := [{definition := p}]},
     {name := "Fact",logicalInterface := some (c "Nat")}]
   impls := [{name := "fact-u32",application := {name := "Fact",receiver := u32},logicalWitness := some (.nat "0")},
     {name := "wrap-identity",parameters := [{name := "T"}],bounds := [{name := "Fact",receiver := .param "T"}],application := app,
      members := [{definition := {p with typedPostcondition := some post,body := some (.ret (mv "x") [])}}]}]
   fns := [{name := "main",ret := u32,body := some (blk [
     letv "result" u32 (.instance (.member {app with receiver := .apply "Wrap" [u32] []} "identity" [] []) [.val (.nat 42)] [] []),
     .ret (mv "result") []])}]}

private def changePrivate (f : TypedPostcondition → TypedPostcondition) : Program :=
  let p := privateCertificateProgram
  {p with impls := p.impls.map fun i => {i with members := i.members.map fun m =>
    {m with definition := {m.definition with typedPostcondition := m.definition.typedPostcondition.map f}}}}

private def dependentPrivateProgram : Program :=
  let eq (model x : LTerm) := apps (.constant "Eq" [1]) [model,x,x]
  let family : LTerm := .lam (.sort 1) (apps (.constant "PSigma" [1,0]) [c "Bool",
    .lam (c "Bool") (.pi (.bound 1) (eq (.bound 2) (.bound 0)))])
  let natTail : LTerm := .lam (c "Bool") (.pi (c "Nat") (eq (c "Nat") (.bound 0)))
  let witness := apps (.constant "PSigma.mk" [1,0]) [c "Bool",natTail,c "Bool.true",
    .lam (c "Nat") (apps (.constant "Eq.refl" [1]) [c "Nat",.bound 0])]
  let bound (ty : Ty) : TraitApplication := {name := "Reflexive",receiver := ty}
  let declared : GenericFnDecl := {parameters := [{name := "B",discard := false}],definition := {
    name := "identity",params := [{name := "x",mode := .val,ty := .param "A"}],ret := .param "A",
    typedPostcondition := some {models := [.param "A"],condition := predicate,proof := c "True.intro"}}}
  let supplied := Generics.substFn [("A",.param "T")] [] declared.definition
  let proof : LTerm := .lam (.sort 1) (.lam (.sort 1) (.lam (.app family (.bound 1))
    (apps (.constant "PSigma.snd" [1,0]) [c "Bool",
      .lam (c "Bool") (.pi (.bound 3) (eq (.bound 4) (.bound 0))),.bound 0])))
  let post := {supplied.typedPostcondition.get! with
    proof := proof
    proofArguments := some {models := [.param "T",.param "B"],evidence := [bound (.param "T")]}}
  let application : TraitApplication := {name := "Keep",receiver := .apply "Wrap" [.param "T"] [],types := [.param "T"]}
  {genericStructs := [{parameters := [{name := "T"}],definition := {name := "Wrap",fields := [("value",.param "T")]}}]
   traits := [{name := "Reflexive",logicalModels := ["Self"],logicalInterface := some family},
     {name := "Keep",parameters := [{name := "A"}],members := [declared]}]
   impls := [{name := "reflexive-u32",application := bound u32,logicalWitness := some witness},
     {name := "wrap-keep",parameters := [{name := "T"}],bounds := [bound (.param "T")],application,
      members := [{declared with definition := {supplied with
        body := some (.ret (mv "x") [])
        typedPostcondition := some post}}]}]
   fns := [{name := "main",ret := u32,body := some (blk [
     letv "result" u32 (.instance (.member {application with receiver := .apply "Wrap" [u32] [],types := [u32]} "identity" [.bool] []) [.val (.nat 42)] [] []),
     .ret (mv "result") []])}]}

private def swapPrivateModels : Program :=
  let p := dependentPrivateProgram
  {p with impls := p.impls.map fun i => {i with members := i.members.map fun m =>
    {m with definition := {m.definition with typedPostcondition := m.definition.typedPostcondition.map fun post =>
      {post with proofArguments := post.proofArguments.map fun a => {a with models := a.models.reverse}}}}}}

def tests : List Test := [
  {name := "private generic certificate uses its model dependent bound",rule := "core.check.generic-logic",accept := true,
    prog := dependentPrivateProgram,run := some (.returned "42")},
  {name := "private generic certificate cannot swap implementation and member models",rule := "core.check.generic-logic",accept := false,
    prog := swapPrivateModels},
  {name := "private generic certificate retains the exact public trait predicate",rule := "core.check.generic-logic",accept := true,
    prog := privateCertificateProgram,run := some (.returned "42")},
  {name := "private generic certificate cannot omit its model argument",rule := "core.check.generic-logic",accept := false,
    prog := changePrivate fun p => {p with proofArguments := some {evidence := [{name := "Fact",receiver := .param "T"}]}}},
  {name := "private generic certificate cannot omit its bound argument",rule := "core.check.generic-logic",accept := false,
    prog := changePrivate fun p => {p with proofArguments := some {models := [.param "T"]}}},
  {name := "private generic certificate cannot invent an unavailable bound",rule := "core.check.generic-logic",accept := false,
    prog := changePrivate fun p => {p with proofArguments := some {models := [.param "T"],evidence := [{name := "Fact",receiver := .bool}]}}},
  {name := "private generic certificate cannot replace its public predicate",rule := "core.check.impl",accept := false,
    prog := changePrivate fun p => {p with
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (c "True")))
      proof := .lam (.sort 1) (.lam (c "Nat") (.lam (c "Nat") (c "True.intro")))}},
  {name := "private generic certificate must prove the actual body",rule := "core.check.generic-logic",accept := false,
    prog := changePrivate fun p => {p with proof := .lam (.sort 1) (.lam (c "Nat") (.lam (c "Nat") (c "True.intro")))}},
  {name := "member certificate binders retain Self trait and renamed method parameters",rule := "core.check.generic-logic",accept := true,
    prog := genericMemberProgram,run := some (.returned "42")},
  {name := "a required member has no body certificate to assume",rule := "core.check.generic-logic",accept := true,
    prog := {program with traits := [{traitDecl with members := [{member with definition := {member.definition with typedPostcondition := member.definition.typedPostcondition.map fun p => {p with proof := c "not-a-declared-proof"}}}]}]},run := some (.returned "42")},
  {name := "a generic trait member call supplies its checked typed guarantee",rule := "core.check.generic-logic",accept := true,
    prog := program,run := some (.returned "42")},
  {name := "a typed trait default proves its guarantee under abstract Self",rule := "core.check.default",accept := true,
    prog := {program with traits := [{traitDecl with members := [{member with definition := {member.definition with body := some (.ret (mv "x") [])}}]}],impls := [{implementation with members := []}]},run := some (.returned "42")},
  {name := "an implementation cannot omit its typed trait guarantee",rule := "core.check.impl",accept := false,
    prog := changed fun f => {f with typedPostcondition := none}},
  {name := "an implementation cannot replace its typed trait predicate",rule := "core.check.impl",accept := false,
    prog := changed fun f => {f with typedPostcondition := f.typedPostcondition.map fun p => {p with
      condition := .lam (.sort 1) (.lam (.bound 0) (.lam (.bound 1) (c "True"))),
      proof := .lam (.sort 1) (.lam (.bound 0) (c "True.intro"))}}},
  {name := "a member certificate is checked against its actual return",rule := "core.check.generic-logic",accept := false,
    prog := changed fun f => {f with body := some (.ret (.nat 41) [])}},
  {name := "an unused typed trait declaration must have a predicate type",rule := "core.check.generic-logic",accept := false,
    prog := {traits := [{traitDecl with members := [{member with definition := {member.definition with typedPostcondition := member.definition.typedPostcondition.map fun p => {p with condition := c "True.intro"}}}]}]}},
  {name := "an unused typed trait default cannot assert a forged certificate",rule := "core.check.default",accept := false,
    prog := {traits := [{traitDecl with members := [{member with definition := {member.definition with body := some (.ret (mv "x") []),typedPostcondition := member.definition.typedPostcondition.map fun p => {p with proof := c "True.intro"}}}]}]}},
  {name := "an unused implementation cannot forge its typed certificate",rule := "core.check.generic-logic",accept := false,
    prog := {changed (fun f => {f with typedPostcondition := f.typedPostcondition.map fun p => {p with proof := c "True.intro"}}) with genericFns := [],fns := []}}
]

/-- Vary the enclosing model telescope while retaining a selected generic
member call; planted mutations still require the correct declared predicate. -/
def generated (seed : Nat) : Program × Bool := Id.run do
  let some test := tests[seed % tests.length]? | return (program,true)
  if test.name.startsWith "private generic certificate" then
    return (test.prog,test.accept)
  if test.name == "member certificate binders retain Self trait and renamed method parameters" then
    return (test.prog,test.accept)
  let count := seed / tests.length % 4
  let unused := (List.range count).map fun i => TypeParameter.mk s!"Unused{i}" false true
  let functions := test.prog.genericFns.map fun f => {f with parameters := unused ++ f.parameters}
  let main : FnDecl := {name := "main",ret := u32,body := some (blk [
    letv "result" u32 (.instance (.function "forward" (List.replicate count Ty.bool ++ [u32]) []) [.val (.nat (seed % 128))] [] []),
    .ret (mv "result") []])}
  return ({test.prog with genericFns := functions,fns := if test.prog.fns.isEmpty then [] else [main]},test.accept)

def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected
end Proverb.MemberCertificateLitmus
