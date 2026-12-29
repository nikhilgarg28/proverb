import Lean
import Reference.Validity.Transform

/-! Elaborate a reviewable, typed view of an existing declaration. An
observation abstracts the named computation out of the theorem conclusion.
Applying the original theorem must establish the resulting postcondition.
All proof prerequisites stay in the generated telescope. Values quantified
only to describe possible outputs remain universal in the postcondition. -/
namespace Reference.TransformRegistry
open Lean Meta Elab Command Validity

-- plumbing: fail at the offending key if the registry shape changes
private def object (j : Json) : CoreM (Std.TreeMap.Raw String Json compare) :=
  match j with | .obj o => pure o | _ => throwError "expected a JSON object"

-- plumbing: preserve explicit and implicit arguments, including proof prerequisites
private def makeSite (info : ConstantInfo) (focus : String) (target : Name) (bridge : Option Name := none) : MetaM Unit := do
  let term := mkConst info.name (info.levelParams.map Level.param)
  let value ← forallTelescope info.type fun args statement => do
    let term := mkAppN term args
    if focus == "stage" then
      let term ← match bridge with
        | some conv => mkAppM conv #[term]
        | none => pure term
      let ty ← whnfR (← inferType term)
      unless ty.isAppOfArity ``Stage 3 do throwError "expected Stage, found {statement}"
      return ← withLocalDeclD `input ty.getAppArgs[0]! fun i => do
        mkLambdaFVars (args.push i) (← mkAppM ``Stage.task #[term, i])
    unless info matches .thmInfo _ do throwError "expected a scoped theorem"
    if focus == "evidence" then
      return ← mkLambdaFVars args (← mkAppM ``RuleTask.evidence #[term])
    let exactResult := focus.startsWith "decide "
    let verdict := focus.startsWith "verdict "
    let focus := if verdict then (focus.drop 8).toString else if exactResult then (focus.drop 7).toString else focus
    let statement ← zetaReduce statement
    let some value := statement.find? fun e =>
      !e.hasLooseBVars && e.isApp && e.getAppFn.constName?.any (fun n => (privateToUserName n).toString == focus)
      | throwError "no application of {focus} in the theorem conclusion"
    let read := mkLambda `site .default (mkConst ``Unit) value
    if verdict then
      let some (left, valid) := statement.iff? | throwError "a verdict needs a success iff"
      let some (_, lhs, ok) := left.eq? | throwError "expected a success equality"
      unless lhs == value && ok.isAppOfArity ``Except.ok 3 do throwError "expected the selected checker = .ok output"
      let output := ok.appArg!
      unless output.isFVar && args.contains output && !value.containsFVar output.fvarId! do
        throwError "a verdict must characterize every output on the same input"
      let inputs := args.filter (· != output)
      for arg in inputs do
        if (← inferType arg).containsFVar output.fvarId! then throwError "a premise depends on the guessed output"
      let predicate ← mkLambdaFVars #[output] valid
      let proof ← mkLambdaFVars #[output] term
      return ← mkLambdaFVars inputs (← mkAppM ``RuleTask.ofAcceptance #[read, predicate, proof])
    if exactResult then
      let some (_, lhs, rhs) := statement.eq? | throwError "a decision needs an exact outcome equality"
      unless lhs == value && (rhs.isAppOf ``Except.ok || rhs.isAppOf ``Except.error) do
        throwError "expected the selected decision on the left and a specified success or diagnostic on the right"
      return ← mkLambdaFVars args (← mkAppM ``RuleTask.exactResult #[read, rhs, term])
    let type ← inferType value
    if (← isProp type) || (← whnf type).isForall || (← whnf type).isSort then
      throwError "the selected computation must return data: {value}"
    -- A queried output is not an input to the operation. Keep the data
    -- needed by the computation and by its proof prerequisites, including
    -- their transitive type dependencies.
    let mut used := Lean.collectFVars (Lean.collectFVars {} type) value
    let mut inputs := #[]
    let mut queries := #[]
    for arg in args.reverse do
      let decl ← arg.fvarId!.getDecl
      if used.fvarSet.contains decl.fvarId || (← isProp decl.type) || decl.binderInfo.isInstImplicit then
        inputs := inputs.push arg
        used := Lean.collectFVars used decl.type
      else
        queries := queries.push arg
    let statement ← mkForallFVars queries.reverse statement
    let proof ← mkLambdaFVars queries.reverse term
    let body ← kabstract statement value
    unless body.hasLooseBVars do throwError "postcondition does not mention the output"
    let property := mkLambda `output .default type body
    Meta.check property
    mkLambdaFVars inputs.reverse (← mkAppM ``RuleTask.observe #[read, property, proof])
  let value ← instantiateMVars value
  let type ← inferType value
  addAndCompile (.defnDecl {
    name := target, levelParams := info.levelParams, type, value
    hints := .regular 1, safety := .safe })

/-- Bind an isolated model to the same rule interface. The optional adapter
preserves a legacy stage record's original validity and rejection judgments. -/
elab "bind_transform " target:ident " from " origin:ident " using " focus:str : command => liftTermElabM do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo origin)
  makeSite info focus.getString target.getId

elab "bind_stage " target:ident " from " origin:ident " via " adapter:ident : command => liftTermElabM do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo origin)
  makeSite info "stage" target.getId (some (← realizeGlobalConstNoOverloadWithInfo adapter))

/-- Generate a callable site for every reviewed entry. Enumerating the
stage types independently catches new stage definitions without a binding. -/
elab "register_transforms " entries:term " covering " clauses:term : command => do
  let parse (stx : Syntax) := liftTermElabM do
    let value ← Term.elabTermAndSynthesize stx (some (mkConst ``String))
    let .lit (.strVal text) := value | throwError "expected a literal file body"
    ofExcept <| Json.parse text
  let registry ← parse entries
  let ledger ← parse clauses
  liftTermElabM do
    let env ← getEnv
    let mut decls : Std.HashMap String ConstantInfo := {}
    let mut required : Std.HashSet String := {}
    for (_, entry) in ← object ledger do
      for part in ← ofExcept ((← ofExcept (entry.getObjVal? "parts")).getArr?) do
        for proof in ← ofExcept ((← ofExcept (part.getObjVal? "proofs")).getArr?) do
          required := required.insert (← ofExcept proof.getStr?)
    for (n, info) in env.constants do
      let user := privateToUserName n
      unless (`Reference.Validity).isPrefixOf user && !user.isInternal do continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx]!
      unless mod.getPrefix == `Reference.Validity do continue
      if [`Stage, `Traversal, `Transform].contains (.mkSimple mod.getString!) then continue
      let key := mod.getString! ++ "." ++ user.getString!
      if required.contains key then
        if info matches .thmInfo _ then decls := decls.insert key info
      else if info matches .defnInfo _ then
        -- A generated field projection only retrieves an input stage.
        -- Register the definitions that construct or compose stages.
        if env.isProjectionFn n then continue
        -- Use the same reducible result type as makeSite. A return type
        -- abbreviated by the module still requires a registered stage.
        if ← forallTelescope info.type fun _ t => do
            return (← whnfR t).isAppOfArity ``Stage 3 then
          required := required.insert key
          decls := decls.insert key info
    let mut covered : Std.HashSet String := {}
    let mut seen : Std.HashSet Name := {}
    for (_phase, modules) in ← object registry do
      for (mod, operations) in ← object modules do
        for (focus, names) in ← object operations do
          for item in ← ofExcept names.getArr? do
            let entry ← ofExcept item.getStr?
            let (site, name) ← match entry.splitOn "=" with
              | [name] => pure (name, name)
              | [site, name] => pure (site, name)
              | _ => throwError "invalid site binding {entry}"
            let key := mod ++ "." ++ name
            let target := `Reference.Transforms ++ (mod ++ "." ++ site).toName
            if seen.contains target then throwError "duplicate transformation {target}"
            let some info := decls[key]? | throwError "unknown scoped claim or stage {key}"
            try makeSite info focus target
            catch ex => throwError "transformation {key}: {ex.toMessageData}"
            seen := seen.insert target
            covered := covered.insert key
    for key in required do unless covered.contains key do throwError "missing transformation {key}"

end Reference.TransformRegistry
