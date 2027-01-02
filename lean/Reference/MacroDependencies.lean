import Reference.Check

/-! Source-level audit of concrete calls from implementation templates.
Run after provisional publication, in the same world as the quoted methods.
This covers concrete dispatch and forwarding exact monomorphic dictionaries. -/
namespace Reference.MacroDependencies
open Reference.Types

structure Read where
  file : Nat
  caller : Nat
  site : Nat
  instanceId : Nat
  deriving BEq, Repr

structure Audit where
  helpers : Array (Nat × Nat) := #[]
  reads : Array Read := #[]

/-- Written overrides have their own dependencies. If an instance inherits
the member, follow the declaration's default body instead. -/
private def target (w : World) (inst : TraitInstance) (decl : FnSig) : Except String FnSig := do
  unless decl.traitOwner == some inst.application.key do throw "instance does not implement callee"
  unless supplies w inst decl.name do return decl
  let f := w.files[inst.file]!.src
  let some items := f.child inst.node "ItemList" | throw "missing implementation"
  let members := f.nodes items
  let some body := w.fns.find? fun s =>
    s.file == inst.file && members.contains s.node && s.name == decl.name
    | throw "missing written override"
  return body

/-- The same generic instance can be used with different dictionaries.
Keep the concrete receiver so Wrap<A> and Wrap<B> remain distinct. -/
private structure Witness where
  index : Nat
  receiver : Ty
  deriving BEq

private abbrev Bindings := Array (TraitApplication × Witness)

/-- A helper can construct a type containing the parameter of a
dictionary it received. Use only the exact parameter assignments in the
calling environment. Unbound parameters remain unsupported. -/
private def composite (t : Ty) : Bool :=
  !(t matches .param _) && !(parameterNames t).isEmpty

private def instantiate (env : Bindings) (t : Ty) : Except String Ty := do
  unless composite t do return t
  let mut args := Array.replicate ((parameterNames t).foldl max 0 + 1) Ty.error
  for i in parameterNames t do
    let some (_,met) := env.find? (fun (b,_) => b.receiver == .param i)
      | throw "missing helper receiver parameter"
    args := args.set! i met.receiver
  let result := t.subst args
  unless (parameterNames result).isEmpty && !unclearTy result do
    throw "unresolved helper receiver parameter"
  return result

private def select (w : World) (env : Bindings) (goal : TraitApplication) : Except String Witness := do
  if let some (_,met) := env.find? (·.1 == goal) then return met
  let mut receiver := goal.receiver
  if goal.arguments.isEmpty then
    for (bound,met) in env do
      if bound.receiver == goal.receiver && (supertraits w bound.key).contains goal.key then
        receiver := met.receiver
        break
  receiver ← instantiate env receiver
  unless (parameterNames receiver).isEmpty && !unclearTy receiver do
    throw "unresolved dictionary receiver"
  let #[j] := (Array.range w.instances.size).filter (fun i => Id.run do
    let inst := w.instances[i]!
    if inst.application.key != goal.key || inst.application.arguments != goal.arguments then return false
    if inst.generics.isEmpty then return inst.application.receiver == receiver
    unless goal.arguments.isEmpty do return false
    let some matched := matchTy inst.application.receiver receiver
      (Array.replicate inst.generics.size none) | return false
    return matched.all Option.isSome)
    | throw "expected a unique concrete dictionary"
  return ⟨j,receiver⟩

private def bindings (w : World) (env : Bindings) (caller : QuotedMethod)
    (site : Nat) (callee : FnSig) (selected : Option Witness) : Except String Bindings := do
  if callee.bounds.isEmpty then return #[]
  let some actual := caller.actuals[site]? | throw "missing helper type arguments"
  -- A call to a trait member carries Self, but the override is written
  -- in the parameters of its implementation. Recover those parameters
  -- before consulting its own bounds, e.g. Wrap<B> supplies B to T.
  let args ← match selected, callee.implementedTrait with
    | some met, some _ => do
      let inst := w.instances[met.index]!
      unless inst.application.arguments.isEmpty && actual.size > 0 &&
          inst.generics.size + (actual.size - 1) == callee.generics.size do
        throw "unsupported override parameters"
      -- Only destructure a selected receiver. A where predicate that
      -- constructs a larger receiver requires symbolic evidence.
      if callee.bounds.any (fun b => composite b.receiver) then throw "compound override requirement"
      let some matched := matchTy inst.application.receiver met.receiver
        (Array.replicate inst.generics.size none) | throw "incompatible override receiver"
      let some args := matched.mapM id | throw "unresolved override argument"
      -- Self is replaced by the implementation parameters. Method
      -- arguments remain in the calling helper's type environment.
      pure (args ++ actual.extract 1 actual.size)
    | _, _ => pure actual
  callee.bounds.mapM fun bound => do
    let goal := Founded.substApp args bound
    return (bound, ← select w env goal)

/-- The publication phase marks consumed bounds. Compute ownership
from each subject, since the template itself may live in another package.
Call sites belong to the caller's file, even through several helper hops. -/
def audit (w : World) (tb : Founded.Tables)
    (roots : Array QuotedMethod) : Except String Audit := do
  let mut result : Audit := {}
  let mut checkedBodies : Std.HashMap (Nat × Nat) QuotedMethod := {}
  -- Track sites that construct a composite receiver along this path.
  -- Repeated visits with identical witnesses still share the body.
  let mut seen : Array (Nat × Nat × Array Witness) := #[]
  let mut todo := roots.map (·, (#[] : Bindings), ([] : List (Nat × Nat)))
  while let some (caller,env,path) := todo.back? do
    todo := todo.pop
    let home := w.files[caller.file]!.pkg
    for (site,decl) in caller.calls do
      let mut callee := decl
      let mut selected := none
      if let some key := decl.traitOwner then
        let some args := caller.actuals[site]? | throw "missing trait call arguments"
        let some receiver := args[0]? | throw "missing trait receiver"
        let met ← match caller.selections[site]? with
          | some j => pure (Witness.mk j (← instantiate env receiver))
          | none => select w env { key, receiver }
        selected := some met
      if let some met := selected then
        let j := met.index
        let some inst := w.instances[j]? | throw "unknown selected instance"
        if inst.deriveSite.isSome then
          let .adt key _ := inst.application.receiver | throw "unknown generated receiver"
          let some subject := w.adts[key]? | throw "missing generated receiver"
          if w.files[subject.file]!.pkg == home then
            let read := Read.mk caller.file caller.node site j
            unless result.reads.contains read do
              result := { result with reads := result.reads.push read }
          continue
        callee ← target w inst decl
      if w.files[callee.file]!.pkg != home then continue
      let next ← bindings w env caller site callee selected
      let visit := (callee.file,callee.node,next.map Prod.snd)
      if seen.contains visit then continue
      let mut trail := path
      if !next.isEmpty && ((caller.actuals[site]?).getD #[]).any composite then
        -- Concrete instantiation is finite for forwarding and descent.
        -- A recursive constructor needs a symbolic witness graph.
        if path.contains (caller.file,site) then throw "recursive composite dictionary"
        trail := (caller.file,site) :: path
      seen := seen.push visit
      let key := (callee.file,callee.node)
      if let some existing := checkedBodies[key]? then
        todo := todo.push (existing,next,trail)
        continue
      let some body := checkFn w tb callee | throw "missing local helper body"
      let checked ← body
      unless checked.errors.isEmpty do throw s!"invalid helper {callee.name}: {repr checked.errors}"
      result := { result with helpers := result.helpers.push key }
      let method := QuotedMethod.mk callee.file callee.node checked.calls checked.selections checked.actuals
      checkedBodies := checkedBodies.insert key method
      todo := todo.push (method,next,trail)
  return result

end Reference.MacroDependencies
