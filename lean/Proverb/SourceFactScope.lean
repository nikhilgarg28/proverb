import Proverb.Check

/-! Optional lexical fact policy for the existing arithmetic checker.

`Code` is frontend metadata, not core syntax. Its erasure must match the exact
body being checked. Only `scope` denotes a source block: generated sequences,
branches and loops do not invent lexical scopes. Ordinary core admission is
unchanged and is run separately. This layer delegates every ownership and
permission operation to the existing checker with the currently visible facts.

This is not a source-map preservation theorem. Missing or misplaced source
scope annotations cannot be recovered from erased core; their producer must
validate source coverage. Typed exported/kept proof values are a separate API.
-/
namespace Proverb.SourceFactScope

mutual
inductive Code where
  | leaf (statement : Stmt)
  | seq (left right : Code)
  | caseE (operand : Operand) (arms : Cases)
  | casePlace (mode : CaseAccess) (place : Place) (arms : Cases)
  | loop (label : String) (body : Code)
  | scope (id : Nat) (body : Code)
  /-- Diagnostic provenance only; it does not introduce a source scope. -/
  | located (id : Nat) (body : Code)
  /-- The existing ordinary assertion lowering, distinguished from a source
  control guard. Its checked fact has the lifetime of a call guarantee. -/
  | assertion (operand : Operand)
inductive Cases where
  | nil
  | cons (variant : String) (binds : List String) (body : Code) (rest : Cases)
end

mutual
def Code.erase : Code → Stmt
  | .leaf s => s
  | .seq a b => .seq a.erase b.erase
  | .caseE o arms => .caseE o arms.erase
  | .casePlace m p arms => .casePlace m p arms.erase
  | .loop label body => .loop label body.erase
  | .scope _ body | .located _ body => body.erase
  | .assertion o => .caseE o (.cons "true" [] .skip (.cons "false" [] .abort .nil))
def Cases.erase : Cases → Arms
  | .nil => .nil
  | .cons v bs body rest => .cons v bs body.erase rest.erase
end

private def sameRVal : RVal → RVal → Bool
  | .use a, .use b => a == b
  | .prim op a b, .prim op' a' b' => op == op' && a == a' && b == b'
  | .call f a l b, .call f' a' l' b' => f == f' && a == a' && l == l' && b == b'
  | .instance t a l b, .instance t' a' l' b' => t == t' && a == a' && l == l' && b == b'
  | .construct t fs, .construct t' fs' => t == t' && fs == fs'
  | .variant t v xs, .variant t' v' xs' => t == t' && v == v' && xs == xs'
  | .struct n fs, .struct n' fs' => n == n' && fs == fs'
  | .enum n v xs, .enum n' v' xs' => n == n' && v == v' && xs == xs'
  | .array xs, .array ys => xs == ys
  | .len p, .len q => p == q
  | .callPtr o xs, .callPtr o' xs' => o == o' && xs == xs'
  | _, _ => false

private def sameLeaf : Stmt → Stmt → Bool
  | .eliminateFalse, .eliminateFalse | .skip, .skip | .abort, .abort => true
  | .var x t, .var y u => x == y && t == u
  | .assign p r, .assign q s => p == q && sameRVal r s
  | .step f xs bs, .step g ys cs => f == g && xs == ys && bs == cs
  | .take k p, .take l q | .put p k, .put q l => k == l && p == q
  | .unpack x, .unpack y | .destruct x, .destruct y | .pack x, .pack y
  | .brk x, .brk y | .cont x, .cont y | .end_ x, .end_ y
  | .release x, .release y => x == y
  | .ret o xs, .ret p ys => o == p && xs == ys
  | .drop p, .drop q => p == q
  | .let_ x p, .let_ y q => x == y && p == q
  | .hold x m p, .hold y n q => x == y && m == n && p == q
  | .holdCall x f as ls bs, .holdCall y g as' ls' bs' =>
      x == y && f == g && as == as' && ls == ls' && bs == bs'
  | .holdCallInstance x f as ls bs, .holdCallInstance y g as' ls' bs' =>
      x == y && f == g && as == as' && ls == ls' && bs == bs'
  | .enterInstance v f e x bs, .enterInstance w g h y cs =>
      v == w && f == g && e == h && x == y && bs == cs
  | .enter v f x bs, .enter w g y cs => v == w && f == g && x == y && bs == cs
  | _, _ => false

mutual
/-- Exact syntactic erasure comparison; no semantic equivalence or body
normalization can conceal a different statement or a hidden nested branch. -/
def Code.agrees : Code → Stmt → Bool
  | .scope _ body, s | .located _ body, s => body.agrees s
  | .leaf a, b => sameLeaf a b
  | .seq a b, .seq x y => a.agrees x && b.agrees y
  | .caseE o arms, .caseE p bs => o == p && arms.agrees bs
  | .casePlace m p arms, .casePlace n q bs => m == n && p == q && arms.agrees bs
  | .loop l body, .loop k b => l == k && body.agrees b
  | .assertion o, .caseE p (.cons "true" [] .skip (.cons "false" [] .abort .nil)) => o == p
  | _, _ => false
def Cases.agrees : Cases → Arms → Bool
  | .nil, .nil => true
  | .cons v bs body rest, .cons w cs b rs => v == w && bs == cs && body.agrees b && rest.agrees rs
  | _, _ => false
end

mutual
private def validate (active : List Nat) : Code → Chk Unit
  | .leaf (.seq ..) | .leaf (.caseE ..) | .leaf (.casePlace ..) | .leaf (.loop ..) =>
      err "source fact scope: a leaf hides nested control"
  | .leaf _ | .assertion _ => pure ()
  | .seq a b => do validate active a; validate active b
  | .caseE _ arms | .casePlace _ _ arms => validateCases active arms
  | .loop _ body => validate active body
  | .located _ body => validate active body
  | .scope id body => do
      if id == 0 || active.contains id then err "source fact scope: duplicate active scope"
      validate (id :: active) body
private def validateCases (active : List Nat) : Cases → Chk Unit
  | .nil => pure ()
  | .cons _ _ body rest => do validate active body; validateCases active rest
end

mutual
private def hasProof : Code → Bool
  | .leaf (.let_ ..) => true
  | .seq a b => hasProof a || hasProof b
  | .caseE _ arms | .casePlace _ _ arms => casesHaveProof arms
  | .loop _ body | .scope _ body | .located _ body => hasProof body
  | _ => false
private def casesHaveProof : Cases → Bool
  | .nil => false
  | .cons _ _ body rest => hasProof body || casesHaveProof rest
end

mutual
private def rootBody (code : Code) : Bool :=
  match code with
  | .scope .. | .located .. | .leaf (.let_ ..) => false
  | .seq a b => rootBody a && rootBody b
  | .caseE _ arms | .casePlace _ _ arms => rootCases arms
  | .loop _ body => rootBody body
  | _ => true
private def rootCases : Cases → Bool
  | .nil => true
  | .cons _ _ body rest => rootBody body && rootCases rest
end

/-- After exact overlay validation, a sole enclosing scope cannot retire a fact
before any obligation. Explicit proofs remain ineligible because the optional
checker also rejects unreachable proof suffixes. Diagnostic wrappers remain
ineligible to preserve their reporting provenance. The model's sequence syntax
has no singleton-block shell to unwrap. This is an eligibility predicate, not a
proof of equivalence or a replacement for metadata/ordinary core validation. -/
def Code.rootScopeIsRedundant : Code → Bool
  | .scope _ body => rootBody body
  | _ => false

inductive Origin where
  | ambient
  | flow
  | anonymous (scope : Nat)
  deriving BEq, Repr, Inhabited

structure Fact where
  term : Term
  origin : Origin
  deriving BEq, Repr, Inhabited

structure State where
  core : Sym
  /-- Newest first; scope zero is permanent. -/
  scopes : List Nat := [0]
  facts : List Fact := []
  deriving Inhabited

structure Journal where
  fresh : Nat := 0
  breaks : List (String × State) := []
  continues : List (String × State) := []
  deriving Inhabited

private def State.withFacts (state : State) (facts : List Fact) : State :=
  {state with facts,core := {state.core with facts := facts.map (·.term)}}

private def State.leave (state : State) (scope : Nat) : Chk State := do
  unless state.scopes.head? == some scope && scope != 0 do
    err "source fact scope: exit is not the active lexical scope"
  let facts := state.facts.filter fun fact => fact.origin != .anonymous scope
  return ({state with scopes := state.scopes.drop 1}).withFacts facts

private def leaveJournal (scope : Nat) (journal : Journal) : Chk Journal := do
  let clean := fun (label,state) => do
    let state ← if state.scopes.contains scope then state.leave scope else pure state
    pure (label,state)
  return {journal with
    breaks := ← journal.breaks.mapM clean
    continues := ← journal.continues.mapM clean}

private def leafOrigin (scope : Nat) : Stmt → Origin
  | .assign _ (.call ..) | .assign _ (.instance ..) | .step .. | .let_ ..
  | .holdCall .. | .holdCallInstance .. | .release .. | .enter .. => .anonymous scope
  | _ => .ambient

/-- Leaf checking may only append facts. Existing facts retain their original
provenance even when the leaf proves the same proposition again. -/
private def update (before : State) (after : Sym) (origin : Origin) : Chk State := do
  unless before.core.facts == before.facts.map (·.term) do
    err "source fact scope: inconsistent fact journal"
  unless after.facts.take before.core.facts.length == before.core.facts do
    err "source fact scope: a leaf changed existing fact identities"
  let added := (after.facts.drop before.core.facts.length).map fun term => ({term,origin} : Fact)
  return {before with core := after,facts := before.facts ++ added}

private def lifetime (scopes : List Nat) : Origin → Nat
  | .ambient | .flow => 0
  | .anonymous owner => (scopes.reverse.idxOf owner) + 1

private def bestOrigin (state : State) (term : Term) : Chk Origin := do
  let some first := (state.facts.filter (·.term == term)).head? |
    err "source fact scope: join lost fact provenance"
  return (state.facts.filter (·.term == term)).foldl (fun best fact =>
    if lifetime state.scopes fact.origin < lifetime state.scopes best then fact.origin else best) first.origin

private def join (env : Env) (what : String) (left right : State) (a : Journal) : Chk (State × Journal) := do
  unless left.scopes == right.scopes do err "source fact scope: branches have different lexical scopes"
  let (core,aux) ← joinSym env what left.core right.core {fresh := a.fresh}
  let facts ← core.facts.mapM fun term => do
    let l ← bestOrigin left term
    let r ← bestOrigin right term
    -- A common fact cannot outlive either incoming proof of it.
    let origin := if lifetime left.scopes l < lifetime left.scopes r then r else l
    return ({term,origin} : Fact)
  return ({left with core,facts},{a with fresh := aux.fresh})

private def joinAll (env : Env) (what : String) (states : List State) (a : Journal) : Chk (Option State × Journal) := do
  let some first := states.head? | return (none,a)
  let (state,a) ← states.drop 1 |>.foldlM (fun (left,a) right => join env what left right a) (first,a)
  return (some state,a)

private def leaf (env : Env) (heads : List (String × Sym)) (statement : Stmt)
    (state : State) (a : Journal) (origin : Origin) : Chk (Option State × Journal) := do
  let (result,aux) ← checkStmt env heads statement state.core {fresh := a.fresh}
  unless aux.breaks.isEmpty && aux.conts.isEmpty do
    err "source fact scope: a leaf hid a control transfer"
  let result ← result.mapM fun core => update state core origin
  return (result,{a with fresh := aux.fresh})

mutual
private def run (env : Env) (heads : List (String × Sym)) :
    Code → State → Journal → Chk (Option State × Journal)
  | .located id body, s, a =>
      (run env heads body s a).mapError (fun why => s!"source site {id}: {why}")
  | .scope id body, s, a => do
      let (result,a) ← run env heads body {s with scopes := id :: s.scopes} a
      let result ← result.mapM (·.leave id)
      return (result,← leaveJournal id a)
  | .seq left right, s, a => do
      let (result,a) ← run env heads left s a
      match result with
      | some s => run env heads right s a
      | none =>
          if hasProof right then err "source fact scope: an unreachable proof was not checked"
          else pure (none,a)
  | .caseE operand arms, s, a => do
      let (value,ty,core) ← evalOp env s.core operand
      let s := {s with core}
      let (outs,a) ← match ty with
        | .bool => do
            let names := armNames arms.erase
            unless names.length == 2 && names.contains "true" && names.contains "false" do
              err "case on a bool has exactly the arms true and false, with no names bound"
            boolArms env heads value arms s a
        | _ => do
            let some decl := Generics.enumInfo env.prog ty | err "case on a value that is not an enum or a bool"
            enumArms env heads decl none arms s a
      joinAll env "case" outs a
  | .casePlace mode place arms, s, a => do
      let decl ← borrowedCaseDecl env s.core mode.inspection place
      let (outs,a) ← enumArms env heads decl (some (mode,place)) arms s a
      joinAll env "case" outs a
  | .loop label body, s, a => do
      let (r1,a1) ← run env ((label,s.core) :: heads) body s {a with continues := []}
      let backs1 := (a1.continues.filter (·.1 == label)).map (·.2) ++ r1.toList
      let changing := (backs1.map fun b => varying s.core b.core).flatten
      let (g,aux) := freshenLocals changing s.core.G {fresh := a.fresh}
      let (ps,aux) := s.core.P.foldl (fun (out,aux) (key,value) =>
        if backs1.any (fun b => b.core.P.lookup key != some value) then
          let (fresh,aux) := freshT aux
          (out ++ [(key,fresh)],aux)
        else (out ++ [(key,value)],aux)) (([] : List (String × Term)),aux)
      let entry := {s with core := {s.core with G := g,P := ps}}
      let (r2,a2) ← run env ((label,entry.core) :: heads) body entry {a with fresh := aux.fresh,continues := []}
      let backs2 := (a2.continues.filter (·.1 == label)).map (·.2) ++ r2.toList
      for back in backs2 do
        unless entry.core.shapeEq back.core do
          err s!"loop {label}: an iteration leaves places, permissions or holds in a different state"
        unless (varying entry.core back.core).all changing.contains do
          err s!"loop {label}: the state does not settle (limit of this model)"
        unless entry.scopes == back.scopes do err "source fact scope: continue did not unwind its source scopes"
      let outs := (a2.breaks.filter (·.1 == label)).map (·.2)
      let a3 := {a2 with
        breaks := a2.breaks.filter (·.1 != label) ++ a.breaks.filter (·.1 == label)
        continues := a2.continues.filter (·.1 != label) ++ a.continues}
      joinAll env s!"loop {label}" outs a3
  | .leaf (.brk label), s, a =>
      if (heads.lookup label).isNone then err s!"break {label}: no such loop"
      else pure (none,{a with breaks := (label,s) :: a.breaks})
  | .leaf (.cont label), s, a =>
      if (heads.lookup label).isNone then err s!"continue {label}: no such loop"
      else pure (none,{a with continues := (label,s) :: a.continues})
  | .leaf statement, s, a => leaf env heads statement s a (leafOrigin (s.scopes.headD 0) statement)
  | .assertion operand, s, a => leaf env heads (Code.assertion operand).erase s a (.anonymous (s.scopes.headD 0))

private def boolArms (env : Env) (heads : List (String × Sym)) (condition : Term) :
    Cases → State → Journal → Chk (List State × Journal)
  | .nil, _, a => pure ([],a)
  | .cons variant _ body rest, s, a => do
      let term := if variant == "true" then condition else condition.not_
      let guarded := s.withFacts (s.facts ++ [{term,origin := .flow}])
      let (result,a) ← run env heads body guarded a
      let (others,a) ← boolArms env heads condition rest s a
      return (result.toList ++ others,a)

/-- Core admission has already checked exact variant coverage before the overlay runs. -/
private def enumArms (env : Env) (heads : List (String × Sym)) (decl : EnumDecl) (subject : Option (CaseAccess × Place)) :
    Cases → State → Journal → Chk (List State × Journal)
  | .nil, _, a => pure ([],a)
  | .cons variant binds body rest, s, a => do
      let some types := decl.variants.lookup variant | err s!"{decl.name} has no variant {variant}"
      let selected ← enumArmState env s.core subject variant binds types
      let (core,aux) := (binds.zip types).foldl (fun (core,aux) (name,ty) =>
        let (value,aux) := freshT aux
        ({core with G := core.G ++ [(name,ty,.flat (.whole value))]},aux)) (selected,({fresh := a.fresh} : Aux))
      let (result,a) ← run env heads body {s with core} {a with fresh := aux.fresh}
      let (others,a) ← enumArms env heads decl subject rest s a
      return (result.toList ++ others,a)
end

/-- Renumbering a diagnostic site preserves every successful state and journal. -/
private theorem located_ok_iff (env : Env) (heads : List (String × Sym))
    (body : Code) (state : State) (journal : Journal) (first second : Nat)
    (result : Option State × Journal) :
    run env heads (.located first body) state journal = .ok result ↔
    run env heads (.located second body) state journal = .ok result := by
  simp only [run]
  cases run env heads body state journal <;> simp [Except.mapError]

/-- Optional function-level source restriction. Ordinary core validation remains
independent; the metadata supplies neither initial facts nor permissions. -/
def checkFn (program : Program) (function : FnDecl) (code : Code)
    (genericScope : Generics.Scope := {}) : Chk Unit := do
  unless function.typedPostcondition.isNone do
    err "source fact scope: typed certificates use the typed source-control API"
  validate [0] code
  let some body := function.body | err "source fact scope: a body is required"
  unless code.agrees body do err "source fact scope: metadata does not erase to the exact body"
  Proverb.checkFn program function genericScope
  let function ← Generics.normalizeSignature program genericScope function
  let params := (function.params ++ function.needs).map fun p => (p.name,Term.var ("#" ++ p.name))
  let core : Sym := {
    G := function.params.map fun p => (p.name,p.ty,.flat (.whole (.var ("#" ++ p.name)))),
    L := function.needs.map fun p => (p.name,p.ty.substIdx params),
    P := function.needs.map fun p => ("token:" ++ p.name,Term.var ("#" ++ p.name)),
    facts := function.needsP.map (·.substMany params)}
  let state : State := {core,facts := core.facts.map fun term => {term,origin := .ambient}}
  let env : Env := {
    prog := program,fn := function,paramTerms := params,genericScope
    borrowed := (function.needs.filter (·.mode != .val)).map (·.name)}
  match ← run env [] code state {} with
  | (some _,_) => err "control reaches the end of the function without a return"
  | (none,a) =>
      unless a.breaks.isEmpty && a.continues.isEmpty do err "source fact scope: unconsumed control journal"

/-- Original declaration identity. `function` selects a generic declaration,
including ordinary frontend functions with an empty parameter list. Names of
prepared checking units or specialized instances never enter this selection. -/
inductive Target where
  | function (index : Nat)
  | traitMember (declaration member : Nat)
  | implMember (declaration member : Nat)
  deriving BEq, Repr, Inhabited

def select (program : Program) (target : Target) : Chk (FnDecl × Generics.Scope) := do
  let (declaration,scope,name) ← match target with
    | .function index => do
        let some f := program.genericFns[index]? | err "source fact scope: unknown function declaration"
        pure (f,({parameters := f.parameters,bounds := f.bounds,equalities := f.equalities} : Generics.Scope),f.definition.name)
    | .traitMember index member => do
        let some parent := program.traits[index]? | err "source fact scope: unknown trait declaration"
        let some f := parent.members[member]? | err "source fact scope: unknown trait member"
        pure (f,Generics.memberScope (Generics.traitScope parent) f,parent.name ++ "::" ++ f.definition.name)
    | .implMember index member => do
        let some parent := program.impls[index]? | err "source fact scope: unknown implementation declaration"
        let some f := parent.members[member]? | err "source fact scope: unknown implementation member"
        pure (f,Generics.memberScope (Generics.implScope parent) f,parent.name ++ "::" ++ f.definition.name)
  if declaration.logical then err "source fact scope: a logical declaration is not a runtime body"
  if declaration.definition.typedPostcondition.isSome then
    err "source fact scope: typed certificates use the typed source-control API"
  return ({declaration.definition with name},scope)

/-- Whole-core admission precedes optional source policy checking. The checked
scope is derived solely from the selected declaration and its lexical parent. -/
def checkTarget (program : Program) (target : Target) (code : Code)
    (kernelEnvironment : Option Lean.Environment := none) : Chk Unit := do
  Proverb.checkProgram program kernelEnvironment
  let (function,scope) ← select program target
  checkFn program function code scope

end Proverb.SourceFactScope
