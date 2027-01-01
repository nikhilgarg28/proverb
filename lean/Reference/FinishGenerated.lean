import Reference.FinishImport

namespace Reference.Shared.Sample
open Lean Proverb.CoreSpec

private structure IndexedSite where
  path : String
  call : Call Term SortOf
  live : List String

private def indexedSites (p : String) (live : List String) : Plan Term SortOf → List IndexedSite
  | .bind x _ _ next => indexedSites (p ++ ".next") (x :: live) next
  | .bindCall x _ c _ next => indexedSites (p ++ ".next") (callResultName p x c.after :: x :: live) next
  | .store _ next | .call _ _ next => indexedSites (p ++ ".next") live next
  | .prepare steps next => indexedSites p (constructionNames steps ++ live) next
  | .unpack _ next => indexedSites p live next
  | .elements c _ _ _ _ next => ⟨p,c,live⟩ :: indexedSites (p ++ ".next") (live ++ indexedNames p c) next
  | .branch _ _ a b next => indexedSites (p ++ ".yes") live a ++ indexedSites (p ++ ".no") live b ++
      indexedSites (p ++ ".next") live next
  | .tail _ a b => indexedSites (p ++ ".yes") live a ++ indexedSites (p ++ ".no") live b
  | .loop _ _ body next => indexedSites (p ++ ".body") live body ++ indexedSites (p ++ ".next") live next
  | _ => []

/-- Identify a contradictory-arm difference at the rejected indexed proof
hole itself, using the guard snapshots actually in scope there. -/
def contradictoryHole (input : Input) (node : Node) : Bool := Id.run do
  if node.stage != .lower || node.rule != "elab.hole" then return false
  let .accept p := ((typing input).run allRules Work.done).result | return false
  let .accept plan := ((source (logicFor p.world) (sourceRules (logicFor p.world)) p).run allRules Work.done).result | return false
  return (indexedSites "body" (headerNames p.header) plan).any fun site =>
    let facts := site.call.before.logic
    ([".left", ".right", ".apart"].any fun suffix => node.site == site.path ++ suffix) &&
      facts.any fun (_, fact) => match fact with
        | .arm guard "true" => (lookup facts (.arm guard "false")).isSome
        | _ => false

private partial def renameIndexed (posts : List String) (name : String) :
    Body Term SortOf → StateM Nat (Body Term SortOf)
  | .var x ty (.assign (.loc place) (.call f args ls written apart) (.endE ended rest)) => do
    let k ← renameIndexed posts name rest
    if posts == written && x == place && x == ended then
      modify (· + 1)
      return .var name ty (.assign (.loc name) (.call f args ls written apart) (.endE name k))
    else return .var x ty (.assign (.loc place) (.call f args ls written apart) (.endE ended k))
  | .var x ty rest => return .var x ty (← renameIndexed posts name rest)
  | .assign p r rest => return .assign p r (← renameIndexed posts name rest)
  | .endE x rest => return .endE x (← renameIndexed posts name rest)
  | .unpack x rest => return .unpack x (← renameIndexed posts name rest)
  | .join j ls ps b rest => return .join j ls ps (← renameIndexed posts name b) (← renameIndexed posts name rest)
  | .case o h arms => return .case o h (← arms.mapM fun (v, xs, b) => return (v, xs, ← renameIndexed posts name b))
  | .loop l ls ps ins es ep b rest =>
    return .loop l ls ps ins es ep (← renameIndexed posts name b) (← renameIndexed posts name rest)
  | b => pure b

/-- Replace only the local used by an indexed unit call. The arguments, proofs,
posts and continuation are the original lowering's. Apply the same freshness
premise as the declarative indexed-call constructor. -/
def alternateChecks (input : Input) : List (String × String) := Id.run do
  let .accept p := ((typing input).run allRules Work.done).result | return []
  let .accept plan := ((source (logicFor p.world) (sourceRules (logicFor p.world)) p).run allRules Work.done).result | return []
  let work := program (logicFor input.world) search input
  let .accept body := work.result | return []
  if (checkedCore p work).isSome then return []
  return (indexedSites "body" (headerNames p.header) plan).flatMap fun site =>
    let c := site.call
    let live := site.live
    let reserved := indexedNames site.path c
    let variants := [("fresh", freshSlot (live ++ reserved ++ c.before.names) "$alternate")]
      ++ (live.head?.map ("live", ·)).toList
      ++ (reserved.head?.map ("version", ·)).toList
      ++ (c.posts.head?.map ("fact", ·)).toList
    variants.map fun (kind, name) => (kind,
      if indexedTemporary site.path c live name then
        let (renamed, count) := (renameIndexed c.posts name body).run 0
        if count != 1 then "rewrite-error"
        else if (checkedCore p (.done renamed)).isNone then "accept" else "core-refusal"
      else "invalid-candidate")

/-- These inputs target admission checks after import. A generated name can't
be spelled in source, and the importer itself insists on a Drop receiver. -/
def admissionVariants (p : Input) : List (String × Input) :=
  (if p.header.dropDef then [("drop receiver", {p with header := {p.header with params := []}})] else []) ++
  (p.world.records.filter (·.2.drop)).map (fun (r, _) =>
    ("drop glue shadow", {p with world := {p.world with functions := (glue r, {params := []}) :: p.world.functions}})) ++
  p.world.functions.filterMap fun (f, h) => match h.params with
    | [(x, .val, _)] =>
      let functions := (f,{h with finalEquals := [(x,x)]}) :: p.world.functions.filter (·.1 != f)
      some ("by-value contract", {p with world := {p.world with functions}})
    | _ => none

private def splitBreaks (w : World) : Plan Term SortOf → Bool
  | .loop top exit body next =>
    let breaks := exit.incoming.map fun (tag, edge) => (tag,edge.before)
    top.entry.locals.any (fun (name, entry) =>
      w.hasDrop entry.ty && match shapes breaks name with
        | some arms => arms.contains .whole && arms.contains .moved
        | none => false) || splitBreaks w body || splitBreaks w next
  | .branch _ _ a b next => splitBreaks w a || splitBreaks w b || splitBreaks w next
  | .tail _ a b => splitBreaks w a || splitBreaks w b
  | .bind _ _ _ next | .bindCall _ _ _ _ next | .call _ _ next | .elements _ _ _ _ _ next
  | .store _ next | .prepare _ next | .unpack _ next => splitBreaks w next
  | _ => false

/-- A whole and a moved arrival for the same Drop local at one loop's exits,
before the source rules insert branch-specific cleanup. -/
def hasSplitBreak (input : Input) : Bool := Id.run do
  let .accept p := ((typing input).run allRules Work.done).result | return false
  let .accept plan := ((source (logicFor p.world) (sourceRules (logicFor p.world)) p).run allRules Work.done).result | return false
  return splitBreaks p.world plan

end Reference.Shared.Sample
