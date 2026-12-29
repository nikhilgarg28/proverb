import Reference.Shared

/-! The resolved fragment has fixed declarations and parameter bindings, an
if with a consuming call, optional field reads and a two-element swap. The
indices, preconditions and array length come from the input. -/
namespace Reference.Shared.Finish
open Proverb.CoreSpec
open Proverb.CoreSpec.Examples (LTy Ty)

inductive Index where
  | i | j
  deriving DecidableEq

def Index.name : Index → String | .i => "i" | .j => "j"

inductive Requirement where
  | bound (index : Index)
  | distinct (left right : Index)

inductive Tail where
  | read (base field : String) (rest : Tail)
  | swap (left right : Index)

structure Source where
  needs : List Requirement
  body : Tail
  addends : Nat × Nat

-- spec: types.array types.primitive values.modes.call-site types.struct
structure Typed where
  source : Source
  header : Sig
  length : Nat
  swap : String

structure CheckedSource where
  typed : Typed
  plan : SourcePlan

structure Core where
  header : Sig
  body : Body

-- spec: const.eval.order const.eval.supplied
-- A pending length blocks typing. The concrete dependency here is a
-- closed addition of two literals at the 64-bit target.
def lengthOf (p : Source) : Option Nat :=
  let n := p.addends.1 + p.addends.2
  if n < 2^64 then some n else none

-- spec: logic.hole.length fn.contract.discharge
def requirement (n : Nat) : Requirement → NeedsParam LTy
  | .bound x => ⟨"h" ++ x.name, logic.inBounds x.name (toString n)⟩
  | .distinct x y => ⟨"hd", logic.ne x.name y.name⟩

-- spec: types.struct values.place ops.index
def tailTypes (ps : List (String × Mode × Ty)) : Tail → Bool
  | .read x f k =>
    match ps.lookup x with
    | some (_, T) => ((decls.fields T).bind (·.lookup f)).isSome && tailTypes ps k
    | none => false
  | .swap a b =>
    match ps.lookup "xs", ps.lookup a.name, ps.lookup b.name with
    | some (.mut, .array (.int 32 false false) _), some (_, .int 64 false true),
      some (_, .int 64 false true) => true
    | _, _, _ => false

-- spec: types.array elab.target-width fn.contract.discharge
def typeStep (p : Source) : Option Nat → Change Typed
  | none => .blocked "N"
  | some n =>
    let h := signature n (p.needs.map (requirement n))
    if tailTypes h.params p.body then .advance ⟨p, h, n, "swap<u32>"⟩
    else .gap "unsupported projection or call"

-- spec: core.ctx values.modes.meaning
def initial (h : Sig) : Flow :=
  { locals := h.params.map fun (x, m, t) =>
      (x, {ty := t, access := if m == .val then .owned else .lent (m == .mut), content := .whole x})
    logic := h.params.map (fun q => (q.1, logic.snap q.2.2)) ++ h.needs.map (fun q => (q.name, q.ty)) }

def localPath (x : String) : Path := ⟨.loc x, []⟩

-- spec: elab.perm-search
-- These three resolved callees have no permission entries. Future
-- nonempty searches must choose bindings here, before lowering.
def selectCall (f : String) (s t : Flow) : Option Call := do
  let fs ← decls.sig (.fn f) []
  guard fs.needs.isEmpty
  return ⟨f, [], s, t⟩

-- spec: values.open.join values.drop values.drop.call logic.facts.exits
-- Both edges arrive. Only inherited proof facts can escape this block.
def joinReader (s : Flow) : Option (Call × JoinSummary) := do
  let some {access := .owned, content := .whole _, ty := .named "Reader" [] [] [], ..} := s.lookup "r"
    | none
  guard (s.holds.isEmpty && decls.dropImpl readerTy)
  let arm := fun tag => s.addLogic [("arm", logic.variantEq .bool "c" tag [])]
  let move := fun (a : Flow) => (a.setContent "r" .moved).forget (localPath "r")
  let take ← selectCall "consume" (arm "true") (move (arm "true"))
  let drop ← selectCall "drop<Reader>" (arm "false") (move (arm "false"))
  -- Whole/moved disagreement is allowed before cleanup only. Use
  -- actual post-call snapshots to establish the continuation.
  for post in [take.after, drop.after] do
    let some {content := .moved, ..} := post.lookup "r" | none
  let common := s.logic.filter fun f => take.after.logic.contains f && drop.after.logic.contains f
  let inherited := common.filterMap fun (x, t) => match t with
    | .prop _ => some (x, Origin.before x)
    | .snap => none
  let edges := [("true", Arrival.mk take.after [] take.after),
                ("false", Arrival.mk drop.before [.drop (localPath "r") drop] drop.after)]
  return (take, ⟨edges, [localPath "r"], [], ["r"], inherited, { take.after with logic := common }⟩)

-- spec: elab.element values.exclusive.elements
-- Enumerate syntax duties independently of the set of rules installed.
inductive Duty where
  | index (x : Index)
  | exclusivePair (a b : Index)

def duties (a b : Index) : List Duty := [.index a, .index b, .exclusivePair a b]

abbrev Separation := Index → Index → LTy

-- spec: core.check.apart
def separation : Separation := fun a b => logic.ne a.name b.name

def obligation (rule : Option Separation) (n : Nat) (s : Flow) : Duty → Verdict Obligation
  | .index x => .accept ⟨"elab.element", "xs[" ++ x.name ++ "]", logic.inBounds x.name (toString n), s⟩
  | .exclusivePair a b => match rule with
    | none => .unspecified "swap.apart"
    | some apart => .accept ⟨"values.exclusive.elements", "swap.apart", apart a b, s⟩

def collect (f : α → Verdict β) : List α → Verdict (List β)
  | [] => .accept []
  | x :: xs => match f x with
    | .accept y => match collect f xs with
      | .accept ys => .accept (y :: ys)
      | .reject r site => .reject r site
      | .unspecified d => .unspecified d
    | .reject r site => .reject r site
    | .unspecified d => .unspecified d

-- spec: core.check.call core.check.call.part
-- Both loans end at the call. The new snapshots replace the two parts
-- of the array and swap's guarantees relate them to the old elements.
def swapPost (s : Flow) (n : Nat) (a b : Index) : Flow :=
  let update := fun old i v => withPath logic decls (arrayTy n) old [.elem i] v
  let xs := update (update "xs" a.name "a'") b.name "b'"
  let old := fun i => logic.elem (arrayTy n) "xs" i ""
  let σ : Inst String LTy := { terms := [(finalName "a", "a'"), (finalName "b", "b'"),
                                           ("a", old a.name), ("b", old b.name)] }
  (s.setContent "xs" (.whole xs)).addLogic
    ([("a'", logic.snap u32), ("b'", logic.snap u32)] ++
      (["ha", "hb"].zip swapSig.gives).map fun (x, _, A) => (x, logic.subst σ A))

-- spec: values.open.join values.modes.bare values.exclusive.elements
def checkTail (t : Typed) (take : Call) (j : JoinSummary) (rule : Option Separation) :
    Tail → Verdict CheckedSource
  | .read x f _ =>
    match j.entry.lookup x with
    | some {content := .moved, ..} => .reject "values.open.join" (x ++ "." ++ f)
    | _ => .unspecified "live field binding"
  | .swap a b =>
    let s := j.entry
    let goals := collect (obligation rule t.length s) (duties a b)
    match selectCall t.swap s (swapPost s t.length a b), goals with
    | none, _ => .unspecified "swap signature"
    | _, .unspecified d => .unspecified d
    | _, .reject r site => .reject r site
    | some swap, .accept gs =>
      let uses : At Use := [("if", .copy (localPath "c")), ("arg", .move (localPath "r")),
        ("then", .call take), ("left", .copy (localPath a.name)),
        ("right", .copy (localPath b.name)), ("swap", .call swap)]
      .accept ⟨t, ⟨uses, [("if", j)], [], gs⟩⟩

-- spec: values.open.join
def sourceStep (t : Typed) (rule : Option Separation) : Verdict CheckedSource :=
  match joinReader (initial t.header) with
  | none => .unspecified "branch"
  | some (take, j) => checkTail t take j rule t.source.body

-- spec: logic.hole elab.hole
-- All indices zero is a concrete countermodel to separation whenever
-- every assumption is an upper bound with positive length. A failed
-- lookup alone never licenses rejection (other solvers may apply).
def holdsAtZero (n : Nat) : Requirement → Bool
  | .bound _ => decide (0 < n)
  | .distinct _ _ => false

def discharge (t : Typed) (o : Obligation) : Verdict Binding :=
  match o.context.logic.find? (fun q => decide (q.2 = o.goal)) with
  | some (x, _) => .accept x
  | none =>
    if o.rule == "values.exclusive.elements" && t.source.needs.all (holdsAtZero t.length) then
      .reject "elab.hole" o.site
    else .unspecified o.site

-- spec: elab.decides elab.join elab.element elab.perm-search
-- Every inherited proof remains in scope. New parameters and other
-- cleanup shapes are outside this slice and must not be silently skipped.
def lower (c : CheckedSource) : Verdict Core :=
  match collect (discharge c.typed) c.plan.goals with
  | .reject r site => .reject r site
  | .unspecified d => .unspecified d
  | .accept terms =>
    let encoded : Option Body := do
      let [pi, pj, pd] := terms | none
      let j ← c.plan.joins.lookup "if"
      guard (j.listed.isEmpty && j.facts.all fun
        | (x, .before y) => x == y
        | _ => false)
      let yes ← j.incoming.lookup "true"
      let no ← j.incoming.lookup "false"
      guard (yes.cleanup.isEmpty && c.plan.exits.isEmpty)
      let [.drop ⟨.loc y, []⟩ drop] := no.cleanup | none
      let .copy ⟨.loc cond, []⟩ ← c.plan.uses.lookup "if" | none
      let .move ⟨.loc x, []⟩ ← c.plan.uses.lookup "arg" | none
      let .call taken ← c.plan.uses.lookup "then" | none
      let .copy ⟨.loc a, []⟩ ← c.plan.uses.lookup "left" | none
      let .copy ⟨.loc b, []⟩ ← c.plan.uses.lookup "right" | none
      let .call swap ← c.plan.uses.lookup "swap" | none
      guard (swap.target == "swap<u32>")
      let jump := Stmt.jump "J" []
      return .join "J" [] [] (exchange "xs" a b pi pj pd swap.permissions)
        (branch cond (consume taken.target x jump taken.permissions)
                     (consume drop.target y jump drop.permissions))
    match encoded with
    | some body => .accept ⟨c.typed.header, body⟩
    | none => .unspecified "join encoding"

-- A successful path requires an independent Core derivation for
-- precisely the body and signature that lowering produced.
inductive Derives (p : Source) (rule : Option Separation) : Verdict Core → Prop
  | typingGap {d} : typeStep p (lengthOf p) = .gap d → Derives p rule (.unspecified d)
  | source {t r site} : typeStep p (lengthOf p) = .advance t →
      sourceStep t rule = .reject r site → Derives p rule (.reject r site)
  | gap {t site} : typeStep p (lengthOf p) = .advance t →
      sourceStep t rule = .unspecified site → Derives p rule (.unspecified site)
  | elaboration {t c r site} : typeStep p (lengthOf p) = .advance t →
      sourceStep t rule = .accept c → lower c = .reject r site → Derives p rule (.reject r site)
  | lowerGap {t c d} : typeStep p (lengthOf p) = .advance t →
      sourceStep t rule = .accept c → lower c = .unspecified d → Derives p rule (.unspecified d)
  | checked {t c out} : typeStep p (lengthOf p) = .advance t →
      sourceStep t rule = .accept c → lower c = .accept out →
      FnChecks logic decls out.header out.body → Derives p rule (.accept out)

end Reference.Shared.Finish
