import Reference.Shared

namespace Reference.Shared
open Proverb.CoreSpec

inductive Problem where
  | reject (id : String)
  | gap (why : String)
  deriving DecidableEq, Repr

abbrev Status := Option Problem
abbrev Enabled := String → Bool
def allRules : Enabled := fun _ => true

-- The walk is independent of rule availability. A missing rule cannot
-- make its own duty disappear. Symbol tables contain resolved binding IDs.
abbrev Names := List (String × Ty)

def atomType (w : World) (env : Names) : Atom → Option Ty
  | .unit => some .unit
  | .negativeUnsigned _ bits => some (.int bits false)
  | .applied f _ => (w.functions.lookup f).map Header.result
  | .num _ n s => some (.int n s)
  | .bool _ => some .bool
  | .localVar x => env.lookup x
  | .field x f => do
    let .record t ← env.lookup x | none
    (← w.records.lookup t).fields.lookup f
  | .construct t _ => some (.record t)
  | .element x _ => do
    let .array t _ ← env.lookup x | none
    return t

inductive Duty where
  | neg (signed : Bool)
  | literal (v : Int) (bits : Nat) (signed : Bool)
  | same (inferred : Option Ty) (expected : Ty)
  | place (type : Option Ty)
  | fields (required actual : List String)
  | copy (w : World) (d : Record)
  | call (h : Option Header) (args : List (Mode × Option Ty))
  | ignored (type : Option Ty)
  | nonTail (type : Option Ty)
  | element (w : World) (t : Option Ty)
  | later (feature : String)
  | require (id : String)

def Duty.id : Duty → String
  | .neg .. => "ops.int.neg"
  | .literal .. => "types.literal.range"
  | .same .. => "types.primitive"
  | .place .. => "values.place"
  | .fields .. => "types.struct.literal"
  | .copy .. => "types.class.copy"
  | .call .. => "values.modes.call-site"
  | .ignored .. => "ops.statement.value"
  | .nonTail .. => "ops.statement.result"
  | .element .. => "values.element.move"
  | .later .. => "elab.table"
  | .require id => id

def atomDuties (w : World) (env : Names) (a : Atom) : List Duty :=
  match a with
  | .unit | .bool _ => [.require "core.check.literal"]
  | .negativeUnsigned n bits => [.neg false, .literal n bits false]
  | .applied f x => [.call (w.functions.lookup f) [(.val,env.lookup x)], .require "core.check.call", .require "values.modes.bare"]
  | .num n b s => [.literal n b s, .require "core.check.literal"]
  | .localVar _ => [.place (atomType w env a), .require "values.modes.bare"]
  | .field .. =>
    let t := atomType w env a
    [.place t, .require "types.struct",
      .require (if t.any w.copyTy then "core.check.copy" else "values.open.owned")]
  | .construct t fs =>
    [.fields (((w.records.lookup t).map Record.fields).getD [] |>.map Prod.fst) (fs.map Prod.fst),
     .later "aggregate packing"]
  | .element .. => [.element w (atomType w env a), .later "by-value element"]

def walk (w : World) (r : Ty) (env : Names) : Tree → List Duty
  | .done => []
  | .ret a => atomDuties w env a ++ [.same (atomType w env a) r, .require "core.check.return"]
  | .bind x a k =>
    atomDuties w env a ++ [.require "values.local", .require "core.check.assign"] ++
      walk w r ((x,(atomType w env a).getD .unit)::env) k
  | .call f x k =>
    [.call (w.functions.lookup f) [(.val,env.lookup x)], .require "values.modes.bare",
     .require (if (env.lookup x).any w.copyTy then "core.check.copy" else "core.check.move"),
     .require "core.check.call", .require "core.check.end", .require "core.check.assign"] ++ walk w r env k
  | .elements f x i j k =>
    let t := atomType w env (.element x 0)
    [.same (env.lookup i) Ty.word, .same (env.lookup j) Ty.word,
     .call (w.functions.lookup f) [(.mut,t),(.mut,t)], .require "types.array",
     .require "elab.element", .require "values.exclusive.elements", .require "logic.hole",
     .require "logic.hole.fact", .require "elab.hole", .require "core.check.call.part",
     .require "core.check.element", .require "core.check.apart", .require "core.check.call", .require "core.check.end", .require "core.check.assign"] ++
      walk w r env k
  | .branch c a b k =>
    [.same (env.lookup c) .bool, .require "values.open.join", .require "elab.join",
     .require "core.check.case", .require "core.check.join"] ++
      walk w r env a ++ walk w r env b ++ walk w r env k
  | .statement a k => atomDuties w env a ++ [.ignored (atomType w env a)] ++ walk w r env k
  | .pending x t k => .later "deferred initialization" :: walk w r ((x,t)::env) k
  | .assign _ a k => atomDuties w env a ++ [.later "reassignment"] ++ walk w r env k
  | .valueIf c a b ignored k =>
    [.same (env.lookup c) .bool] ++ atomDuties w env a ++ atomDuties w env b ++
      [if ignored then .later "discarded conditional result" else .nonTail (atomType w env a)] ++
      walk w r env k

-- The fragment admits word comparisons in needs.
def premiseDuties (env : Names) : Need → List Duty
  | .bound x _ => [.same (env.lookup x) Ty.word]
  | .apart x y | .lt x y => [.same (env.lookup x) Ty.word, .same (env.lookup y) Ty.word]

def duties (p : Input) : List Duty :=
  let env := p.header.params.map fun (x,_,t) => (x,t)
  p.world.records.flatMap (fun (_, d) =>
    [Duty.copy p.world d] ++ if d.drop then [.require "values.drop"] else []) ++
  [.require "elab.table", .require "elab.decides"] ++
  p.header.needs.flatMap (premiseDuties env) ++ walk p.world p.header.result env p.body

def missing (e : Enabled) (p : Input) :=
  ((duties p).find? (fun d => !e d.id)).map Duty.id

inductive Test (id : String) : Bool → Status → Prop
  | pass : Test id true none
  | fail : Test id false (some (.reject id))

def fits (v : Int) (w : Nat) (s : Bool) : Bool :=
  if s then decide (-(2 ^ (w-1)) ≤ v ∧ v < 2 ^ (w-1)) else decide (0 ≤ v ∧ v < 2 ^ w)

def scalar : Ty → Bool
  | .int .. | .bool | .unit => true
  | _ => false

-- Each constructor discharges exactly its Duty.id. Deferred operations
-- name an explicit frontier. A failed tactic never counts as a gap.
inductive Typing : Duty → Status → Prop
  | neg : Test "ops.int.neg" s r → Typing (.neg s) r
  | literal : Test "types.literal.range" (fits v w s) r → Typing (.literal v w s) r
  | primitive : Test "types.primitive" (decide (t = some u)) r → Typing (.same t u) r
  | place : Typing (.place (some t)) none
  | unresolved : Typing (.place none) (some (.gap "binding resolution"))
  | fields {need actual : List String} : Test "types.struct.literal"
      (need.length == actual.length && need.all actual.contains && actual.eraseDups.length == actual.length) r →
      Typing (.fields need actual) r
  | copy {w : World} {d : Record} :
      Test "types.class.copy" (!d.copy || (!d.drop && d.fields.all (w.copyTy ·.2))) r →
      Typing (.copy w d) r
  | unknown : Typing (.call none args) (some (.gap "callee resolution"))
  | call {h : Header} : Test "values.modes.call-site"
      (decide (h.params.map (fun (_,m,t) => (m, some t)) = args)) r → Typing (.call (some h) args) r
  | ignored : Test "ops.statement.value" (decide (t = some Ty.unit)) r → Typing (.ignored t) r
  | nonTail : Test "ops.statement.result" (decide (t = some Ty.unit)) r → Typing (.nonTail t) r
  | element {w : World} {t : Option Ty} :
      Test "values.element.move" (t.any w.copyTy) r → Typing (.element w t) r
  | later : Typing (.later feature) (some (.gap feature))


-- Dependencies on later stages do not constitute typing rules.
-- The pipeline checks their availability and requires independent
-- Source, Lower and Core derivations on success.
inductive Each : List Duty → Status → Prop
  | nil : Each [] none
  | later {id : String} : Each ds v → Each (.require id::ds) v
  | cons {v rest : Status} : Typing d v → Each ds rest → Each (d::ds) (v.or rest)

end Reference.Shared
