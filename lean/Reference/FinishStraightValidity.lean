import Reference.FinishSource
import Reference.FinishValidity

/-! The first straight-line validity judgments. The relations consume a
candidate tree, plan or Core body. They do not compare against a runner's
choice of local names or return temporary. -/
namespace Reference.Shared
open Proverb.CoreSpec

abbrev TypedNames := List (String × (String × Ty))

namespace TypingStage

inductive AtomValid (world : World) (env : TypedNames) (fixed : List Ty) :
    Atom → Atom → Ty → Prop
  | unit : AtomValid world env fixed .unit .unit .unit
  | bool : AtomValid world env fixed (.bool b) (.bool b) .bool
  | fixedInt : fits n width signed = true →
      AtomValid world env fixed (.num n width signed) (.num n width signed) (.int width signed)
  | numeral (n : Nat) (neg : Bool) (written : Option Ty) (width : Nat) (signed : Bool) :
      (match written with
       | some t => t = .int width signed
       | none => LiteralValid fixed (.int width signed)) →
      (neg = false ∨ signed = true) →
      (let value := if neg then -(Int.ofNat n) else Int.ofNat n
       fits value width signed = true) →
      AtomValid world env fixed (.integer n neg written)
        (.num (if neg then -(Int.ofNat n) else Int.ofNat n) width signed) (.int width signed)
  | localName : env.lookup x = some (y,t) →
      AtomValid world env fixed (.localVar x) (.localVar y) t
  | field : env.lookup x = some (y,.record record) →
      world.records.lookup record = some defn → defn.fields.lookup f = some t →
      AtomValid world env fixed (.field x f) (.field y f) t
  | ascription : AtomValid world env fixed a b t →
      AtomValid world env fixed (.annotated a t) b t

inductive BodyValid (world : World) (result : Ty) (uses : List IntegerTyping.Use) :
    String → TypedNames → Tree → Tree → Prop
  | finish : BodyValid world result uses site env .done .done
  | implicitUnit : result = .unit →
      BodyValid world result uses site env .implicitReturn .implicitReturn
  | ret : AtomValid world env (IntegerTyping.fixedUses uses site) a b result →
      BodyValid world result uses site env (.ret a) (.ret b)
  | bind : AtomValid world env (IntegerTyping.fixedUses uses site) a b t →
      (∀ pair ∈ env, pair.2.1 ≠ y) →
      BodyValid world result uses (site ++ ".next") ((x,(y,t))::env) next out →
      BodyValid world result uses site env (.bind x a next) (.bind y b out)

/-- Validity for a proposed typed tree in the initial straight-line slice. -/
def Valid (p : Input) (out : Tree) : Prop :=
  let names := p.header.params.map fun (x,_,t) => (x,(x,t))
  let slots := p.header.params.map fun (x,_,t) => (x,IntegerTyping.Slot.known t)
  let uses := p.body.fold (IntegerTyping.uses p.world p.header.result) "body" slots
  BodyValid p.world p.header.result uses "body" names p.body out

end TypingStage

namespace SourceStage
variable [DecidableEq T] {L : Type}

def selectedOperand (w : World) (s : Flow T L) (names : Bindings) : Atom → Operand T L → Prop
  | .unit, o => o = .const .unit
  | .bool b, o => o = .const (.bool b)
  | .num n bits sign, o => o = .const (.int n bits sign false)
  | .localVar x, o => ∃ y l, names.lookup x = some y ∧ s.lookup y = some l ∧
      o = (if w.copies l.ty then .copy (.loc y) else .move (.loc y))
  | .field x f, o => ∃ y l t, names.lookup x = some y ∧ s.lookup y = some l ∧
      ((w.fields l.ty).bind (·.lookup f)) = some t ∧ w.copies t = true ∧
      o = .copy (.field (.loc y) f)
  | _, _ => False

def needsDrop (w : World) (s : Flow T L) (x : String) : Prop :=
  ∃ t v, s.lookup x = some ⟨.named t [] [] [], .owned, .whole v⟩ ∧
    w.cleanup (T := T) (L := L) (.named t [] [] []) = true

-- spec: values.drop elab.drop-order
inductive CleanupValid (w : World) : Flow T L → List String → List (Cleanup T L) → Prop
  | finish : CleanupValid w s [] []
  | skip : ¬ needsDrop w s x → CleanupValid w s rest cs →
      CleanupValid w s (x::rest) cs
  | drop : s.lookup x = some ⟨.named t [] [] [], .owned, .whole v⟩ →
      w.cleanup (T := T) (L := L) (.named t [] [] []) = true →
      CleanupValid w (take s x) rest cs →
      CleanupValid w s (x::rest)
        (.drop (path x) {target := glue t, before := s, after := take s x}::cs)

inductive BodyValid (K : Logic T L) (w : World) (h : Header) :
    Bindings → Flow T L → Tree → Plan T L → Prop
  | finish : BodyValid K w h names s .done .done
  | ret : selectedOperand w s names a o →
      OperandOk K (declarations K w) s o h.result.core content after →
      CleanupValid w after (after.locals.map Prod.fst).reverse cs →
      BodyValid K w h names s (.ret a) (.ret o cs)
  | implicitUnit : h.result = .unit →
      CleanupValid w s (s.locals.map Prod.fst).reverse cs →
      BodyValid K w h names s .implicitReturn (.ret (.const .unit) cs)
  | bind : selectedOperand w s names a o →
      OperandOk K (declarations K w) s o t content after →
      after.fresh y →
      BodyValid K w h ((x,y)::names) (after.addLocal y {ty := t, content := .whole content})
        next plan →
      BodyValid K w h names s (.bind x a next) (.bind y t o plan)
  | call : w.functions.lookup f = some callee → callee.params = [(arg,.val,t)] →
      callee.result = .unit → callee.needs = [] → callee.finalEquals = [] →
      selectedOperand w s names (.localVar x) o →
      OperandOk K (declarations K w) s o t.core content after →
      BodyValid K w h names after next plan →
      BodyValid K w h names s (.call f x next)
        (.call {target := f, before := s, after} o plan)

/-- A concrete source plan for straight-line value operands, locals,
unit calls and returns. Its scope-exit actions follow the incoming flow. -/
def Valid (K : Logic T L) (p : Input) (plan : Plan T L) : Prop :=
  BodyValid K p.world p.header (p.header.params.map fun (x,_,_) => (x,x))
    (initial K p.header) p.body plan

end SourceStage

namespace LoweringStage

def unitCall (f x : String) (args : List (Arg T L)) (rest : Stmt T L) : Stmt T L :=
  .var x (.tuple []) (.assign (.loc x) (.call {callee := .fn f} args [] [] []) (.endE x rest))

inductive CleanupValid : List String → List (Cleanup T L) → Stmt T L → Stmt T L → Prop
  | done : CleanupValid live [] rest rest
  | drop : name ∉ live → CleanupValid live cs rest tail →
      CleanupValid live (.drop ⟨.loc x,[]⟩ c::cs) rest
        (unitCall c.target name [.val (.move (.loc x))] tail)
  | endLocal : CleanupValid (live.filter (· != x)) cs rest tail →
      CleanupValid live (.endLocal x::cs) rest (.endE x tail)

def savedOperand (name : String) : Operand T L → Operand T L
  | .move _ => .move (.loc name)
  | _ => .copy (.loc name)

inductive BodyValid (h : Header) : List String → Plan T L → Stmt T L → Prop
  | ret : CleanupValid live cs (.ret (.const v) []) body →
      BodyValid h live (.ret (.const v) cs) body
  | direct : BodyValid h live (.ret o []) (.ret o [])
  | saved : name ∉ live → CleanupValid (name::live) cs (.ret (savedOperand name o) []) rest →
      BodyValid h live (.ret o cs) (.var name h.result.core (.assign (.loc name) (.use o) rest))
  | bind : x ∉ live → BodyValid h (x::live) next rest →
      BodyValid h live (.bind x ty o next) (.var x ty (.assign (.loc x) (.use o) rest))
  | call : name ∉ live → BodyValid h live next rest →
      BodyValid h live (.call c o next) (unitCall c.target name [.val o] rest)

/-- The straight-line plan lowers to the candidate with fresh local
binders and the plan's cleanup order. The Core judgment checks the
candidate's types and logic. -/
def Valid (h : Header) (plan : Plan T L) (body : Stmt T L) : Prop :=
  let live := h.params.map Prod.fst ++ h.needs.zipIdx.map (fun (_,i) => "$h" ++ toString i)
  BodyValid h live plan body

end LoweringStage
end Reference.Shared
