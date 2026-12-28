import Reference.Validity.TupleSyntax
import Reference.Validity.CallbackScope

/-! The enclosing production knows when a named result list is being
read. A tuple type elsewhere has no scope after its closing parenthesis.
A named result list reuses the same component parser and additionally
retains the binding positions for the gives block. -/
namespace Reference.Validity.TupleBoundary
open SignatureRefs SignatureRows TupleSyntax

-- spec: syntax.type.tuple.dependent fn.result.named
inductive Site where
  | type | resultList

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
structure Boundary where
  fields : List Slot
  following : Scope

-- spec: syntax.type.tuple.dependent fn.result.named
def accepts : Site → List Row → Bool
  | .type,_ => true
  | .resultList,xs => xs.all fun x => x.name.isSome

-- spec: syntax.type.tuple.dependent fn.result.named
def Labels : Site → List Row → Prop
  | .type,_ => True
  | .resultList,xs => ∀ x ∈ xs, ∃ n, x.name = some n

-- spec: syntax.type.tuple.dependent fn.result.named
theorem labels (whereAt : Site) (xs : List Row) :
    accepts whereAt xs = true ↔ Labels whereAt xs := by
  cases whereAt <;> simp [accepts,Labels,List.all_eq_true,Option.isSome_iff_exists]

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
def outside (s : Scope) (i : Nat) (xs : List Row) : Site → Scope
  | .type => s
  | .resultList => after s i xs

variable (site : Site) (s : Scope) (i : Nat)

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
def Valid (input : Form) (o : Boundary) :=
  ∃ xs, input = .components xs ∧ Labels site xs ∧ Binds s i xs o.fields ∧
    o.following = outside s i xs site

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
def bind : Form → Except Unit Boundary
  | .grouped _ => .error ()
  | .components xs => do
    if accepts site xs then
      let fs ← bindRows s i xs
      return ⟨fs,outside s i xs site⟩
    else .error ()

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
theorem bound (input : Form) (o : Boundary) :
    bind site s i input = .ok o ↔ Valid site s i input o := by
  cases input with
  | grouped => simp [bind,Valid]
  | components xs =>
    rcases o with ⟨ys,env⟩
    simp only [bind,guard_success,labels,
      bind_ok,SignatureRows.bound,pure,Except.pure,Except.ok.injEq,Boundary.mk.injEq,
      Valid,Form.components.injEq]
    constructor
    · rintro ⟨a,_,b,rfl,rfl⟩; exact ⟨_,rfl,a,b,rfl⟩
    · rintro ⟨_,rfl,a,b,rfl⟩; exact ⟨a,_,b,rfl,rfl⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
def stage := Stage.ofDecision (bind site s i) (Valid site s i) (bound site s i)

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
def pipeline := TupleSyntax.stage.thenDo (stage site s i)

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
theorem parsed (g : Group) (o : Boundary) :
    (pipeline site s i).check g = .ok o ↔
      ∃ v, TupleSyntax.Valid g v ∧ Valid site s i v o := Stage.accepts ..

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.result.named
theorem shared (named : Labels .resultList xs) (ys : List Slot) :
    Valid .type s i (.components xs) ⟨ys,s⟩ ↔
    Valid .resultList s i (.components xs) ⟨ys,after s i xs⟩ := by
  constructor <;> rintro ⟨_,e,_,b,_⟩ <;> cases e
  · exact ⟨_,rfl,named,b,rfl⟩
  · exact ⟨_,rfl,trivial,b,rfl⟩

-- spec: types.tuple.dependent syntax.type.tuple.dependent
theorem local_only (h : Valid .type s i x o) : o.following = s := by
  obtain ⟨_,_,_,_,e⟩ := h; exact e

-- spec: syntax.type.tuple.dependent fn.result.named
theorem following (h : Valid .resultList s i (.components (pre ++ x :: post)) o)
    (pos : x.name = some n) (last : ∀ r ∈ post, r.name ≠ some n) :
    o.following n = some (.slot (i+pre.length)) := by
  obtain ⟨_,eq,_,_,e⟩ := h
  cases eq
  rw [e]; exact latest s i pre post pos last

-- spec: syntax.type.tuple.dependent types.tuple.dependent fn.closure.result
theorem callback (c : CallbackScope.Context) (x : BarResolve.Callback) (sig : CallbackScope.Signature)
    (ok : CallbackScope.Valid c x sig)
    (tu : x.result.map c.result = some (.tuple xs)) :
    Valid .type (CallbackScope.body c x) x.params.length (.components xs)
      ⟨sig.results,CallbackScope.body c x⟩ := by
  have h := ok.2.2
  rw [CallbackScope.output,tu] at h
  exact ⟨_,rfl,trivial,h,rfl⟩

end Reference.Validity.TupleBoundary
