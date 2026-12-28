import Reference.Validity.BodySite
import Reference.Validity.Traversal

/-! The unit of default checking is a resolved declaration. The
ordinary resolver supplies a fresh identity for Self and the
interfaces of members in scope. Their law and contract expressions
use slot zero for Self. Bodies are separate from these interfaces. -/
namespace Reference.Validity.DefaultBody
open OpeningAccess EquationPattern

-- spec: logic.unfold.defaults
structure Interface (A : Type) where
  key : Nat
  contract : List A
  laws : List A

-- spec: logic.unfold.defaults
structure Member where
  surface : Interface (Pattern 1)
  implementation : Option Expr

-- spec: logic.unfold.defaults
structure Declaration where
  home : Home
  selfId : Nat
  assumed : List (Pattern 1)
  members : List Member
  body : Pattern 1

-- spec: logic.unfold.defaults
structure Job where
  caller : Caller
  selfType : Expr
  bounds : List Expr
  members : List (Interface Expr)
  body : Expr

-- spec: logic.unfold.defaults
def instantiate (selfType : Expr) (p : Pattern 1) := fill (fun _ => selfType) p

-- spec: logic.unfold.defaults
def expose (x : Expr) (m : Member) : Interface Expr :=
  ⟨m.surface.key,m.surface.contract.map (instantiate x),m.surface.laws.map (instantiate x)⟩

-- spec: logic.unfold.defaults
def prepare (d : Declaration) : Job :=
  let x := Expr.leaf (.localId d.selfId)
  ⟨⟨d.home,none⟩,x,d.assumed.map (instantiate x),d.members.map (expose x),instantiate x d.body⟩

-- spec: logic.unfold.defaults
def Visible (x : Expr) (m : Member) (s : Interface Expr) :=
  s.key = m.surface.key ∧ s.contract = m.surface.contract.map (instantiate x) ∧
    s.laws = m.surface.laws.map (instantiate x)

-- spec: logic.unfold.defaults
def Valid (d : Declaration) (j : Job) :=
  j.caller.home = d.home ∧ j.caller.memberOf = none ∧
    j.selfType = .leaf (.localId d.selfId) ∧
    j.bounds = d.assumed.map (instantiate j.selfType) ∧
    Each (Visible j.selfType) d.members j.members ∧
    j.body = instantiate j.selfType d.body

-- spec: logic.unfold.defaults
theorem visible (x : Expr) (ms : List Member) (out : List (Interface Expr)) :
    Each (Visible x) ms out ↔ ms.map (expose x) = out := by
  have one (m : Member) (s : Interface Expr) : Visible x m s ↔ expose x m = s := by
    cases s
    simp [Visible,expose,eq_comm]
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons ok _ ih => rw [List.map_cons,(one ..).mp ok,ih]
  · rintro rfl
    induction ms with
    | nil => exact .nil
    | cons m ms ih => exact .cons ((one ..).mpr rfl) ih

-- spec: logic.unfold.defaults
theorem prepared (d : Declaration) (j : Job) : prepare d = j ↔ Valid d j := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,(visible ..).mpr rfl,rfl⟩
  · rcases j with ⟨⟨h,m⟩,x,bs,ms,b⟩
    simp only [Valid,visible]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

-- spec: logic.unfold.defaults
def stage : Stage Declaration Job Empty :=
  ⟨Valid,fun _ _ => False,fun d => .ok (prepare d),
    fun d j => by simp only [Except.ok.injEq,prepared],fun _ e => nomatch e⟩

-- spec: logic.unfold.defaults
theorem opaque_calls (d : Declaration) (f : Nat → Option Expr) :
    prepare {d with members := d.members.map fun m =>
      {m with implementation := f m.surface.key}} = prepare d := by
  simp [prepare,List.map_map,Function.comp_def,expose]

-- spec: logic.unfold.defaults logic.unfold.lookup
theorem no_receiver (d : Declaration) (h : Home) (r : Receiver) :
    BodySite.context (.traitDefault d.home) = .ok (prepare d).caller ∧
    permits (prepare d).caller ⟨h,.member r⟩ = false ∧
    permits (prepare d).caller ⟨h,.inherited⟩ = false :=
  ⟨rfl,no_context _ _ _ rfl,(no_supply ..).1⟩

end Reference.Validity.DefaultBody
