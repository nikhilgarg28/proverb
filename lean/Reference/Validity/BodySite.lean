import Reference.Validity.BodyLookup
import Reference.Validity.ScopeReduction

/-! A named declaration creates a fresh body context. A lexical proof
block, a caller and a later specialization cannot change it. Import
resolution supplies the original definition and effective visibility
at the use site, separately from the spelling used to reach it. -/
namespace Reference.Validity.BodySite
open OpeningAccess OpeningRecord BodyLookup

-- spec: logic.unfold.lookup logic.unfold.helpers
inductive Place where
  | member (m : BodyContext.Member)
  | free (home : Home)
  | traitDefault (home : Home)
  | lexical (parent : Place)
  | nested (parent : Place) (home : Home)
  | called (origin : Place) (client : Caller)
  | release (origin : Place) (specialized : Receiver)

-- spec: logic.unfold.lookup logic.unfold.helpers
def context : Place → Except Unit Caller
  | .member m => BodyContext.form m
  | .free h | .traitDefault h | .nested _ h => .ok ⟨h,none⟩
  | .lexical p | .called p _ | .release p _ => context p

-- spec: logic.unfold.lookup logic.unfold.helpers
inductive Declared : Place → Caller → Prop where
  | member : BodyContext.Forms m c → Declared (.member m) c
  | free : Declared (.free h) ⟨h,none⟩
  | traitDefault : Declared (.traitDefault h) ⟨h,none⟩
  | lexical : Declared p c → Declared (.lexical p) c
  | nested : Declared (.nested p h) ⟨h,none⟩
  | called : Declared p c → Declared (.called p client) c
  | release : Declared p c → Declared (.release p r) c

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem declared (p : Place) (c : Caller) : context p = .ok c ↔ Declared p c := by
  constructor
  · induction p with
    | member => exact fun h => .member ((BodyContext.formed ..).mp h)
    | lexical _ ih => exact fun h => .lexical (ih h)
    | called _ _ ih => exact fun h => .called (ih h)
    | release _ _ ih => exact fun h => .release (ih h)
    | _ => intro h; cases Except.ok.inj h; constructor
  · intro h
    induction h with
    | member h => exact (BodyContext.formed ..).mpr h
    | free | traitDefault | nested => rfl
    | _ => assumption

-- spec: logic.unfold.lookup logic.unfold.helpers
def stage : Stage Place Caller Unit := Stage.ofDecision context Declared declared

-- spec: logic.unfold.lookup logic.unfold.helpers
inductive Spelling where
  | original
  | imported (fromModule : Home) (name : Nat) (prior : Spelling)
  | alias (name : Nat) (prior : Spelling)
  | exported (atModule : Home) (prior : Spelling)

-- spec: logic.unfold.lookup logic.unfold.helpers
structure Path where
  spelling : Spelling
  resolved : Input

-- spec: logic.unfold.lookup logic.unfold.helpers
def atPath (p : Place) (path : Path) :=
  (context p).bind fun c => lookup c path.resolved

-- spec: logic.unfold.lookup logic.unfold.helpers
def Opens (p : Place) (path : Path) (o : Receipt) :=
  ∃ c, Declared p c ∧ BodyLookup.Valid c path.resolved o

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem opened (p : Place) (path : Path) (o : Receipt) :
    atPath p path = .ok o ↔ Opens p path o := by
  simp only [atPath,Opens,← declared,← found]
  cases context p <;> simp [Except.bind]

-- spec: logic.unfold.lookup logic.unfold.helpers
def opening (p : Place) : Stage Path Receipt Unit :=
  Stage.ofDecision (atPath p) (Opens p) (opened p)

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem origin (p : Place) (path : Path) (route : Spelling) :
    atPath p {path with spelling := route} = atPath p path := rfl

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem unchanged (p : Place) (c : Caller) (r : Receiver) (path : Path) :
    atPath (.lexical p) path = atPath p path ∧
    atPath (.called p c) path = atPath p path ∧
    atPath (.release p r) path = atPath p path := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem separate (p : Place) (h : Home) (path : Path) (r : Request) (v : Receiver)
    (ready : Ready path.resolved r) (member : r.origin.owner = .member v) :
    atPath (.free h) path = .error () ∧ atPath (.nested p h) path = .error () ∧
      atPath (.traitDefault h) path = .error () := by
  have no : lookup ⟨h,none⟩ path.resolved = .error () := by
    rw [lookup,(selected ..).mpr ready]
    simp [issue,no_context h r.origin v member]
  exact ⟨no,no,no⟩

-- spec: logic.unfold.lookup logic.unfold.helpers
theorem helper (p : Place) (c : Caller) (path : Path) (r : Request)
    (decl : Declared p c) (ready : Ready path.resolved r) (free : r.origin.owner = .free) :
    (∃ o, atPath p path = .ok o) ↔ Descendant r.origin.home c.home := by
  rw [atPath,(declared ..).mpr decl]
  change (∃ o, lookup c path.resolved = .ok o) ↔ _
  rw [bodies _ _ _ ready]
  simp [free]

-- spec: logic.unfold.helpers logic.unfold.scope
theorem one_layer (p : Place) (path : Path) (o : Receipt) (f a : EquationPattern.Expr)
    (ok : atPath p path = .ok o) (call : o.equation.right = .app f a) :
    (∃ r : Request, Ready path.resolved r ∧ EquationPattern.fill r.args r.supply.rhs = .app f a)
      ∧ ScopeReduction.reduce (.call f a) = none := by
  obtain ⟨_,_,r,ready,proof⟩ := (opened ..).mp ok
  exact ⟨⟨r,ready,proof.2.2.2.2.2.symm.trans call⟩,rfl⟩

open SignatureCall (Frame Site Supply scope request openAt)
open EquationPattern (Args fill head solve solved full)

-- spec: logic.unfold.lookup logic.unfold.helpers logic.unfold.signature
theorem signature (f : Frame) (s : Site) (b : Supply) (a : Args b.body.arity)
    (selectedBody : s.supply = some b) :
    openAt f s (fill a (head b.body.arity s.id)) =
      (lookup (scope f).caller
        ⟨OpeningScope.canWrite (scope f) ⟨.helper,s.id,s.reachable⟩,true,
          [some (request f s.id b a)]⟩).toOption := by
  have matchesCall : solve (head b.body.arity s.id) (fill a (head b.body.arity s.id)) = some a :=
    (solved ..).mpr ⟨full _,rfl⟩
  rw [openAt,selectedBody]
  simp only [Option.bind,matchesCall,lookup,BodyLookup.select]
  cases OpeningScope.canWrite (scope f) ⟨.helper,s.id,s.reachable⟩
  · rfl
  · cases h : (request f s.id b a).context.application (request f s.id b a).args <;>
      simp [issue,h]

end Reference.Validity.BodySite
