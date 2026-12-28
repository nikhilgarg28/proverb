import Reference.Validity.ClosureMethod
import Reference.Validity.ClosureEscape
import Reference.Validity.MergedUse
import Reference.Validity.Traversal

/-! A resolved needs list. Each type comes with its free occurrences
before normalization. Proposition syntax is distinguished even where
its proof type would have the Fungible property. Ordinary binder checks
have already established distinct names for named entries. -/
namespace Reference.Validity.ClosureEntries
open PermissionType (Request Definitions)
open PermissionPlan (Mode)
open ClosureMethod (Entry)
open ClosureMentions (Scope Node)
open MergedUse (Site)

-- spec: fn.closure.needs
inductive Source where
  | fact (label : Option Nat) (mode : Mode) (p : Nat)
  | permission (label : Option Nat) (mode : Mode) (req : Request) (mentions : Node)

-- spec: fn.closure.needs fn.closure.needs.about
structure Env where
  scope : Scope
  types : Definitions
  classes : MergedKind.Facts

-- spec: fn.closure.needs perm.merged
def site : Mode → Site
  | .take => .storage (.value .entry)
  | .read => .borrow .entry .shared
  | .write => .borrow .entry .exclusive

-- spec: fn.closure.needs perm.merged
inductive Types (e : Env) : Source → Entry → Prop where
  | permission : PermissionType.Resolves e.types req t → MergedKind.Permitted e.classes t →
      (m = .take → MergedKind.Sized e.classes t) →
      Types e (.permission n m req x) ⟨n,t,m⟩

-- spec: fn.closure.needs
def check (e : Env) : Source → Except Unit Entry
  | .fact .. => .error ()
  | .permission n m req _ =>
    match (MergedUse.pipeline e.types e.classes (site m)).check req with
    | .ok t => .ok ⟨n,t,m⟩
    | .error _ => .error ()

-- spec: fn.closure.needs perm.merged
theorem mode (m : Mode) (P : Prop) :
    MergedUse.OpenSite (site m) ∨ P ↔ (m = .take → P) := by
  cases m with
  | take =>
    exact ⟨fun p _ => p.elim (fun h => by cases h) id,fun p => .inr (p rfl)⟩
  | write | read => exact ⟨(fun _ h => nomatch h),fun _ => .inl .borrow⟩

-- spec: fn.closure.needs perm.merged
theorem checked (e : Env) (x : Source) (y : Entry) :
    check e x = .ok y ↔ Types e x y := by
  constructor
  · cases x with
    | fact => intro h; cases h
    | permission n m req x =>
      rw [check]
      cases h : (MergedUse.pipeline ..).check req <;> intro p <;> cases p
      obtain ⟨r,f,g⟩ := (MergedUse.specialized ..).mp h
      exact .permission r f ((mode ..).mp g)
  · intro p; cases p with
    | permission r f g =>
      rw [check,(MergedUse.specialized ..).mpr ⟨r,f,(mode ..).mpr g⟩]

-- spec: fn.closure.needs
def elaborate (e : Env) (xs : List Source) := xs.mapM (check e)

-- spec: fn.closure.needs
theorem elaborated (e : Env) (xs : List Source) (ys : List Entry) :
    elaborate e xs = .ok ys ↔ Each (Types e) xs ys :=
  traverse _ _ xs (fun x _ => checked e x) ys

-- spec: fn.closure.needs
theorem no_fact (h : Each (Types e) xs ys) :
    ∀ n m p, Source.fact n m p ∉ xs := by
  induction h with
  | nil => simp
  | cons g _ ih => cases g; simp [ih]

-- spec: fn.closure.needs fn.closure.needs.about
def free : Source → Node
  | .permission _ _ _ x => x
  | .fact .. => .closed

-- spec: fn.closure.needs fn.closure.needs.about
structure Interface where
  entries : List Entry
  keys : List Nat

-- spec: fn.closure.needs fn.closure.needs.about
def form (e : Env) (captures : List Nat) (xs : List Source) : Except Unit Interface := do
  let ks ← ClosureEscape.includeKeys e.scope captures (xs.map free)
  let es ← elaborate e xs
  return ⟨es,ks⟩

-- spec: fn.closure.needs fn.closure.needs.about
def Valid (e : Env) (captures : List Nat) (xs : List Source) (y : Interface) :=
  ClosureEscape.Includes e.scope captures (xs.map free) y.keys ∧ Each (Types e) xs y.entries

-- spec: fn.closure.needs fn.closure.needs.about
theorem formed (e : Env) (captures : List Nat) (xs : List Source) (y : Interface) :
    form e captures xs = .ok y ↔ Valid e captures xs y := by
  rcases y with ⟨es,ks⟩
  simp only [form,bind_ok,pure,Except.pure,Except.ok.injEq,Interface.mk.injEq,
    ClosureEscape.included,elaborated,Valid]
  constructor
  · rintro ⟨_,h,_,g,rfl,rfl⟩; exact ⟨h,g⟩
  · rintro ⟨h,g⟩; exact ⟨_,h,_,g,rfl,rfl⟩

-- spec: fn.closure.needs fn.closure.needs.about
def stage (e : Env) (captures : List Nat) :=
  Stage.ofDecision (form e captures) (Valid e captures) (formed e captures)

end Reference.Validity.ClosureEntries
