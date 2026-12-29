import Reference.Validity.CaptureRights
import Reference.Validity.ClosureStorage

/-! Project onto the captured part of a body's permission scope.
Use ordinary anonymous entries, preserving the order of the captures
before any newer declarations. As for other body entries, the local
place judgment supplies the remaining access checks including the
receiver mode, ownership, mutability and outstanding loans. -/
namespace Reference.Validity.CaptureInside
open CaptureAcquire ClosureEntries
open ClosureMethod (Entry)
open UnitOperand (Need)

-- spec: fn.capture.by-type fn.capture.all
def anonymousEntry (q : Need) : Entry := ⟨none,q⟩

-- spec: fn.capture.by-type fn.capture.all fn.closure.needs
def locals (s : Saved) (inner : Interface) : Interface :=
  ⟨s.entries.map anonymousEntry ++ inner.entries,inner.keys⟩

-- spec: fn.capture.by-type fn.capture.all
theorem position (s : Saved) (inner : Interface) {i : Nat} (h : s.entries[i]? = some q) :
    (locals s inner).entries[i]? = some (anonymousEntry q) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  simp only [locals,List.getElem?_append_left (show i < (s.entries.map anonymousEntry).length by
    rw [List.length_map]; exact lt),List.getElem?_map,h,Option.map_some]

-- spec: fn.capture.by-type fn.capture.all fn.contract.find.choice
theorem unnamed (s : Saved) (inner : Interface) {i : Nat} (h : s.entries[i]? = some q)
    (e : MergedScope.Env) (name : Nat) :
    (ClosureLocals.bodyEnv e (locals s inner)).named [.slot i] = false ∧
      ∀ x, (x,i) ∉ ClosureLocals.named (locals s inner) name := by
  refine ⟨ClosureLocals.direct_name (position s inner h) e,?_⟩
  intro x m
  obtain ⟨idx,n⟩ := (ClosureLocals.lookup ..).mp m
  cases Option.some.inj (idx.symm.trans (position s inner h))
  cases n

-- spec: fn.capture.by-type fn.contract.find.choice
def stage (e : MergedScope.Env) (s : Saved) (inner : Interface) :=
  ClosureLocals.stage e (locals s inner)

-- spec: fn.capture.by-type fn.closure.needs perm.merged
theorem found (e : MergedScope.Env) (s : Saved) (inner : Interface)
    (xs : List MergedFrame.Entry) (o : MergedFrame.Output) :
    (stage e s inner).check xs = .ok o ↔
      MergedFrame.Valid (ClosureLocals.bodyEnv e (locals s inner))
        (ClosureLocals.declarations (locals s inner)) xs o :=
  ClosureLocals.found ..

-- spec: fn.capture.by-type perm.merged
theorem read_only {s : Saved} (e : MergedScope.Env) {i : Nat} (h : s.entries[i]? = some q)
    (shared : q.mode = .read) (inner : Interface) (x : PermissionChoice.Candidate) :
    ∃ a, (locals s inner).entries[i]? = some a ∧
      (MergedScope.shelf e (MergedFrame.install e (ClosureLocals.decl (a,i)))).available
        .exclusive x = false :=
  ⟨_,position s inner h,ClosureLocals.shared e (anonymousEntry q) _ shared x⟩

-- spec: fn.capture.by-type fn.closure.needs
def stored (s : Saved) : Except Unit Saved :=
  if s.entries.all (fun q => decide (q.mode = .take)) then .ok s else .error ()

-- spec: fn.capture.by-type fn.closure.needs
theorem storable (s t : Saved) :
    stored s = .ok t ↔ (∀ q ∈ s.entries, q.mode = .take) ∧ s = t := by
  simp only [stored,guard_success,List.all_eq_true,decide_eq_true_eq,Except.ok.injEq]

-- spec: fn.capture.by-type fn.closure.needs
def storage := Stage.ofDecision stored
  (fun s t => (∀ q ∈ s.entries, q.mode = .take) ∧ s = t) storable

-- spec: fn.capture.by-type fn.closure.needs
theorem direct {s : Saved} (q : Need) (m : q ∈ s.entries) (borrow : q.mode ≠ .take) :
    storage.check s = .error () := by
  rw [Stage.errors]
  change ¬ ∃ t, (∀ q ∈ s.entries, q.mode = .take) ∧ s = t
  exact fun ⟨_,h,_⟩ => borrow (h q m)

-- spec: fn.capture.by-type fn.closure.needs
theorem explicit_only {P V : Type} (s t : Saved) (y : Interface)
    (sites : List (ClosureStorage.Site P V)) (fs : List (ContractFrame.Frame P V)) :
    ClosureStorage.calls ⟨y,s⟩ sites = ClosureStorage.calls ⟨y,t⟩ sites ∧
    (ClosureStorage.calls ⟨y,s⟩ sites = .ok fs ↔
      Each (fun a f => ClosureInvocation.Supplies a.1 a.2 y f) sites fs) :=
  ⟨rfl,ClosureStorage.each_call ..⟩

end Reference.Validity.CaptureInside
