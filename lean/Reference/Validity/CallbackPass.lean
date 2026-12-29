import Reference.Validity.CallbackUses
import Reference.Validity.ClosureBinders
import Reference.Validity.ClosureLifetime

/-! A closure argument at one position of a receiving call. Entries
of other arguments can be supplied on either side. Resolve all loans
once. At each invocation the normal signature supplies the argument
and result obligations, with no extra permission lookup. -/
namespace Reference.Validity.CallbackPass
open CallbackScope (Signature)
open CallbackSpecialize (Values Frame call)
open ClosureBlame (Activation)
open ClosureParameter (Input)
open SignatureValues (Outer)

-- spec: fn.closure.type fn.closure.needs.lent
structure Site where
  frame : MergedSide.Frame
  own : List BorrowPaths.Header
  before : List Input
  argument : Nat
  needs : List UnitOperand.Need
  after : List Input

-- spec: fn.closure.type fn.closure.needs.lent
def actuals (p : Site) : List Input :=
  p.before ++ ⟨p.argument,.closure [],p.needs⟩ :: p.after

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
structure Run where
  held : Activation
  calls : List Frame

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
def Valid (p : Site) (e : Outer) (vs : List Values) (s : Signature) (o : Run) :=
  ClosureParameter.Collected (actuals p) o.held.loans ∧
    ModeInvocation.Valid p.frame (ClosureBlame.demand p.own o.held.loans) o.held.bindings ∧
    Each (CallbackSpecialize.Valid e s) vs o.calls

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
def run (p : Site) (e : Outer) (vs : List Values) (s : Signature) : Except Unit Run := do
  let a ← ((ClosureBlame.pipeline p.frame p.own).check (actuals p)).mapError fun _ => ()
  let fs ← vs.mapM (call e s)
  return ⟨a,fs⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
theorem executed (p : Site) (e : Outer) (vs : List Values) (s : Signature) (o : Run) :
    run p e vs s = .ok o ↔ Valid p e vs s o := by
  rcases o with ⟨a,fs⟩
  simp only [run,bind_ok,observed_ok,ClosureBlame.applied,
    traverse _ _ vs (fun x _ => CallbackSpecialize.called e s x),pure,Except.pure,
    Except.ok.injEq,Run.mk.injEq,Valid]
  constructor
  · rintro ⟨_,⟨h,g⟩,_,q,rfl,rfl⟩; exact ⟨h,g,q⟩
  · rintro ⟨h,g,q⟩; exact ⟨_,⟨h,g⟩,_,q,rfl,rfl⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
def stage (p : Site) (e : Outer) (vs : List Values) :=
  Stage.ofDecision (run p e vs) (Valid p e vs) (executed p e vs)

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
def pipeline (c : CallbackScope.Context) (p : Site) (e : Outer) (vs : List Values) :=
  (CallbackScope.pipeline c).thenDo (stage p e vs)

-- spec: fn.closure.type fn.closure.generic fn.closure.needs.lent
theorem passed (c : CallbackScope.Context) (p : Site) (e : Outer) (vs : List Values)
    (x : BarSyntax.Bars) (o : Run) :
    (pipeline c p e vs).check x = .ok o ↔
      ∃ s, (CallbackScope.pipeline c).valid x s ∧ Valid p e vs s o := Stage.accepts ..

-- spec: fn.closure.type fn.closure.needs.lent fn.closure.generic
theorem fixed (a : Valid p e vs s o) (b : Valid p e' ws t r) :
    o.held = r.held := by
  have l := (ClosureBlame.applied p.frame p.own (actuals p) o.held).mpr ⟨a.1,a.2.1⟩
  have g := (ClosureBlame.applied p.frame p.own (actuals p) r.held).mpr ⟨b.1,b.2.1⟩
  exact Except.ok.inj (l.symm.trans g)

-- spec: fn.closure.type fn.closure.needs.lent fn.closure.generic
theorem repeated (ok : Valid p e vs s o) :
    ClosureLifetime.run (.live o.held) (vs.map (fun _ => .invoke p.argument [])) =
      .ok (.live o.held) ∧ o.calls.length = vs.length := by
  have a := ClosureLifetime.repeated o.held (vs.map fun _ => p.argument)
  rw [List.map_map] at a
  refine ⟨a,?_⟩
  have h := ok.2.2
  clear ok a
  generalize o.calls = fs at h ⊢
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

-- spec: fn.closure.generic fn.closure.generics fn.closure.type
theorem logical_slots (scope : CallbackScope.Valid c x s)
    (ok : Valid p e vs s o) (ns : List ClosureBinders.Written)
    {i : Nat} (pos : s.params[i]? = some q) (logical : q.kind = .logical) :
    ClosureBinders.bind .closureType ns = .error () ∧
    Each (fun (v : Values) (f : Frame) => ∃ n, v.args[i]? = some n ∧
      f.args[i]? = some (n,SignatureValues.specialize e v.args q) ∧
      (f.args[i]?.map fun a => a.2.kind) = some .logical) vs o.calls := by
  refine ⟨rfl,?_⟩
  have h := ok.2.2
  clear ok
  generalize o.calls = fs at h ⊢
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    obtain ⟨n,m,g⟩ := CallbackUses.argument scope a pos
    exact .cons ⟨n,m,g,by rw [g]; exact congrArg some logical⟩ ih

end Reference.Validity.CallbackPass
