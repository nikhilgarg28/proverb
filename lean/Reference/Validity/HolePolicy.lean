import Reference.Validity.HoleArguments
import Reference.Validity.HoleArm
import Reference.Validity.ProofExampleModel
import Reference.Validity.HoleValue
import Reference.Validity.ScopeLinear

/-! Interface of the automatic equality steps. A proposed step can
be unavailable, which is not rejection of the entire proof. Only
putting in a known value gives another reading of both goal and
facts. None of these steps mutates the enclosing environment.
Library calls and strategy steps have separate, explicit inputs. -/
namespace Reference.Validity.HolePolicy
open EquationPattern

-- spec: logic.eq.use logic.unfold.scope
inductive Ask where
  | equation (x y : Expr)
  | arguments (r : HoleArguments.Request)
  | readAt (bound : Nat → Bool) (key : Nat) (v goal : Expr)
  | arm {n : Nat} (c : Option (HoleArm.Known n)) (f : Option (HoleArm.Fact n))
  | atoms (x y : Expr)

-- spec: logic.eq.use logic.unfold.scope
inductive Effect where
  | proved (q : Expr)
  | goals (xs : List Expr)
  | also (q : Expr) (fs : List Expr)
  | fact (q : Expr)
  | sameAtom

-- spec: logic.eq.use logic.unfold.scope
def offer (fs : List Expr) : Ask → Option Effect
  | .equation x y =>
    if HoleEquation.prove fs x y then some (.proved (EquationValue.same x y)) else none
  | .arguments r => (HoleArguments.offer r).map .goals
  | .readAt bound k v g =>
    (HoleValue.alternate ⟨bound,k,v,g,fs⟩).map fun out => .also out.1 out.2
  | .arm c f => (HoleArm.readArm ⟨c,f,fs⟩).map .fact
  | .atoms x y => if x = y then some .sameAtom else none

-- spec: logic.eq.use logic.unfold.scope
def Permits (fs : List Expr) (a : Ask) (e : Effect) : Prop :=
  match a,e with
  | .equation x y,.proved q => HoleEquation.Known fs x y ∧ q = EquationValue.same x y
  | .arguments r,.goals qs => HoleArguments.Plan r qs
  | .readAt bound k v g,.also q xs => HoleValue.Reads ⟨bound,k,v,g,fs⟩ (q,xs)
  | .arm c f,.fact q => HoleArm.Available ⟨c,f,fs⟩ q
  | .atoms x y,.sameAtom => ∀ v, ScopeLinear.denote v (.atom x) = ScopeLinear.denote v (.atom y)
  | _,_ => False

-- spec: logic.eq.use logic.unfold.scope
theorem offered (fs : List Expr) (a : Ask) (e : Effect) :
    offer fs a = some e ↔ Permits fs a e := by
  cases a <;> cases e <;>
    simp [offer,Permits,Option.map_eq_some_iff,HoleArguments.offered,HoleEquation.known,
      HoleValue.read,HoleArm.available,ScopeLinear.atom_identity]
  exact fun _ => eq_comm

-- spec: logic.eq.use logic.unfold.scope
theorem absent (fs : List Expr) (a : Ask) :
    offer fs a = none ↔ ¬ ∃ e, Permits fs a e := by
  simp only [← offered]
  cases offer fs a <;> simp

-- spec: logic.eq.use logic.unfold.scope
def stage (fs : List Expr) : Stage Ask (Option Effect) Empty :=
  ⟨fun a out => match out with
    | some e => Permits fs a e
    | none => ¬ ∃ e, Permits fs a e,
    fun _ _ => False,fun a => .ok (offer fs a),
    by intro a out; cases out <;> simp [offered,absent],fun _ e => nomatch e⟩

-- spec: logic.eq.use logic.unfold.scope
theorem only_known (fs : List Expr) (a : Ask) (g : Expr) (xs : List Expr)
    (step : offer fs a = some (.also g xs)) :
    ∃ bound k v p, a = .readAt bound k v p ∧
      HoleValue.CanRead ⟨bound,k,v,p,fs⟩ ∧
      g = HoleValue.put k v p ∧ xs = fs.map (HoleValue.put k v) := by
  have allowed := (offered ..).mp step
  cases a <;> try exact False.elim allowed
  exact ⟨_,_,_,_,rfl,allowed⟩

-- spec: logic.eq.use logic.unfold.scope
theorem after_block (s u : ProofUse.State) (ts : List ProofBlock.Term)
    (path : ProofUse.Sequence s ts u) (a : Ask) :
    ∃ returned, returned.length = ts.length ∧
      offer u.facts a = offer (returned ++ s.facts) a ∧
      SignatureCall.scope u.frame = SignatureCall.scope s.frame := by
  obtain ⟨frame,qs,len,h⟩ := ProofUse.stack _ _ _ path
  exact ⟨qs,len,by rw [h],by rw [frame]⟩

-- spec: logic.eq.use logic.unfold.scope
def Premises (m : ProofUse.Model) : Ask → Prop
  | .arm c f => HoleArm.Evidence m c f
  | _ => True

-- spec: logic.eq.use logic.unfold.scope
def Justified (m : ProofUse.Model) : Ask → Effect → Prop
  | .equation x y,.proved q => q = EquationValue.same x y ∧ m.holds q
  | .arguments r,.goals qs =>
    (∀ q ∈ qs, m.holds q) → m.holds (EquationValue.same
      (HoleArguments.spine HoleArguments.Row.left r.lhs r.args)
      (HoleArguments.spine HoleArguments.Row.right r.rhs r.args))
  | .readAt _ _ _ g,.also q fs => (∀ a ∈ fs, m.holds a) ∧ (m.holds q ↔ m.holds g)
  | .arm ..,.fact q => m.holds q
  | .atoms x y,.sameAtom => m.equal x y
  | _,_ => False

-- spec: logic.eq.use logic.unfold.scope
theorem sound (m : ProofUse.Model) (fs : List Expr) (a : Ask) (e : Effect)
    (active : offer fs a = some e) (context : Premises m a)
    (prior : ∀ q ∈ fs, m.holds q) : Justified m a e := by
  have rule := (offered ..).mp active
  cases a <;> cases e <;> try exact False.elim rule
  · obtain ⟨path,rfl⟩ := rule
    exact ⟨rfl,HoleEquation.sound m fs _ _ ((HoleEquation.known ..).mpr path) prior⟩
  · exact HoleArguments.sound m _ _ ((HoleArguments.offered ..).mpr rule)
  · exact HoleValue.sound m _ _ _ ((HoleValue.read ..).mpr rule) prior
  · exact HoleArm.sound m _ _ ((HoleArm.available ..).mpr rule) context prior
  · have eq := (ScopeLinear.atom_identity ..).mp rule
    unfold Justified
    rw [eq]
    exact m.laws.refl _

-- spec: logic.eq.use logic.unfold.scope
theorem preserved (m : ProofUse.Model) (s u : ProofUse.State) (ts : List ProofBlock.Term)
    (history : ProofUse.Sequence s ts u)
    (checked : ProofUse.Supplies m s.frame (ts.flatMap ProofUse.requests))
    (prior : ∀ q ∈ s.facts, m.holds q)
    (a : Ask) (e : Effect) (context : Premises m a) (active : offer u.facts a = some e) :
    Justified m a e :=
  sound m u.facts a e active context (ProofUse.valid m s u ts history checked prior)

open ProofExampleModel (model chain call interpreted)
open EquationCases (x)
open SignatureCases (member)
open EquationValue (same)

-- spec: logic.eq.use logic.unfold.scope
theorem composed :
    let result := same (call 10 x) (call 12 x)
    let fs := [result]
    offer fs (.equation (call 12 x) (call 10 x)) =
        some (.proved (same (call 12 x) (call 10 x))) ∧
    model.holds (same (call 12 x) (call 10 x)) ∧
    offer fs (.equation (call 10 x) (call 11 x)) = none ∧
    model.holds (same (call 10 x) (call 11 x)) ∧
    offer fs (.equation (call 10 x) (call 13 x)) = none ∧
    ¬ model.holds (same (call 10 x) (call 13 x)) := by
  intro result fs
  have step : ProofUse.Sequence ⟨member,[]⟩ [chain] ⟨member,fs⟩ :=
    .next ((ProofUse.retained .sealed ..).mp rfl) .start
  have valid := preserved model _ _ _ step interpreted (by simp)
    (.equation (call 12 x) (call 10 x)) (.proved (same (call 12 x) (call 10 x))) trivial rfl
  exact ⟨rfl,valid.2,rfl,(model.identity ..).mpr rfl,rfl,ProofExampleModel.composed.2.2.1⟩

end Reference.Validity.HolePolicy
