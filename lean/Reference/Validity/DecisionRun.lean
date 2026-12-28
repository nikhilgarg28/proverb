import Reference.Validity.DecisionInput

/-! Interpret a selected decision using the operands at one invocation.
All conditionals eliminate proofs only into further proofs or to rule
out an impossible branch. Method bodies come from the ordinary resolved
environment, never from a choice of a proof of decidability. -/
namespace Reference.Validity.DecisionRun
open DecisionAtom DecisionForm DecisionScan DecisionInput DecisionLogic DecisionFact
open Reference.Validity.Equivalence (ExactLaws)
variable {r : Resolve} {ctx : Scope} {f : Form} {i t : Nat}

-- spec: logic.decide.decider gen.std.decidable-eq
def compare {A : Type} (x y : A) (rel : A → A → Prop) (op : Equality)
    (lookup : (r i ctx).context.entry t = true → DecidableMember.Entry A)
    (law : (r i ctx).context.exactLaw t = true → ExactLaws rel)
    (ok : Checked r ctx (.comparison i t op)) :
    Decision (DecisionPrimitive.Meaning rel x y op) :=
  let haveEntry : (r i ctx).context.entry t = true := by
    obtain ⟨_,_,app⟩ := ok
    cases op <;> exact app.1
  let exactIf : needsExact op = true → ExactLaws rel := by
    obtain ⟨_,_,app⟩ := ok
    cases op <;> intro yes
    · contradiction
    · contradiction
    · exact law app.2.1
    · exact law app.2.1
  ⟨_,DecisionPrimitive.opaque_law (lookup haveEntry) rel x y op exactIf⟩

-- spec: logic.decide.decider logic.decide.fn
def invoke {X : Type} (m : DecisionCall.Meaning X) (s : DecisionHeader.Signature) (x : X)
    (facts : m.facts x = (r i ctx).context.facts) (law : DecisionCall.Correct m s)
    (ok : Checked r ctx (.call i (some s))) : Decision (m.claim s.owner x) :=
  DecisionCall.invoke m s law x s.code (by
    obtain ⟨_,_,sig,hs,yes,_⟩ := ok
    cases hs
    rw [facts]
    exact (DecisionCall.selected ..).mpr ⟨s,rfl,yes,rfl⟩)

-- spec: logic.decide.decider logic.decide.range
def limit (c : RangeBound.Conjunction) (ok : Checked r ctx (.universal i (.nat c) f)) :
    { k // RangeBound.First (RangeBound.flatten c) k } :=
  match h : RangeBound.find (RangeBound.flatten c) with
  | some cut => ⟨cut,(RangeBound.selected ..).mp h⟩
  | none => False.elim (by
    obtain ⟨_,_,d,k,eq,first,_⟩ := ok.1
    cases eq
    rw [(RangeBound.selected ..).mpr first] at h
    contradiction)

-- spec: logic.decide.decider logic.decide.range
def atCall (c current : RangeBound.Conjunction)
    (same : shape (RangeBound.flatten c) = shape (RangeBound.flatten current))
    (ok : Checked r ctx (.universal i (.nat c) f)) :
    { k // RangeBound.First (RangeBound.flatten current) k ∧
      k.before.length = (limit c ok).val.before.length } :=
  let eq := position _ _ same
  match h : RangeBound.find (RangeBound.flatten current) with
  | some cut => ⟨cut,(RangeBound.selected ..).mp h,by
      rw [(RangeBound.selected ..).mpr (limit c ok).property,h] at eq
      exact Option.some.inj eq.symm⟩
  | none => False.elim (by
      rw [(RangeBound.selected ..).mpr (limit c ok).property,h] at eq
      contradiction)

-- spec: logic.decide.decider
def run {ctx : Scope} {f : Form} {P : Prop} (term : Term r ctx f P) (ok : Checked r ctx f) : Decision P :=
  match term with
  | .boolean b | .pattern b => boolean b
  | .numbers _ x y op tail => ⟨_,DecisionPrimitive.linked x ((op,y) :: tail)⟩
  | .bits x y op => ⟨DecisionPrimitive.bits x y op,by
      have law := DecisionPrimitive.booleans x y
      cases op
      · exact law.1
      · exact law.2.2.1
      · exact law.2.1
      · exact law.2.2.2⟩
  | .opaqueEq x y rel op lookup law => compare x y rel op lookup law ok
  | .call m s x facts law => invoke m s x facts law ok
  | .guarded b R guard => conjunction (boolean b) R (fun h => run (guard h) ok.2)
  | .neg p => negate (run p ok)
  | .and p R q => conjunction (run p ok.1) R (fun h => run (q h) ok.2)
  | .implies p R q => implication (run p ok.1) R (fun h => run (q h) ok.2)
  | .or p R q => disjunction (run p ok.1) R (fun h => run (q h) ok.2)
  | .iff p q => iffBit (run p ok.1) (run q ok.2)
  | .branch b R yes no =>
    if h : b = true then h.symm ▸ run (yes h) ok.1
    else
      have hb := Bool.eq_false_iff.mpr h
      hb.symm ▸ run (no hb) ok.2
  | .left p => run p ok.1
  | .right p => run p ok.2
  | .arm p | .block p | .unfolded p => run p ok
  | .universal c current same q body =>
    let k := atCall c current same ok
    RangeRun.decideRange current q k.val k.property.1
      (fun j => run (body k.val k.property.1 j) ok.2)
  | .transport p eq =>
    let d := run p ok
    ⟨d.result,d.correct.trans eq⟩
  | .unavailable no => (no ok).elim
termination_by structural term

-- spec: logic.decide.decider gen.std.decidable-eq
theorem identity_call {A : Type} (x y : A) (rel : A → A → Prop)
    (lookup : (r i ctx).context.entry t = true → DecidableMember.Entry A)
    (law : (r i ctx).context.exactLaw t = true → ExactLaws rel)
    (ok : Checked r ctx (.comparison i t .identity)) (visible : (r i ctx).context.entry t = true) :
    (compare x y rel .identity lookup law ok).result = (lookup visible).same x y := rfl

-- spec: logic.decide.decider logic.decide.fn
theorem method {X : Type} (m : DecisionCall.Meaning X) (s : DecisionHeader.Signature) (x : X)
    (facts : m.facts x = (r i ctx).context.facts) (law : DecisionCall.Correct m s)
    (ok : Checked r ctx (.call i (some s))) :
    (invoke m s x facts law ok).result = m.value s.code x ∧
      (m.value s.code x = true ↔ m.claim s.owner x) :=
  ⟨rfl,(invoke m s x facts law ok).correct⟩

-- spec: logic.decide.decider logic.decide.range
theorem first (c : RangeBound.Conjunction) (ok : Checked r ctx (.universal i (.nat c) f)) :
    RangePlan.select (.nat c) = .ok (limit c ok).val :=
  (RangePlan.chosen ..).mpr ⟨c,rfl,(limit c ok).property⟩

-- spec: logic.decide.decider logic.decide.forms
theorem agree {P Q : Prop} (p : Term r ctx f P) (ok : Checked r ctx f)
    {s : Resolve} {a : Scope} {g : Form} (q : Term s a g Q) (yes : Checked s a g)
    (equiv : P ↔ Q) : (run p ok).result = (run q yes).result :=
  Bool.eq_iff_iff.mpr ((run p ok).correct.trans (equiv.trans (run q yes).correct.symm))

end Reference.Validity.DecisionRun
