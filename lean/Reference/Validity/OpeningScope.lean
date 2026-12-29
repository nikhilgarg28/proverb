import Reference.Validity.VisibleOpening

/-! A resolved written use supplies an accessible path separately from
the effective visibility of the selected declaration. Receiving an
equation or an exported lemma adds a logical fact only. -/
namespace Reference.Validity.OpeningScope
open OpeningIdentity OpeningAccess OpeningAudience OpeningRecord VisibleOpening PublishedOpening EquationPattern

-- spec: logic.unfold.privacy mod.vis.fields
inductive Position where
  | field | literal | pattern | method | helper

-- spec: logic.unfold.privacy mod.vis.fields
structure Written where
  position : Position
  id : Nat
  reachable : Bool

-- spec: logic.unfold.privacy
inductive Fact where
  | equation (o : Receipt)
  | lemma (id : Nat) (law : Interface)

-- spec: logic.unfold.privacy mod.vis.fields
structure Scope where
  caller : Caller
  policy : Policy
  facts : List Fact

-- spec: logic.unfold.privacy mod.vis.fields
def canWrite (s : Scope) (w : Written) :=
  w.reachable && access (s.policy (.name w.id)) s.caller.home

-- spec: logic.unfold.privacy mod.vis.fields
theorem written (s : Scope) (w : Written) :
    canWrite s w = true ↔
      w.reachable = true ∧ Admits (s.policy (.name w.id)) s.caller.home := by
  rw [canWrite,Bool.and_eq_true,accessible]

-- spec: logic.unfold.privacy mod.vis.fields
def writtenStage (s : Scope) : Stage Written Nat Unit where
  valid w id := w.reachable = true ∧ Admits (s.policy (.name w.id)) s.caller.home ∧ id = w.id
  rejects w _ := ¬ (w.reachable = true ∧ Admits (s.policy (.name w.id)) s.caller.home)
  check w := if canWrite s w then .ok w.id else .error ()
  accepts w id := by
    rw [← and_assoc,← written]
    cases canWrite s w <;> simp [eq_comm]
  errors w _ := by rw [← written]; cases canWrite s w <;> simp

-- spec: logic.unfold.privacy
inductive RequestAt where
  | definition (reachable : Bool) (r : Request)
  | lemma (reachable : Bool) (id : Nat) (published : Interface)

-- spec: logic.unfold.privacy
def obtainFact (s : Scope) : RequestAt → Except Unit Fact
  | .definition path r =>
    if canWrite s ⟨.helper,r.id,path⟩ then
      (issue s.caller r).map Fact.equation
    else .error ()
  | .lemma path id law =>
    if canWrite s ⟨.method,id,path⟩ then .ok (.lemma id law) else .error ()

-- spec: logic.unfold.privacy
def Obtains (s : Scope) (q : RequestAt) (f : Fact) :=
  match q with
  | .definition path r =>
    path = true ∧ Admits (s.policy (.name r.id)) s.caller.home ∧
      ∃ o, OpeningRecord.Valid s.caller r o ∧ f = Fact.equation o
  | .lemma path id law =>
    path = true ∧ Admits (s.policy (.name id)) s.caller.home ∧ f = Fact.lemma id law

-- spec: logic.unfold.privacy
theorem obtained (s : Scope) (q : RequestAt) (f : Fact) :
    obtainFact s q = .ok f ↔ Obtains s q f := by
  cases q with
  | lemma path id law =>
    simp only [obtainFact,Obtains]
    split <;> rename_i h <;> rw [written] at h <;> dsimp only at h
    · simp [h.1,h.2,eq_comm]
    · exact iff_of_false (by simp) (fun u => h ⟨u.1,u.2.1⟩)
  | definition path r =>
    simp only [obtainFact,Obtains,← recorded]
    split <;> rename_i h <;> rw [written] at h <;> dsimp only at h
    · cases issue s.caller r <;> simp [h.1,h.2,Except.map,eq_comm]
    · exact iff_of_false (by simp) (fun u => h ⟨u.1,u.2.1⟩)

-- spec: logic.unfold.privacy
def extend (s : Scope) (f : Fact) := {s with facts := f :: s.facts}

-- spec: logic.unfold.privacy
def acquire (s : Scope) (q : RequestAt) := (obtainFact s q).map (extend s)

-- spec: logic.unfold.privacy
def Learns (s : Scope) (q : RequestAt) (out : Scope) :=
  ∃ f, Obtains s q f ∧ out = ⟨s.caller,s.policy,f :: s.facts⟩

-- spec: logic.unfold.privacy
theorem learned (s : Scope) (q : RequestAt) (out : Scope) :
    acquire s q = .ok out ↔ Learns s q out := by
  simp only [acquire,Learns,← obtained]
  cases obtainFact s q <;> simp [Except.map,extend,eq_comm]

-- spec: logic.unfold.privacy
def stage (s : Scope) : Stage RequestAt Scope Unit :=
  Stage.ofDecision (acquire s) (Learns s) (learned s)

-- spec: logic.unfold.privacy
inductive Trace : Scope → Scope → Prop where
  | same : Trace s s
  | next : Trace s t → Learns t q u → Trace s u

-- spec: logic.unfold.privacy
theorem unchanged (s t : Scope) (path : Trace s t) : t.caller = s.caller ∧ t.policy = s.policy := by
  induction path with
  | same => exact ⟨rfl,rfl⟩
  | next _ h ih =>
    obtain ⟨_,_,rfl⟩ := h
    exact ih

-- spec: logic.unfold.privacy mod.vis.fields
theorem no_widening (s t : Scope) (path : Trace s t) (w : Written) :
    canWrite t w = canWrite s w := by
  obtain ⟨c,p⟩ := unchanged s t path
  rw [canWrite,c,p,canWrite]

-- spec: logic.unfold.privacy
theorem no_authority (s t : Scope) (path : Trace s t) (q : RequestAt) :
    obtainFact t q = obtainFact s q := by
  cases q <;> simp only [obtainFact,no_widening s t path,(unchanged s t path).1]

-- spec: logic.unfold.privacy
theorem hidden (s t : Scope) (path : Trace s t) (r : Request)
    (privateAt : ¬ Admits (s.policy (.name r.id)) s.caller.home) (reachable : Bool) :
    obtainFact t (.definition reachable r) = .error () := by
  rw [no_authority s t path,obtainFact]
  have no : canWrite s ⟨.helper,r.id,reachable⟩ ≠ true :=
    fun yes => privateAt ((written ..).mp yes).2
  rw [ite_eq_right no]

-- spec: logic.unfold.privacy logic.strategy.names
def grant (s : Scope) (p : NameGrant.Path) :=
  NameGrant.issue s.caller {p with callable := canWrite s ⟨.helper,p.key,p.callable⟩}

-- spec: logic.unfold.privacy logic.strategy.names
theorem grant_iff (s : Scope) (p : NameGrant.Path) (u : NameGrant.Grant) :
    grant s p = some u ↔ NameGrant.Valid s.caller p u ∧
      Admits (s.policy (.name p.key)) s.caller.home := by
  rw [grant,NameGrant.issued]
  simp only [NameGrant.Valid,written]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

-- spec: logic.unfold.privacy logic.strategy.names
theorem no_grants (s t : Scope) (path : Trace s t) (p : NameGrant.Path) :
    grant t p = grant s p := by
  rw [grant,grant,no_widening s t path,(unchanged s t path).1]

-- spec: logic.unfold.privacy logic.unfold.signature mod.vis.signature
theorem exported (s : Scope) (id : Nat) (a : Audience) (signature : Fragment)
    (law : Interface) (ok : inspect s.policy a signature = .ok law)
    (audience : includes a s.caller.home) (usable : Admits (s.policy (.name id)) s.caller.home) :
    acquire s (.lemma true id law) = .ok (extend s (.lemma id law)) ∧
      ∀ k, Mentions k law.signature → Admits (s.policy k) s.caller.home := by
  obtain ⟨_,_,_,safe⟩ := (exposed ..).mp ok
  exact ⟨(learned ..).mpr ⟨_,⟨rfl,usable,rfl⟩,rfl⟩,fun k m => safe k m _ audience⟩

end Reference.Validity.OpeningScope
