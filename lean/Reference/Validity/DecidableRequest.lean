import Reference.Validity.DecidableDerive

/-! Header formation and use of a derived decision. The schema contains
only compared data. Direct Self occurrences are represented by recur.
For other fields, resolution records dependencies and whether a
DecidableEq entry exists under the proposed generic bounds. -/
namespace Reference.Validity.DecidableRequest
open DerivedRelation DecidableMember

-- spec: gen.derive.decidable-eq
structure Field where
  uses : List Nat
  earlier : Bool
  containsSelf : Bool
  available : Bool

-- spec: gen.derive.decidable-eq
def usable (f : Field) := !f.earlier && !f.containsSelf && f.available

-- spec: gen.derive.decidable-eq
theorem usable_iff (f : Field) :
    usable f = true ↔ f.earlier = false ∧ f.containsSelf = false ∧ f.available = true := by
  simp [usable,and_assoc]

-- spec: gen.derive.decidable-eq
structure Header (ι : Type) where
  site : Site
  field : ι → Field
  selfParams : List Nat

-- spec: gen.derive.decidable-eq
structure Plan where
  site : Site
  params : List Nat

variable {ι : Type}

-- spec: gen.derive.decidable-eq
def recursive : Shape ι → Bool
  | .recur => true
  | .pair l r | .either l r => recursive l || recursive r
  | _ => false

-- spec: gen.derive.decidable-eq
inductive ContainsDirect : Shape ι → Prop where
  | self : ContainsDirect .recur
  | first : ContainsDirect l → ContainsDirect (.pair l r)
  | second : ContainsDirect r → ContainsDirect (.pair l r)
  | left : ContainsDirect l → ContainsDirect (.either l r)
  | right : ContainsDirect r → ContainsDirect (.either l r)

-- spec: gen.derive.decidable-eq
theorem direct (s : Shape ι) : recursive s = true ↔ ContainsDirect s := by
  constructor
  · induction s with
    | recur => exact fun _ => .self
    | pair _ _ l r =>
      rw [recursive,Bool.or_eq_true]
      exact fun h => h.elim (fun x => .first (l x)) (fun x => .second (r x))
    | either _ _ l r =>
      rw [recursive,Bool.or_eq_true]
      exact fun h => h.elim (fun x => .left (l x)) (fun x => .right (r x))
    | _ => simp [recursive]
  · intro h
    induction h <;> simp_all [recursive]

variable (schema : Schema ι)

-- spec: gen.derive.decidable-eq
def requirements (h : Header ι) : Plan :=
  let external := schema.root.fields.flatMap fun i => (h.field i).uses
  let own := if recursive schema.root then h.selfParams else []
  ⟨h.site,(external ++ own).eraseDups⟩

-- spec: gen.derive.decidable-eq
def Mentions (h : Header ι) (p : Nat) :=
  (∃ i, p ∈ (h.field i).uses) ∨ (ContainsDirect schema.root ∧ p ∈ h.selfParams)

-- spec: gen.derive.decidable-eq
theorem bounds (h : Header ι) (site : Site) (p : Nat) :
    (requirements schema h).site = site ∧ p ∈ (requirements schema h).params ↔
      h.site = site ∧ Mentions schema h p := by
  letI : LawfulBEq Nat := instLawfulBEq
  unfold Mentions
  rw [← direct]
  cases hrec : recursive schema.root <;>
    simp [requirements,hrec,List.mem_flatMap,schema.compared]

-- spec: gen.derive.decidable-eq
def Eligible (h : Header ι) :=
  ∀ i, (h.field i).earlier = false ∧ (h.field i).containsSelf = false ∧
    (h.field i).available = true

-- spec: gen.derive.decidable-eq
def derive (h : Header ι) : Except Unit Plan :=
  if schema.root.fields.all (fun i => usable (h.field i))
  then .ok (requirements schema h) else .error ()

-- spec: gen.derive.decidable-eq
theorem derived (h : Header ι) (p : Plan) :
    derive schema h = .ok p ↔ Eligible h ∧ p = requirements schema h := by
  have each : schema.root.fields.all (fun i => usable (h.field i)) = true ↔ Eligible h := by
    simp [List.all_eq_true,usable_iff,schema.compared,Eligible]
  unfold derive
  split
  · rename_i all
    simp [each.mp all,eq_comm]
  · rename_i bad
    simp [mt each.mpr bad]

-- spec: gen.derive.decidable-eq
theorem failed_field (xs : List ι) (p : ι → Bool) :
    xs.all p = false ↔ ∃ i, i ∈ xs ∧ ¬ p i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x with
    | false => exact iff_of_true (by simp [h]) ⟨x,.head _,by simp [h]⟩
    | true =>
      rw [List.all_cons,h,Bool.true_and,ih]
      exact ⟨fun ⟨i,mem,bad⟩ => ⟨i,.tail _ mem,bad⟩,
        fun ⟨i,mem,bad⟩ => ⟨i,(List.mem_cons.mp mem).resolve_left
          (fun eq => bad (eq.symm ▸ h)),bad⟩⟩

-- spec: gen.derive.decidable-eq
theorem rejected (h : Header ι) :
    derive schema h = .error () ↔ ∃ i, (h.field i).earlier = true ∨
      (h.field i).containsSelf = true ∨ (h.field i).available = false := by
  have bad : schema.root.fields.all (fun i => usable (h.field i)) = false ↔
      ∃ i, (h.field i).earlier = true ∨ (h.field i).containsSelf = true ∨
        (h.field i).available = false := by
    rw [failed_field]
    have why (f : Field) : ¬ usable f = true ↔
        f.earlier = true ∨ f.containsSelf = true ∨ f.available = false := by
      rcases f with ⟨_,a,b,c⟩
      cases a <;> cases b <;> cases c <;> simp [usable]
    simp [schema.compared,why]
  rw [← bad]
  unfold derive
  cases schema.root.fields.all _ <;> simp

-- spec: gen.derive.decidable-eq
def stage : Stage (Header ι) Plan Unit where
  valid h p := Eligible h ∧ p = requirements schema h
  rejects h _ := ∃ i, (h.field i).earlier = true ∨ (h.field i).containsSelf = true ∨
    (h.field i).available = false
  check := derive schema
  accepts := derived schema
  errors h _ := rejected schema h

-- spec: gen.derive.decidable-eq
theorem required (h : Header ι) (visible : Site → Nat → Bool) :
    (requirements schema h).params.all (visible (requirements schema h).site) = true ↔
      ∀ p, Mentions schema h p → visible h.site p = true := by
  have mem (p : Nat) : p ∈ (requirements schema h).params ↔ Mentions schema h p :=
    ⟨fun yes => ((bounds schema h h.site p).mp ⟨rfl,yes⟩).2,
      fun yes => ((bounds schema h h.site p).mpr ⟨rfl,yes⟩).2⟩
  simp only [List.all_eq_true,mem]
  rfl

end Reference.Validity.DecidableRequest
