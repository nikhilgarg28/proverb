import Reference.Validity.RootFrame
import Reference.Validity.RootPlace
import Reference.Validity.RootGive

/-! A global inventory includes the roots held inside fields and jobs. A move can relocate a token without changing this inventory. Discard removes one. At a trusted call, pre-existing and returned roots are tracked by kind. The declaration gate excludes new kinds, independently of the rest of its frame. -/
namespace Reference.Validity.RootHistory
open Proverb RootKind RootDuplicate RootFrame

variable {R : Type} [Charter R]

-- spec: perm.root perm.root.duplicate perm.rules
inductive Step : Context R → Context R → Prop where
  | share {op : StakePlan.Call R} {out : StakePlan.Outcome R} :
      StakeCertificate.Permitted s op out → Step ⟨s,t⟩ ⟨out.store,t⟩
  | duplicate : RootEffects.Operation t u → Step ⟨s,t⟩ ⟨s,u⟩
  | discard : Step ⟨s,l ++ .root k :: r⟩ ⟨s,l ++ r⟩
  | move : List.Perm t u → Step ⟨s,t⟩ ⟨s,u⟩

variable {x y : Context R}

-- spec: perm.root perm.root.duplicate perm.rules
theorem single (h : Step x y) (safe : StakeStore.Safe x.shares) :
    StakeStore.Safe y.shares ∧
    ∀ k, Token.root k ∈ y.tokens → Token.root k ∈ x.tokens := by
  cases h with
  | share p => exact ⟨(StakeCertificate.safe safe p).1, fun _ => id⟩
  | duplicate m => exact ⟨safe,fun k => ((RootEffects.conserves m).2 k).mp⟩
  | discard =>
    refine ⟨safe,fun k a => ?_⟩
    exact List.mem_append.mpr ((List.mem_append.mp a).imp_right (List.mem_cons_of_mem _))
  | move p => exact ⟨safe,fun _ => p.mem_iff.mpr⟩

-- spec: perm.root perm.root.duplicate perm.rules
theorem sequence (h : Steps Step x y) (safe : StakeStore.Safe x.shares) :
    StakeStore.Safe y.shares ∧
    ∀ k, Token.root k ∈ y.tokens → Token.root k ∈ x.tokens := by
  induction h with
  | refl => exact ⟨safe,fun _ => id⟩
  | next step _ ih =>
    have a := single step safe
    have b := ih a.1
    exact ⟨b.1,fun k m => a.2 k (b.2 k m)⟩

-- spec: perm.root perm.root.duplicate perm.rules
theorem provenance (h : Steps Step x y) (safe : StakeStore.Safe x.shares)
    (start : RootGrant.Valid home grants request x.tokens)
    (present : Token.root k ∈ y.tokens) : k ∈ grants := by
  have m := (sequence h safe).2 k present
  rw [start.2.2] at m
  simpa using m

-- spec: trust.import.roots.give perm.root perm.root.duplicate
theorem trusted (s : RootGive.Signature) (t : Store)
    (declared : RootGive.Allowed ⟨none,s⟩)
    (paid : ∀ k, RootGive.Input.owned k ∈ s.needs → Token.root k ∈ t)
    (out : RootGive.Returns s k) : Token.root k ∈ t :=
  paid k (declared k out)

-- spec: trust.import.roots.give perm.root perm.root.duplicate
theorem present (s : RootGive.Signature) (r : Request) (o : Result)
    (declared : RootGive.Allowed ⟨some o.returned,s⟩)
    (paid : RootDuplicate.Valid r o)
    (out : RootGive.Returns s k) : Token.root k ∈ r.store := by
  change s = RootGive.duplicate o.returned at declared
  subst s
  have eq : o.returned = k := by
    simpa [RootGive.Returns,RootGive.duplicate,RootGive.Holds] using out
  rw [← eq]
  exact List.mem_of_getElem? paid.2.1

end Reference.Validity.RootHistory
