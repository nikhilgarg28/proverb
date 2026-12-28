import Reference.Validity.OpeningFault

/-! A suggestion can refer to an accessible, relevant declared lemma,
a legal explicit implementation, or a site where the proof can be
relocated. Ordinary resolution supplies these opportunities, including
visibility at the destination. Recheck the actual opening authority
there. No suggestion carries field access or proof evidence. -/
namespace Reference.Validity.OpeningAdvice
open OpeningAccess OpeningFault CheckedBody

-- spec: logic.unfold.diagnostic
inductive Hint where
  | lemma (key : Nat)
  | implement
  | move (caller : Caller)

-- spec: logic.unfold.diagnostic
structure Options where
  lemma : Option Nat
  implementation : Bool
  destination : Option Caller

-- spec: logic.unfold.diagnostic
def Appropriate (p : Rules) (s : Site) (o : Options) : Hint → Prop
  | .lemma k => o.lemma = some k
  | .implement => o.implementation = true
  | .move c => o.destination = some c ∧ Authorized p {s with caller := c, visible := true}

-- spec: logic.unfold.diagnostic
def reasons : List Reason :=
  [.receiver,.ancestry,.contractOnly,.inherited,.impure,.unavailable]

-- spec: logic.unfold.diagnostic
def first (p : Rules) (s : Site) (order : List Reason) :=
  (Reason.visibility :: order).find? (fails p s)

-- spec: logic.unfold.diagnostic
theorem silent (p : Rules) (s : Site) (order : List Reason) (all : order.Perm reasons) :
    first p s order = .none ↔ Authorized p s := by
  simp only [first,List.find?_eq_none,failed,clear]
  constructor
  · intro absent r
    apply absent
    rw [List.mem_cons,all.mem_iff]
    cases r <;> simp [reasons]
  · exact fun no r _ => no r

-- spec: logic.unfold.diagnostic
theorem selected (p : Rules) (s : Site) (order : List Reason) (r : Reason) :
    first p s order = some r ↔ Fails p s r ∧
      ∃ before after, Reason.visibility :: order = before ++ r :: after ∧
        ∀ u ∈ before, ¬ Fails p s u := by
  simp only [first,List.find?_eq_some_iff_append,Bool.not_eq_true',← Bool.not_eq_true,failed]

-- spec: logic.unfold.diagnostic
def hints (p : Rules) (s : Site) (o : Options) : List Hint :=
  o.lemma.toList.map Hint.lemma ++ (if o.implementation then [.implement] else []) ++
    (o.destination.toList.filter fun c =>
      (first p {s with caller := c, visible := true} reasons).isNone).map Hint.move

-- spec: logic.unfold.diagnostic
theorem suggested (p : Rules) (s : Site) (o : Options) (h : Hint) :
    h ∈ hints p s o ↔ Appropriate p s o h := by
  have ok (c : Caller) :
      first p {s with caller := c, visible := true} reasons = .none ↔
      Authorized p {s with caller := c, visible := true} := silent _ _ _ (.refl _)
  cases h <;> cases he : o.implementation <;>
    simp [hints,Appropriate,he,Option.isNone_iff_eq_none,ok]

end Reference.Validity.OpeningAdvice
