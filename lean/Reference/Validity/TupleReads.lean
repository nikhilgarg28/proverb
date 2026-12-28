import Reference.Validity.TupleFields
import Reference.Validity.SignatureValues

/-! The ordinary type judgment marks each free occurrence with its
resolved root and whether it is under final!. Keep those marks when
checking the kind of the enclosing result part, even inside a type
argument. Only the underlying root participates in lexical scope. -/
namespace Reference.Validity.TupleReads
open SignatureRows SignatureRefs
open VersionRead (Tree refs subst)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
structure Use where
  root : Root
  final : Bool

-- spec: types.tuple.dependent fn.contract.final
abbrev Field := Part Use

-- spec: types.tuple.dependent
def base (x : Field) : Slot := ⟨x.mode,x.kind,subst Use.root x.type⟩

-- spec: types.tuple.dependent
def plain (x : Slot) : Field := ⟨x.mode,x.kind,subst (fun r => ⟨r,false⟩) x.type⟩

-- spec: types.tuple.dependent
theorem plain_base (x : Slot) : base (plain x) = x := by
  rcases x with ⟨m,k,t⟩
  simp only [base,plain,VersionRead.compose,Part.mk.injEq,true_and]
  induction t <;> simp_all [VersionRead.subst]

-- spec: types.tuple.dependent
theorem roots (t : Tree Use) (r : Root) :
    r ∈ refs (subst Use.root t) ↔ ∃ u ∈ refs t, u.root = r := by
  induction t with
  | rigid => simp [VersionRead.subst,VersionRead.refs]
  | ref => simp [VersionRead.subst,VersionRead.refs,eq_comm]
  | app _ _ l g =>
    simp only [VersionRead.subst,VersionRead.refs,List.mem_append,l,g,or_and_right,exists_or]

-- spec: types.tuple.dependent types.struct.dependent
theorem earlier {xs : List Field} {u : Use} (h : Binds s i rows (xs.map base)) (prior : Earlier i s)
    {j : Nat} (pos : xs[j]? = some x) (m : u ∈ refs x.type) (e : u.root = .slot k) : k < i+j := by
  have p : (xs.map base)[j]? = some (base x) := by rw [List.getElem?_map,pos]; rfl
  exact before h prior p ((roots _ _).mpr ⟨_,m,e⟩)

-- spec: types.tuple.dependent
inductive Source where
  | logical | parameter | immutable | mutableLocal | mutableParam
  deriving DecidableEq

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
inductive Site where
  | ordinary | result | gives
  deriving DecidableEq

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def allows : Site → Kind → Bool
  | .ordinary,_ => false
  | .result,.proof | .result,.permission | .gives,_ => true
  | .result,_ => false

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def FinalSite (site : Site) (k : Kind) :=
  site = .gives ∨ (site = .result ∧ (k = .proof ∨ k = .permission))

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem allowed (site : Site) (k : Kind) : allows site k = true ↔ FinalSite site k := by
  cases site <;> cases k <;> simp [allows,FinalSite]

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
structure Env where
  site : Site
  source : Nat → Source

variable (e : Env) (pre : List Field) (k : Kind)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def legal : Use → Bool
  | ⟨.outer n,false⟩ => e.source n != .mutableLocal &&
      (e.source n != .mutableParam || e.site != .ordinary)
  | ⟨.outer n,true⟩ => allows e.site k && e.source n == .mutableParam
  | ⟨.slot i,false⟩ => i < pre.length
  | ⟨.slot i,true⟩ => allows e.site k && pre[i]?.map Part.mode == some .write

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
inductive Permitted : Use → Prop where
  | outer : e.source n ≠ .mutableLocal → (e.source n = .mutableParam → e.site ≠ .ordinary) →
      Permitted ⟨.outer n,false⟩
  | earlier : i < pre.length → Permitted ⟨.slot i,false⟩
  | returned : FinalSite e.site k → e.source n = .mutableParam → Permitted ⟨.outer n,true⟩
  | released : FinalSite e.site k → pre[i]? = some x → x.mode = .write →
      Permitted ⟨.slot i,true⟩

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem permitted (u : Use) : legal e pre k u = true ↔ Permitted e pre k u := by
  constructor
  · rcases u with ⟨n|i,_|_⟩ <;>
      simp only [legal,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,allowed,decide_eq_true_eq]
    · rintro ⟨a,b⟩; exact .outer a (fun h => b.resolve_left (fun ne => ne h))
    · rintro ⟨a,b⟩; exact .returned a b
    · exact Permitted.earlier
    · rintro ⟨a,b⟩
      obtain ⟨_,p,q⟩ := Option.map_eq_some_iff.mp b
      exact .released a p q
  · intro h
    cases h with
    | outer a b =>
      simp only [legal,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
      refine ⟨a,?_⟩
      by_cases h : e.site = .ordinary
      · exact .inl (fun c => b c h)
      · exact .inr h
    | earlier h => simp [legal,h]
    | returned h g => simp [legal,allowed,h,g]
    | released h p q => simp [legal,allowed,h,p,q]

end Reference.Validity.TupleReads
