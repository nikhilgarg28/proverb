import Machine
import Proverb.Ledger

/- Generic proof layer. The spike reuses the repository's five laws under
   the name StakeRules. Each development fixes one Corp as the issuer. -/
namespace Proof
open Native
abbrev StakeRules := Proverb.Charter
open Proverb.Charter
variable {R : Type} [StakeRules R]

/-- Library choice of the record carried by the interpretation and the
    rule relating that record to the outstanding aggregate Stake. -/
structure Corp (R : Type) [StakeRules R] where
  permits : R → Ptr → Access → Prop
  inherits : ∀ x y i a, valid (join x y) → permits x i a → permits (join x y) i a
  separate : ∀ x y i a b, valid (join x y) → permits x i a → permits y i b →
    Access.together a b
  Record : Type
  interpret : Memory → Record
  balanced : Record → R → Prop
  lawful : ∀ a p, balanced a p → valid p

/-- Pure exchange has no machine effect. Preserve every compatible outside
    Share and the same authoritative record. -/
def Exchange (C : Corp R) (p q : R) :=
  ∀ a f, C.balanced a (join p f) → C.balanced a (join q f)

theorem exchangeFrame {C : Corp R} {p q : R} (h : Exchange C p q) (x : R) :
    Exchange C (join p x) (join q x) := by
  intro a f ok
  rw [assoc] at ok ⊢
  exact h _ _ ok

abbrev Fits (C : Corp R) (m : Memory) (p : R) := C.balanced (C.interpret m) p

/-- The step proof has to establish a real result from exec, including
    all effects, with precisely the same external holdings f. -/
def Triple (C : Corp R) (p : R) (op : Op) (Q : Reply op → R → Prop) :=
  ∀ m f, Fits C m (join p f) →
    ∃ v t q, exec m op = some (v,t) ∧ Fits C t (join q f) ∧ Q v q

theorem frame {C : Corp R} {p : R} {op : Op} {Q : Reply op → R → Prop}
    (h : Triple C p op Q) (x : R) :
    Triple C (join p x) op (fun v q => ∃ r, Q v r ∧ q = join r x) := by
  intro m f ok
  rw [assoc] at ok
  obtain ⟨v,t,r,e,b,post⟩ := h m _ ok
  exact ⟨v,t,join r x,e,by rwa [assoc],r,post,rfl⟩

def CanIssue (C : Corp R) (p : R) (op : Op) :=
  match touch op with
  | none => True
  | some (i,a) => C.permits p i a

abbrev Post (R : Type) := Word → R → Prop

/-- In a fork each child proves its own postcondition. Only the join
    continuation can spend the combined result. No concurrent primitive
    can inspect another thread's local state. -/
inductive Checks (C : Corp R) : R → Code → Post R → Prop where
  | done {v p Q} : Q v p → Checks C p (.done v) Q
  | call {p op k Q} {P : Reply op → R → Prop} :
      CanIssue C p op → Triple C p op P → (∀ v q, P v q → Checks C q (k v) Q) →
      Checks C p (.call op k) Q
  | fork {p a b l r k Q} {L H : Post R} :
      p = join a b → Checks C a l L → Checks C b r H →
      (∀ x y s t, L x s → H y t → Checks C (join s t) (k x y) Q) →
      Checks C p (.fork l r k) Q

variable {C : Corp R} {p : R} {Q : Post R}

/-- A permitted instruction cannot fail even if the frame is an entire
    nested thread tree. The other child keeps its exact input Share. -/
theorem preserve {s t : MachineState} (step : Step s t) :
    ∀ {p : R} {f : R}, Checks C p s.threads Q → Fits C s.mem (join p f) →
      ∃ q, Checks C q t.threads Q ∧ Fits C t.mem (join q f) := by
  induction step generalizing Q with
  | instr m op k =>
    intro p f checked ok
    cases checked with
    | call _ h cont =>
      obtain ⟨v,u,q,e,b,post⟩ := h m f ok
      simp only [resume,e]
      exact ⟨q,cont v q post,b⟩
  | left _ ih =>
    intro p f checked ok
    cases checked with
    | @fork _ a b _ _ _ _ _ _ e l r k =>
      subst p
      rw [assoc] at ok
      obtain ⟨q,l',b'⟩ := ih l ok
      exact ⟨join q b,.fork rfl l' r k,by rwa [assoc]⟩
  | right _ ih =>
    intro p f checked ok
    cases checked with
    | @fork _ a b _ _ _ _ _ _ e l r k =>
      subst p
      rw [comm a b,assoc] at ok
      obtain ⟨q,r',b'⟩ := ih r ok
      exact ⟨join a q,.fork rfl l r' k,by rwa [comm a q,assoc]⟩
  | join m x y k =>
    intro p f checked ok
    cases checked with
    | fork e l r cont =>
      subst p
      cases l with
      | done lp =>
        cases r with
        | done rp => exact ⟨_,cont x y _ _ lp rp,ok⟩

/-- Includes every finite prefix, regardless of scheduler choices. -/
theorem reachable {s t : MachineState} {f : R} (h : Steps s t)
    (c : Checks C p s.threads Q) (ok : Fits C s.mem (join p f)) :
    ∃ q, Checks C q t.threads Q ∧ Fits C t.mem (join q f) := by
  induction h generalizing p with
  | refl => exact ⟨_,c,ok⟩
  | next step _ ih =>
    obtain ⟨q,c',b⟩ := preserve step c ok
    exact ih c' b

def Clean : Code → Prop
  | .fault => False
  | .fork l r _ => Clean l ∧ Clean r
  | _ => True

theorem noFault {c : Code} (h : Checks C p c Q) : Clean c := by
  induction h with
  | done | call => trivial
  | fork _ _ _ _ il ir _ => exact ⟨il,ir⟩

theorem progress {c : Code} (h : Checks C p c Q) (m : Memory) :
    (∃ v, c = .done v ∧ Q v p) ∨ ∃ t, Step ⟨m,c⟩ t := by
  induction h with
  | done post => exact .inl ⟨_,rfl,post⟩
  | call => exact .inr ⟨_,.instr ..⟩
  | fork _ _ _ _ il ir _ =>
    right
    rcases il with ⟨x,rfl,_⟩ | ⟨⟨_,_⟩,l⟩
    · rcases ir with ⟨y,rfl,_⟩ | ⟨⟨_,_⟩,r⟩
      · exact ⟨_,.join ..⟩
      · exact ⟨_,.right r⟩
    · exact ⟨_,.left l⟩

theorem readyAllowed {c : Code} (h : Checks C p c Q) (ok : valid p)
    {i : Ptr} {a : Access} (r : Ready c i a) : C.permits p i a := by
  induction r generalizing p Q with
  | call eq =>
    cases h with
    | call issue _ _ => simpa [CanIssue,eq] using issue
  | left _ ih =>
    cases h with
    | fork e l _ _ =>
      subst p
      exact C.inherits _ _ _ _ ok (ih l (valid_part _ _ ok))
  | right _ ih =>
    cases h with
    | fork e _ r _ =>
      subst p
      rw [comm] at ok ⊢
      exact C.inherits _ _ _ _ ok (ih r (valid_part _ _ ok))

theorem raceFree {c : Code} (h : Checks C p c Q) (ok : valid p) : RaceFree c := by
  induction h with
  | done | call => trivial
  | @fork root a b _ _ _ _ _ _ e l r _ il ir _ =>
    subst root
    have va := valid_part a b ok
    have vb := valid_part b a (by rwa [comm])
    exact ⟨il va,ir vb,fun i x y u v =>
      C.separate a b i x y ok (readyAllowed l va u) (readyAllowed r vb v)⟩

/-- Every scheduler prefix is clean, has no conflicting enabled pair and
    either has a next step or satisfies the promised return condition. -/
theorem safety {s t : MachineState} {f : R} (h : Steps s t)
    (c : Checks C p s.threads Q) (ok : Fits C s.mem (join p f)) :
    Clean t.threads ∧ RaceFree t.threads ∧
    ((∃ v q, t.threads = .done v ∧ Q v q ∧ Fits C t.mem (join q f)) ∨ ∃ u, Step t u) := by
  obtain ⟨q,cq,b⟩ := reachable h c ok
  refine ⟨noFault cq,raceFree cq (valid_part q f (C.lawful _ _ b)),?_⟩
  rcases progress cq t.mem with ⟨v,e,post⟩ | next
  · exact .inl ⟨v,q,e,post,b⟩
  · exact .inr next

end Proof
