import Gate
/- The erasure and induction follow the earlier Corp spike. Here each call
   has to survive every response of the weak-memory environment. -/
namespace Safe
open Source
inductive Code where
  | done (v : Word)
  | fault
  | call (p : Ptr) (op : Op) (next : Word → Code)
  | fence (o : FenceOrder) (next : Code)
  | fork (left right : Code) (join : Word → Word → Code)

structure MachineState where
  mem : Mem
  threads : Code

def resume (m : Mem) (p : Ptr) (op : Op) (k : Word → Code) (u : Word) : MachineState :=
  match raw m p op u with
  | some (v,m') => ⟨m',k v⟩
  | none => ⟨m,.fault⟩

inductive Step : MachineState → MachineState → Prop where
  | instr (m p op k u) : Step ⟨m,.call p op k⟩ (resume m p op k u)
  | fence (m o k) : Step ⟨m,.fence o k⟩ ⟨m,k⟩
  | left {m m' l l' r k} : Step ⟨m,l⟩ ⟨m',l'⟩ →
      Step ⟨m,.fork l r k⟩ ⟨m',.fork l' r k⟩
  | right {m m' l r r' k} : Step ⟨m,r⟩ ⟨m',r'⟩ →
      Step ⟨m,.fork l r k⟩ ⟨m',.fork l r' k⟩
  | join (m a b k) : Step ⟨m,.fork (.done a) (.done b) k⟩ ⟨m,k a b⟩

inductive Steps : MachineState → MachineState → Prop where
  | refl (s) : Steps s s
  | next {s t u} : Step s t → Steps t u → Steps s u

abbrev Post := Word → Wallet → Prop
inductive Checks : Wallet → Code → Post → Prop where
  | done {v p Q} : Q v p → Checks p (.done v) Q
  | call {s p op k Q} :
      (∀ u, ∃ v t, issue s p op u = some (v,t)) →
      (∀ u v t, issue s p op u = some (v,t) → Checks t (k v) Q) →
      Checks s (.call p op k) Q
  | fence {p o c Q} : Checks p c Q → Checks p (.fence o c) Q
  | fork {p a b l r k Q} {L H : Post} :
      p = join a b → Checks a l L → Checks b r H →
      (∀ x y s t, L x s → H y t → Checks (join s t) (k x y) Q) →
      Checks p (.fork l r k) Q

def valid (s : Wallet) := ∀ k, s k ≠ .clash
theorem swapJoin (a b) : join a b = join b a := funext fun _ => comm _ _
theorem group (a b c) : join (join a b) c = join a (join b c) :=
  funext fun _ => assoc _ _ _
theorem part (a b) (h : valid (join a b)) : valid a := by
  intro k bad
  apply h k
  unfold join; rw [bad]; cases b k <;> rfl

def permits (s : Share) (a : Op) : Prop :=
  (∃ c, s = .full c) ∨
  ∃ c, s = .half c ∧ a.shared ∧ (∃ v, observe 0 c a = some v)

theorem issued {s p a v t} (h : issue s p a 0 = some (v,t)) : permits (s p.block) a := by
  by_cases off : p.byteOffset = 0
  · cases e : s p.block with
    | full c => exact .inl ⟨_,rfl⟩
    | half c =>
      by_cases sh : a.shared = true
      · cases ev : observe 0 c a with
        | none => simp only [issue,off,e,checkCell,sh,perform,ev] at h; contradiction
        | some val => exact .inr ⟨_,rfl,sh,_,ev⟩
      simp [issue,off,e,checkCell,sh] at h
    | unit | clash => simp [issue,off,e,checkCell] at h
  simp [issue,off] at h

theorem inheritPermit {s t op} (h : combine s t ≠ .clash) (a : permits s op) :
    permits (combine s t) op := by
  rcases a with ⟨c,rfl⟩|⟨c,rfl,sh,o⟩
  · cases t <;> try contradiction
    exact .inl ⟨_,rfl⟩
  cases t <;> try contradiction
  · exact .inr ⟨_,rfl,sh,o⟩
  simp [combine] at h
  exact .inl ⟨c,by simp [combine,h]⟩

def together (a b : Op) := a.shared ∧ b.shared ∧ (a.ordinaryRead ↔ b.ordinaryRead)
theorem mode {c a v} (e : observe 0 c a = some v) : a.ordinaryRead ↔ c ≠ .atomic := by
  cases c with
  | fresh | dead | vacant => cases e
  | plain w =>
    have h : a.ordinaryRead := by
      cases a <;> first | rfl | cases e
    exact ⟨fun _ h => (by cases h), fun _ => h⟩
  | atomic =>
    constructor
    · intro h; cases a <;> simp [Op.ordinaryRead] at h; cases e
    exact fun h => (h rfl).elim

theorem separate {s t a b} (h : combine s t ≠ .clash)
    (x : permits s a) (y : permits t b) : together a b := by
  rcases x with ⟨c,rfl⟩|⟨c,rfl,sh,u,o⟩ <;>
    rcases y with ⟨d,rfl⟩|⟨d,rfl,sh',v,o'⟩ <;> try contradiction
  simp [combine] at h; subst d
  exact ⟨sh,sh',(mode o).trans (mode o').symm⟩

inductive Ready : Code → Nat → Op → Prop where
  | call {p : Ptr} {op k} : Ready (.call p op k) p.block op
  | left {x y k p a} : Ready x p a → Ready (.fork x y k) p a
  | right {x y k p a} : Ready y p a → Ready (.fork x y k) p a

def RaceFree : Code → Prop
  | .fork x y _ => RaceFree x ∧ RaceFree y ∧
      ∀ i a b, Ready x i a → Ready y i b → together a b
  | _ => True

variable {p : Wallet} {Q : Post}
theorem preserve {s t : MachineState} (step : Step s t) :
    ∀ {p : Wallet} {f : Wallet}, Checks p s.threads Q → balance s.mem (join p f) →
      ∃ q, Checks q t.threads Q ∧ balance t.mem (join q f) := by
  induction step generalizing Q with
  | instr m ptr op k u =>
    intro p f checked ok
    cases checked with
    | call h next =>
      obtain ⟨v,q,e⟩ := h u
      have cont := next u v q e
      obtain ⟨_,m',ex,b⟩ := sound ok e
      simp only [resume,ex]
      exact ⟨q,cont,b⟩
  | fence =>
    intro p f checked ok
    cases checked with
    | fence cont => exact ⟨_,cont,ok⟩
  | left _ ih =>
    intro p f checked ok
    cases checked with
    | @fork _ a b _ _ _ _ _ _ e l r k =>
      subst p
      rw [group] at ok
      obtain ⟨q,l',b'⟩ := ih l ok
      exact ⟨join q b,.fork rfl l' r k,by rwa [group]⟩
  | right _ ih =>
    intro p f checked ok
    cases checked with
    | @fork _ a b _ _ _ _ _ _ e l r k =>
      subst p
      rw [swapJoin a b,group] at ok
      obtain ⟨q,r',b'⟩ := ih r ok
      exact ⟨join a q,.fork rfl l r' k,by rwa [swapJoin a q,group]⟩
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
theorem reachable {s t : MachineState} {f : Wallet} (h : Steps s t)
    (c : Checks p s.threads Q) (ok : balance s.mem (join p f)) :
    ∃ q, Checks q t.threads Q ∧ balance t.mem (join q f) := by
  induction h generalizing p with
  | refl => exact ⟨_,c,ok⟩
  | next step _ ih =>
    obtain ⟨q,c',b⟩ := preserve step c ok
    exact ih c' b

def Clean : Code → Prop
  | .fault => False
  | .fork l r _ => Clean l ∧ Clean r
  | _ => True

theorem noFault {c : Code} (h : Checks p c Q) : Clean c := by
  induction h with
  | done | call | fence => trivial
  | fork _ _ _ _ il ir _ => exact ⟨il,ir⟩

theorem progress {c : Code} (h : Checks p c Q) (m : Mem) :
    (∃ v, c = .done v ∧ Q v p) ∨ ∃ t, Step ⟨m,c⟩ t := by
  induction h with
  | done post => exact .inl ⟨_,rfl,post⟩
  | call => exact .inr ⟨_,.instr _ _ _ _ 0⟩
  | fence => exact .inr ⟨_,.fence ..⟩
  | fork _ _ _ _ il ir _ =>
    right
    rcases il with ⟨x,rfl,_⟩ | ⟨⟨_,_⟩,l⟩
    · rcases ir with ⟨y,rfl,_⟩ | ⟨⟨_,_⟩,r⟩
      · exact ⟨_,.join ..⟩
      · exact ⟨_,.right r⟩
    · exact ⟨_,.left l⟩

theorem readyAllowed {c : Code} (h : Checks p c Q) (ok : valid p)
    {i : Nat} {a : Op} (r : Ready c i a) : permits (p i) a := by
  induction r generalizing p Q with
  | call =>
    cases h with
    | call good _ => exact issued (good 0).choose_spec.choose_spec
  | left _ ih =>
    cases h with
    | fork e l _ _ =>
      subst p
      exact inheritPermit (ok _) (ih l (part _ _ ok))
  | right _ ih =>
    cases h with
    | fork e _ r _ =>
      subst p
      rw [swapJoin] at ok ⊢
      exact inheritPermit (ok _) (ih r (part _ _ ok))

theorem raceFree {c : Code} (h : Checks p c Q) (ok : valid p) : RaceFree c := by
  induction h with
  | done | call | fence => trivial
  | @fork root a b _ _ _ _ _ _ e l r _ il ir _ =>
    subst root
    have va := part a b ok
    have vb := part b a (by rwa [swapJoin])
    exact ⟨il va,ir vb,fun i x y u v =>
      separate (ok i) (readyAllowed l va u) (readyAllowed r vb v)⟩

/-- Every scheduler prefix is clean, has no conflicting enabled pair and
    either has a next step or satisfies the promised return condition. -/
theorem safety {s t : MachineState} {f : Wallet} (h : Steps s t)
    (c : Checks p s.threads Q) (ok : balance s.mem (join p f)) :
    Clean t.threads ∧ RaceFree t.threads ∧
    ((∃ v q, t.threads = .done v ∧ Q v q ∧ balance t.mem (join q f)) ∨ ∃ u, Step t u) := by
  obtain ⟨q,cq,b⟩ := reachable h c ok
  refine ⟨noFault cq,raceFree cq (part q f (fun i => by rw [b i]; simp)),?_⟩
  rcases progress cq t.mem with ⟨v,e,post⟩ | next
  · exact .inl ⟨v,q,e,post,b⟩
  · exact .inr next

end Safe
