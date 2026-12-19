import Replay
/- A counterexample to the claim that memory safety alone implies atomicity
   of an entire method. Both agents increment the same initially-zero word. -/
namespace Lost
open Safe Source IMM IMM.Fold IMM.Lowering

def bump : Code :=
  .call z (.aload .sc) fun v => .call z (.astore .sc (v + 1)) fun _ => .done v
def program : Code := .fork bump bump fun r s => .done (r + s)
theorem ok : Checks halfA bump retained := by
  apply callRule; intro v
  refine ⟨v,_,atIssue (y := .half .atomic) rfl,?_⟩
  apply callRule; intro u
  exact ⟨0,_,atIssue (y := .half .atomic) rfl,.done rfl⟩
theorem checked : Checks (atZero (.full .atomic)) program
    (fun _ s => s = atZero (.full .atomic)) := by
  refine .fork splitA ok ok ?_
  intro u v s t l r
  exact .done (by unfold retained at l r; rw [l,r,← splitA])

def events (i : Event) := i = x ∨ i = a ∨ i = c ∨ i = b ∨ i = d
def labels : Event → Label
  | .init l => .write false .plain l 0
  | .step _ 0 => .read false .sc 0 0
  | .step _ _ => .write false .sc 0 1
def plan : Skeleton where
  events := events
  labels := labels
  data := fun i j => (i = a ∧ j = b) ∨ (i = c ∧ j = d)
  rmw := dead
  addr := dead
  ctrl := dead
  casdep := dead
def order : Rank
  | .init _ => 0
  | .step t 0 => t
  | .step t _ => t+2
def source : Event → Event := fun _ => x
def graph := plan.graph order source

theorem wf : plan.WellFormed where
  live := by
    intro t i h
    simp [plan,events,x,a,b,c,d] at h; omega
  init := by
    intro i l e loc
    rcases e with rfl|rfl|rfl|rfl|rfl <;>
      change some 0 = some l at loc <;> cases loc <;> exact .inl rfl
  zero := fun _ => rfl
  data := by
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [Skeleton.sb,plan,events,a,b,c,d,before,labels,Label.reads,Label.writes]
  addr := fun h => False.elim h
  ctrl := fun h => False.elim h
  closed := fun _ _ h => h.choose_spec.1
  rmw := fun h => False.elim h
  pair := fun h => False.elim h
  cas := fun h => False.elim h

theorem schedule : plan.Run order source where
  injective := by
    intro i j u v
    rcases u with rfl|rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl|rfl <;> decide
  program := by
    rintro i j ⟨u,v,lt⟩
    rcases u with rfl|rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl|rfl <;>
      simp [before,a,b,c,d,order] at lt ⊢
  read := by
    intro i h rd
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim rd | exact ⟨.inl rfl,trivial,rfl,rfl,by decide⟩
  latest := by
    intro i j u rd v wr loc lt
    rcases u with rfl|rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim rd | exact False.elim wr | (revert lt; decide)
  fused := fun h => False.elim h

def plusOne := two fun e => .binary (· + ·) e (.lit 1)
theorem admitted : allowed plusOne graph := by
  apply Source.refine (q := plusOne) (fun _ _ => rfl) _ _ (Skeleton.refines wf schedule)
  · intro i e wr real
    rcases e with rfl|rfl|rfl|rfl|rfl <;> first | exact False.elim real | exact False.elim wr | rfl
  intro i j h
  unfold syntactic plusOne two at h
  split at h
  · exact .inl ⟨Or.elim h id False.elim,by assumption⟩
  split at h
  · exact .inr ⟨Or.elim h id False.elim,by assumption⟩
  exact False.elim h

-- Both reads see zero, both stores write one. The last write is d.
theorem lost :
    allowed plusOne graph ∧
    matchesOp graph a 0 0 (.aload .sc) ∧ matchesOp graph c 0 0 (.aload .sc) ∧
    matchesOp graph b 0 0 (.astore .sc 1) ∧ matchesOp graph d 0 0 (.astore .sc 1) ∧
    graph.rf x a ∧ graph.rf x c ∧ graph.co b d ∧ (∀ j, ¬graph.co d j) := by
  have ha : graph.E a := .inr (.inl rfl)
  have hc : graph.E c := .inr (.inr (.inl rfl))
  have hb : graph.E b := .inr (.inr (.inr (.inl rfl)))
  have hd : graph.E d := .inr (.inr (.inr (.inr rfl)))
  refine ⟨admitted,⟨⟨trivial,ha,rfl⟩,fun _ h => h,fun _ h => h⟩,
    ⟨⟨trivial,hc,rfl⟩,fun _ h => h,fun _ h => h⟩,
    ⟨rfl,⟨trivial,hb,rfl⟩,fun _ h => h,fun _ h => h⟩,
    ⟨rfl,⟨trivial,hd,rfl⟩,fun _ h => h,fun _ h => h⟩,
    ⟨ha,trivial,rfl⟩,⟨hc,trivial,rfl⟩,⟨hb,trivial,hd,trivial,rfl,by decide⟩,?_⟩
  rintro j ⟨_,_,h,_,_,lt⟩
  rcases h with rfl|rfl|rfl|rfl|rfl <;> revert lt <;> decide

theorem fetchAddExcludes {p g w} (legal : allowed p g)
    (l : matchesOp g a 0 0 (.add .sc 1)) (r : matchesOp g c 0 0 (.add .sc 1))
    (u : g.rf w a) (v : g.rf w c) : False :=
  distinctUpdates legal l r (by decide) u v
end Lost
