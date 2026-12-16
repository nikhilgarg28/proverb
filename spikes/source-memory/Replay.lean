import Events
import Examples

/- A closed connection between code, the gate and the graph for two workers.
   Each reads one word and stores a pure function of it to the other word.
   Start in two initialized zero atomics. No allocator events in this harness. -/
namespace Replay
open Source Safe IMM IMM.Fold
abbrev Fn := Word → Word
def worker (i j : Nat) (f : Fn) : Code :=
  .call ⟨i,0⟩ (.aload .relaxed) fun v =>
  .call ⟨j,0⟩ (.astore .relaxed (f v)) fun _ => .done v
def program (f : Fn) : Code := .fork (worker 0 1 f) (worker 1 0 f)
  fun u v => .done (if u = 1 ∧ v = 1 then 1 else 0)

def mem : Mem := fun i => if i < 2 then .atomic else .fresh
def ticket : Wallet := fun i => if i < 2 then .half .atomic else .unit
def outside : Wallet := fun i => if i < 2 then .unit else .full .fresh
def start (f : Fn) : MachineState := ⟨mem,program f⟩

theorem balanced : balance mem (join (join ticket ticket) outside) := by
  intro i; by_cases h : i < 2 <;> simp [mem,join,ticket,outside,combine,h]

theorem setSame {α : Type} {m : Nat → α} {i v} (h : m i = v) : Safe.set m i v = m := by
  funext j; by_cases e : j = i <;> simp [Safe.set,e,h]

theorem halfIssue {op u v i} (live : i < 2)
    (e : checkCell (.half .atomic) op u = some (v,.half .atomic)) :
    issue ticket ⟨i,0⟩ op u = some (v,ticket) := by
  have t : ticket i = .half .atomic := by simp [ticket,live]
  simp [issue,t,e,setSame t]

def keep : Post := fun _ s => s = ticket
theorem workerOK {i j} (src : i < 2) (dst : j < 2) (f : Fn) :
    Checks ticket (worker i j f) keep := by
  apply callRule; intro u
  refine ⟨u,ticket,halfIssue src rfl,?_⟩
  apply callRule; intro v
  exact ⟨0,ticket,halfIssue dst rfl,.done rfl⟩

theorem programOK (f : Fn) :
    Checks (join ticket ticket) (program f) (fun _ s => s = join ticket ticket) := by
  refine .fork rfl (workerOK (by decide) (by decide) f) (workerOK (by decide) (by decide) f) ?_
  intro u v s t l r
  exact .done (by unfold keep at l r; rw [l,r])

theorem allPrefixes {f state} (path : Steps (start f) state) :
    Clean state.threads ∧ RaceFree state.threads :=
  let proof := safety path (programOK f) balanced
  ⟨proof.1,proof.2.1⟩

theorem stepAt {i op u v} (live : i < 2) (e : perform u .atomic op = some (v,.atomic))
    (k : Word → Code) :
    Step ⟨mem,.call ⟨i,0⟩ op k⟩ ⟨mem,k v⟩ := by
  have t : mem i = .atomic := by simp [mem,live]
  have h := Step.instr mem ⟨i,0⟩ op k u
  simpa [resume,raw,t,e,setSame t] using h

def output (u v : Word) : Word := if u = 1 ∧ v = 1 then 1 else 0

theorem run (f : Fn) (u v : Word) :
    Steps (start f) ⟨mem,.done (output u v)⟩ := by
  unfold start program worker
  refine .next (.left (stepAt (u := u) (v := u) (by decide) rfl _)) ?_
  refine .next (.left (stepAt (u := 0) (v := 0) (by decide) rfl _)) ?_
  refine .next (.right (stepAt (u := v) (v := v) (by decide) rfl _)) ?_
  refine .next (.right (stepAt (u := 0) (v := 0) (by decide) rfl _)) ?_
  exact .next (.join ..) (.refl _)

def table (f : Fn) := two (.unary f)
structure Shape (f : Fn) (g : Graph) (u v : Word) : Prop where
  domain : ∀ i, g.E i ↔ active i
  load0 : matchesOp g a 0 u (.aload .relaxed)
  store1 : matchesOp g b 1 0 (.astore .relaxed (f u))
  load1 : matchesOp g c 1 v (.aload .relaxed)
  store0 : matchesOp g d 0 0 (.astore .relaxed (f v))
  fixed : ∀ i j, ¬g.addr i j ∧ ¬g.ctrl i j ∧ ¬g.casdep i j

def outcome (f : Fn) (g : Graph) (u v : Word) :=
  Shape f g u v ∧ allowed (table f) g

-- Reconstruct the actual recorded operands of the writes from the read labels.
theorem writes {f g u v} (s : Shape f g u v) : produces (table f) g := by
  have read0 : value g a = u := by simp [value,s.load0.1.2.2,Label.val]
  have read1 : value g c = v := by simp [value,s.load1.1.2.2,Label.val]
  intro w e wr real
  rcases (s.domain w).mp e with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Graph.W,s.load0.1.2.2] at wr; exact wr.elim
  · rw [s.store1.2.1.2.2]
    change some (f u).toNat = some (f (value g a)).toNat
    rw [read0]
  · rw [Graph.W,s.load1.1.2.2] at wr; exact wr.elim
  · rw [s.store0.2.1.2.2]
    change some (f v).toNat = some (f (value g c)).toNat
    rw [read1]
  · exact False.elim real
  exact False.elim real

theorem replay {f g u v} (s : Shape f g u v) (q : Table) (eq : Equiv (table f) q)
    (cover : incl (syntactic q) g.data) (legal : g.Legal) :
    outcome f g u v ∧ Steps (start f) ⟨mem,.done (output u v)⟩ := by
  refine ⟨⟨s,Source.refine eq ?_ cover legal⟩,run f u v⟩
  intro w e wr real
  rw [←eq w]
  exact writes s _ e wr real

def mask (x : Word) := (x ||| 1) &&& 1
theorem witness : outcome mask G 1 1 := by
  have s : Shape mask G 1 1 := by
    constructor
    · exact fun _ => Iff.rfl
    · exact ⟨⟨trivial,.inl rfl,rfl⟩,fun _ h => h,fun _ h => h⟩
    · exact ⟨rfl,⟨trivial,.inr (.inl rfl),rfl⟩,fun _ h => h,fun _ h => h⟩
    · exact ⟨⟨trivial,.inr (.inr (.inl rfl)),rfl⟩,fun _ h => h,fun _ h => h⟩
    · exact ⟨rfl,⟨trivial,.inr (.inr (.inr (.inl rfl))),rfl⟩,fun _ h => h,fun _ h => h⟩
    exact fun _ _ => ⟨id,id,id⟩
  have eq : Equiv (table mask) (two fun _ => .lit 1) := by
    intro w ρ
    unfold table two
    split
    · exact foldValue _
    split
    · exact foldValue _
    rfl
  refine (replay s _ eq ?_ optimizedAllowed).1
  intro i j h
  unfold syntactic two at h
  split at h
  · exact False.elim h
  split at h <;> exact False.elim h

theorem noCopy : ∀ g, ¬outcome id g 1 1 := by
  rintro g ⟨s,h⟩
  have eq : Equiv (table id) (two id) := by
    intro w ρ; unfold table two; split <;> first | rfl | split <;> rfl
  obtain ⟨l,el,wl,left,locl,vl,_⟩ := justifiedRead h s.load0 trivial
  obtain ⟨r,er,wr,right,locr,vr,_⟩ := justifiedRead h s.load1 trivial
  have x0 : g.lab x = .write false .plain 0 0 := h.2.initLab 0
  have x1 : g.lab y = .write false .plain 1 0 := h.2.initLab 1
  have le : l = d := by
    rcases (s.domain l).mp el with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Graph.W,s.load0.1.2.2,s.load1.1.2.2,s.store1.2.1.2.2,
        Label.writes,Label.loc,Label.val,x0,x1] at wl locl vl ⊢
  have re : r = b := by
    rcases (s.domain r).mp er with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Graph.W,s.load0.1.2.2,s.load1.1.2.2,s.store0.2.1.2.2,
        Label.writes,Label.loc,Label.val,x0,x1] at wr locr vr ⊢
  subst l r
  exact copyCycleImpossible ((invariant eq g).mp h)
    ⟨right,fun t => (by decide : (1:Nat) ≠ 2) t.2.2.1⟩
    ⟨left,fun t => (by decide : (2:Nat) ≠ 1) t.2.2.1⟩
end Replay
