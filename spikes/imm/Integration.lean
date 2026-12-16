import Lower
import Runtime
namespace Demo
open IMM Lowering Runtime Corp
open Event
/- Rank is a witness for one possible schedule. The proof below also quantifies
   over arbitrary legal graphs for the transfer and heap rules. IDs can skip
   numbers. Six initializers, four agents, five independent signal locations. -/
abbrev put := step 1 6
abbrev forkSend := step 1 7
abbrev forkRecv := step 2 8
abbrev taskSend := step 2 9
abbrev taskRecv := step 3 10
abbrev yieldSend := step 3 11
abbrev yieldRecv := step 4 12
abbrev take := step 4 13
abbrev doneSend := step 4 14
abbrev doneRecv := step 2 15
abbrev exitSend := step 2 16
abbrev exitRecv := step 1 17

def live : List Event :=
  [init 0,init 1,init 2,init 3,init 4,init 5,put,forkSend,forkRecv,taskSend,
   taskRecv,yieldSend,yieldRecv,take,doneSend,doneRecv,exitSend,exitRecv]
def rank : Rank | .init x => x | .step _ i => i
def labels (v : Nat) : Event → Label
  | .init x => .write false .plain x 0
  | .step _ 6 => .write false .plain 0 v
  | .step _ 7 => .write false .release 1 1
  | .step _ 8 => .read false .acquire 1 1
  | .step _ 9 => .write false .release 2 1
  | .step _ 10 => .read false .acquire 2 1
  | .step _ 11 => .write false .release 3 1
  | .step _ 12 => .read false .acquire 3 1
  | .step _ 13 => .read false .plain 0 v
  | .step _ 14 => .write false .release 4 1
  | .step _ 15 => .read false .acquire 4 1
  | .step _ 16 => .write false .release 5 1
  | .step _ 17 => .read false .acquire 5 1
  | _ => .fence .plain

def source : Event → Event
  | .step _ 8 => forkSend
  | .step _ 10 => taskSend
  | .step _ 12 => yieldSend
  | .step _ 13 => put
  | .step _ 15 => doneSend
  | .step _ 17 => exitSend
  | _ => .init 0

def program (v : Nat) : Skeleton :=
  ⟨(· ∈ live),labels v,fun _ _ => False,fun _ _ => False,
    fun _ _ => False,fun _ _ => False,fun _ _ => False⟩
abbrev G (v : Nat) := (program v).graph rank source

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
theorem layout (v) : (program v).WellFormed where
  live := by
    intro t i h
    simp [program,live,put,forkSend,forkRecv,taskSend,taskRecv,yieldSend,yieldRecv,take,
      doneSend,doneRecv,exitSend,exitRecv] at h
    omega
  init := by
    intro e x h l
    change e ∈ live at h
    change (labels v e).loc = some x at l
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [labels,Label.loc,put,forkSend,forkRecv,taskSend,taskRecv,yieldSend,yieldRecv,take,
        doneSend,doneRecv,exitSend,exitRecv] at l <;> subst x <;>
      change _ ∈ live <;> decide
  zero := fun _ => rfl
  data := fun h => False.elim h
  addr := fun h => False.elim h
  ctrl := fun h => False.elim h
  closed := fun _ _ h => h.choose_spec.1
  rmw := fun h => False.elim h
  pair := fun h => False.elim h
  cas := fun h => False.elim h

theorem distinct : ∀ a ∈ live, ∀ b ∈ live, rank a = rank b → a = b := by decide

theorem serialRun (v) : (program v).Run rank source where
  injective := fun a b => distinct _ a _ b
  program := by
    rintro i j ⟨hi,hj,b⟩
    cases i <;> cases j
    · contradiction
    · rename_i x t n
      simp [program,live,put,forkSend,forkRecv,taskSend,taskRecv,yieldSend,yieldRecv,take,
        doneSend,doneRecv,exitSend,exitRecv,rank] at hi hj ⊢
      omega
    · contradiction
    exact b.2
  read := by
    intro i hi
    change i ∈ live at hi
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact fun _ => ⟨by change _ ∈ live; decide,trivial,rfl,rfl,by decide⟩
            | exact fun h => False.elim h
  latest := by
    intro i j hi rd hj wr loc lt
    change i ∈ live at hi
    change j ∈ live at hj
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim rd | skip
    all_goals
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | decide | exact False.elim wr | exact False.elim (by cases loc)
  fused := fun h => False.elim h

theorem legal (v) : (G v).Legal := Skeleton.refines (layout v) (serialRun v)

def root : Slot := ⟨0,.thread 1,.init 0,0⟩
def initial : State := ⟨change (fun _ => none) 0 (some (.cpu 1,root)),fun _ => none⟩
def region : Heap.Region := fun k => k == 0
def cell := Heap.applyOp Heap.vacant .init put
def taken := Heap.applyOp cell .take take

def child : Slot := ⟨0,.thread 2,forkSend,100⟩
def worker := {child with signal := forkRecv}
def queued : Slot := ⟨1,.task,taskSend,200⟩
def executing := {queued with signal := taskRecv}
def saved := {queued with signal := yieldSend, continuation := 201}
def resumed := {saved with signal := yieldRecv}
def completed (v : Nat) := {resumed with signal := doneSend, continuation := v}
def exited (v : Nat) := {worker with signal := exitSend, continuation := v}

def s1 : State := {initial with heap := Heap.allocate initial.heap 0 region}
def s2 : State := {s1 with heap := Heap.step s1.heap 0 0 Heap.vacant .init put}
def s3 := spawn s2 0 1 (.thread 2) forkSend 100 region
def s4 := poll s3 1 2 child forkRecv
def s5 := spawn s4 1 2 .task taskSend 200 region
def s6 := poll s5 2 3 queued taskRecv
def s7 := park s6 2 executing yieldSend 201 false
def s8 := poll s7 2 4 saved yieldRecv
def s9 : State := {s8 with heap := Heap.step s8.heap 2 0 cell .take take}
def s10 (v) := park s9 2 resumed doneSend v true
def s11 (v) := joinJob (s10 v) 2 (completed v)
def s12 (v) := park (s11 v) 1 worker exitSend v true
def s13 (v) := joinJob (s12 v) 1 (exited v)
def finalState (v : Nat) : State := {s13 v with heap := Heap.free (s13 v).heap 0 region}

theorem startOK (g : Graph) : Inv g initial := by
  constructor
  · intro k h c e; cases e
  · rintro i j t ⟨p,h⟩ ⟨q,f⟩
    simp [initial,change] at h f; grind
  · intro i t p e
    simp [initial,change] at e
    simp [← e.2.1,← e.2.2,root,fits]
  · intro k h c e; cases e

-- Safe on every admitted execution reaching these five synchronizations,
-- even when other locations have unrelated concurrent traffic.
structure Protocol (g : Graph) (v : Nat) : Prop where
  ok : g.Legal
  present : ∀ i ∈ live, g.E i
  fixed : ∀ i ∈ live, i ≠ take → g.lab i = labels v i
  read : g.R take
  address : (g.lab take).loc = some 0
  noExtra : ∀ w, g.E w → g.W w → (g.lab w).loc = some 0 → w.real → w = put
  fork : g.rf forkSend forkRecv
  submit : g.rf taskSend taskRecv
  resumeTask : g.rf yieldSend yieldRecv
  finishTask : g.rf doneSend doneRecv
  finishThread : g.rf exitSend exitRecv

theorem realize (v) : Protocol (G v) v := by
  refine ⟨legal v,fun _ e => e,fun _ _ _ => rfl,trivial,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro w hw ww loc real
    change w ∈ live at hw
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact False.elim real | exact False.elim ww | cases loc
  all_goals exact ⟨by change _ ∈ live; decide,trivial,rfl⟩

variable {g : Graph} {v : Nat}
macro "inLive" : tactic => `(tactic| (change _ ∈ live; decide))
macro "seqEdge" h:ident : tactic =>
  `(tactic| exact ⟨($h).present _ (by inLive),($h).present _ (by inLive),rfl,by decide⟩)

theorem sendAt (h : Protocol g v) {i l} (mem : i ∈ live) (ne : i ≠ take)
    (lab : labels v i = .write false .release l 1) : Send g i.tid i := by
  have e := (h.fixed i mem ne).trans lab
  exact ⟨h.present i mem,rfl,by simp [Graph.W,e,Label.writes],
    by simp [Graph.RelOrd,e,Label.mode]⟩

theorem recvAt (h : Protocol g v) {i j l} (mem : j ∈ live) (ne : j ≠ take)
    (lab : labels v j = .read false .acquire l 1) (obs : g.rf i j) : Receive g j.tid i j := by
  have e := (h.fixed j mem ne).trans lab
  exact ⟨rfl,obs,by simp [Graph.Acq,e,Label.mode]⟩

theorem order (h : Protocol g v) :
    g.hb put taskSend ∧ g.hb put yieldSend ∧ g.hb put take ∧ g.hb take exitSend := by
  have hand : ∀ {i j}, Send g i.tid i → Receive g j.tid i j → g.hb i j :=
    fun s r => Graph.direct h.ok.toWF s.rel r.source r.acquire
  have x : g.hb put taskSend := .more (Graph.sbHB (by seqEdge h : g.sb put forkSend))
    (.more (hand (sendAt h (by inLive) (by decide) (l := 1) rfl)
      (recvAt h (by inLive) (by decide) (l := 1) rfl h.fork)) (Graph.sbHB (by seqEdge h)))
  have y : g.hb put yieldSend := .more x
    (.more (hand (sendAt h (by inLive) (by decide) (l := 2) rfl)
      (recvAt h (by inLive) (by decide) (l := 2) rfl h.submit)) (Graph.sbHB (by seqEdge h)))
  have z : g.hb put take := .more y
    (.more (hand (sendAt h (by inLive) (by decide) (l := 3) rfl)
      (recvAt h (by inLive) (by decide) (l := 3) rfl h.resumeTask)) (Graph.sbHB (by seqEdge h)))
  have u : g.hb take exitSend := .more (Graph.sbHB (by seqEdge h : g.sb take doneSend))
    (.more (hand (sendAt h (by inLive) (by decide) (l := 4) rfl)
      (recvAt h (by inLive) (by decide) (l := 4) rfl h.finishTask)) (Graph.sbHB (by seqEdge h)))
  exact ⟨x,y,z,u⟩

theorem afterHead {c : Heap.Cell} {x e : Event} {xs}
    (head : c.log = x::xs) (h : g.hb x e) : Heap.After g c.log e := by
  intro y ys eq; rw [head] at eq
  rw [← (List.cons.inj eq).1]; exact h

theorem onlyZero {b : Heap.Bank} {j} {c : Heap.Cell} (own : b 0 = some (.job j,c))
    {z d} (zero : z = 0) (e : b z = some (.job j,d)) : d = c := by grind

theorem run (h : Protocol g v) : Steps g initial (finalState v) := by
  obtain ⟨first,second,third,last⟩ := order h
  have a1 : Step g initial s1 := .alloc (j := 0) (t := 1) (p := region)
    ⟨root,rfl⟩ (fun _ _ => rfl)
  have a2 : Step g s1 s2 := .access (j := 0) (t := 1) (k := 0) (c := Heap.vacant)
    (a := .init) (e := put) ⟨root,rfl⟩ rfl trivial
    ⟨rfl,h.present _ (by decide),by rw [h.fixed put (by decide) (by decide)]; rfl,
      by change g.W put; unfold Graph.W; rw [h.fixed put (by decide) (by decide)]; trivial,
      rfl,by intro x xs e; cases e⟩
  have a3 : Step g s2 s3 := by
    apply Step.spawnJob (t := 1) (j := 0) (child := 1) (kind := .thread 2)
      (send := forkSend) (pc := 100) (pick := region) ⟨root,rfl⟩ rfl
      (sendAt (i := forkSend) h (by decide) (by decide) (l := 1) rfl)
    intro k c own sel
    have eq : k = 0 := by simpa [region] using sel
    rw [onlyZero (b := s2.heap) (j := 0) (c := cell) rfl eq own]
    exact afterHead (x := put) (xs := []) rfl (Graph.sbHB (by seqEdge h))
  have a4 : Step g s3 s4 := by
    apply Step.dispatch (j := 1) (t := 2) (slot := child) (recv := forkRecv) rfl _
      rfl (recvAt h (by decide) (by decide) (l := 1) rfl h.fork)
    rintro i ⟨q,e⟩
    simp [s3,s2,s1,initial,spawn,change] at e; split at e <;> grind
  have a5 : Step g s4 s5 := by
    apply Step.spawnJob (t := 2) (j := 1) (child := 2) (kind := .task) (send := taskSend)
      (pc := 200) (pick := region) ⟨worker,rfl⟩ rfl (sendAt (i := taskSend) h (by decide) (by decide) (l := 2) rfl)
    intro k c own sel
    have eq : k = 0 := by simpa [region] using sel
    rw [onlyZero (b := s4.heap) (j := 1) (c := cell) rfl eq own]
    exact afterHead (x := put) (xs := []) rfl first
  have a6 : Step g s5 s6 := by
    apply Step.dispatch (j := 2) (t := 3) (slot := queued) (recv := taskRecv) rfl _
      trivial (recvAt h (by decide) (by decide) (l := 2) rfl h.submit)
    rintro i ⟨q,e⟩
    simp [s5,s4,s3,s2,s1,initial,spawn,poll,change] at e; grind
  have a7 : Step g s6 s7 := by
    apply Step.suspend (t := 3) (j := 2) (slot := executing) (pc := 201) (send := yieldSend)
      rfl rfl (sendAt (i := yieldSend) h (by decide) (by decide) (l := 3) rfl) (by seqEdge h)
    intro k c own _
    by_cases eq : k = 0
    · rw [onlyZero (b := s6.heap) (j := 2) (c := cell) rfl eq own]
      exact afterHead (x := put) (xs := []) rfl second
    simp [s6,s5,s4,s3,s2,s1,initial,poll,spawn,move,Heap.step,Heap.allocate,change,region,eq] at own
  have a8 : Step g s7 s8 := by
    apply Step.dispatch (j := 2) (t := 4) (slot := saved) (recv := yieldRecv) rfl _
      trivial (recvAt h (by decide) (by decide) (l := 3) rfl h.resumeTask)
    rintro i ⟨q,e⟩
    simp [s7,s6,s5,s4,s3,s2,s1,initial,spawn,poll,park,change] at e; grind
  have a9 : Step g s8 s9 := .access (j := 2) (t := 4) (k := 0) (c := cell)
    (a := .take) (e := take) ⟨resumed,rfl⟩ rfl trivial
    ⟨rfl,h.present _ (by decide),h.address,h.read,rfl,afterHead (x := put) (xs := []) rfl third⟩
  have a10 : Step g s9 (s10 v) := by
    apply Step.finish (t := 4) (j := 2) (slot := resumed) (send := doneSend) (result := v)
      rfl (sendAt (i := doneSend) h (by decide) (by decide) (l := 4) rfl) (by seqEdge h)
    intro k c own _
    by_cases eq : k = 0
    · rw [onlyZero (b := s9.heap) (j := 2) (c := taken) rfl eq own]
      exact afterHead (x := take) (xs := [put]) rfl (Graph.sbHB (by seqEdge h))
    simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,initial,park,poll,spawn,move,Heap.step,
      Heap.allocate,change,region,eq] at own
  have a11 : Step g (s10 v) (s11 v) := Step.collect (j := 2) (slot := completed v)
    (t := 2) (recv := doneRecv) rfl ⟨worker,rfl⟩ (recvAt h (by decide) (by decide) (l := 4) rfl h.finishTask)
  have a12 : Step g (s11 v) (s12 v) := by
    apply Step.finish (t := 2) (j := 1) (slot := worker) (send := exitSend) (result := v)
      rfl (sendAt (i := exitSend) h (by decide) (by decide) (l := 5) rfl) (by seqEdge h)
    intro k c own _
    by_cases eq : k = 0
    · rw [onlyZero (b := (s11 v).heap) (j := 1) (c := taken) rfl eq own]
      exact afterHead (x := take) (xs := [put]) rfl last
    simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,initial,joinJob,park,poll,spawn,move,Heap.step,
      Heap.allocate,change,region,eq] at own
  have a13 : Step g (s12 v) (s13 v) := Step.collect (j := 1) (slot := exited v)
    (t := 1) (recv := exitRecv) rfl ⟨root,rfl⟩ (recvAt h (by decide) (by decide) (l := 5) rfl h.finishThread)
  have a14 : Step g (s13 v) (finalState v) := by
    apply Step.free (t := 1) (j := 0) (p := region) ⟨root,rfl⟩
    intro k sel; have eq : k = 0 := by simpa [region] using sel
    subst k; exact ⟨taken,rfl,rfl⟩
  exact .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 (.cons a6 (.cons a7
    (.cons a8 (.cons a9 (.cons a10 (.cons a11 (.cons a12 (.cons a13 (.cons a14 (.nil _))))))))))))))

theorem result (h : Protocol g v) :
    g.rf put take ∧ (g.lab take).val = some v := by
  have w := h.fixed put (by decide) (by decide)
  have edge := (order h).2.2.1
  have got := Heap.readValue (g := g) (w := put) (r := take) (future := []) (past := [])
    (between := []) h.ok (by unfold Graph.W; rw [w]; trivial) (h.present _ (by decide)) trivial
    h.read (h.present _ (by decide)) (by unfold Graph.same; rw [h.address,w]; rfl)
    (by simpa using edge) (by simp)
    (by intro e he we loc real
        have l : (g.lab e).loc = some 0 := by rw [← loc,w]; rfl
        simp [h.noExtra e he we l real])
  exact ⟨got.1,by rw [← got.2,w]; rfl⟩

theorem endToEnd (v : Nat) :
    (G v).Legal ∧ Steps (G v) initial (finalState v) ∧ Inv (G v) (finalState v) ∧
    ((G v).lab take).val = some v ∧ (finalState v).heap 0 = some (.retired,taken) ∧
    (finalState v).jobs 1 = some (.retired,exited v) ∧
    (finalState v).jobs 2 = some (.retired,completed v) :=
  ⟨legal v,run (realize v),invariant (startOK _) (run (realize v)),(result (realize v)).2,
    rfl,rfl,rfl⟩
end Demo

namespace Demo
open IMM Lowering Runtime
set_option maxHeartbeats 3000000

-- Derive write identity from observed signals for the closed program.
-- There is no assumption on the word returned by the task's payload read.
structure Completed (g : Graph) (v : Nat) : Prop where
  legal : g.Legal
  extent : ∀ e, g.E e ↔ e ∈ live
  fixed : ∀ i ∈ live, i ≠ take → g.lab i = labels v i
  isRead : g.R take
  address : (g.lab take).loc = some 0

theorem origin {g v} (h : Completed g v) {r : Event} (mem : r ∈ live) (ne : r ≠ take)
    (rd : (labels v r).reads) (one : (labels v r).val = some 1)
    (single : ∀ w ∈ live, (labels v w).writes → (labels v w).loc = (labels v r).loc →
      (labels v w).val = some 1 → w = source r) : g.rf (source r) r := by
  have eq := h.fixed r mem ne
  obtain ⟨w,rf⟩ := h.legal.complete ((h.extent r).mpr mem) (by unfold Graph.R; rwa [eq])
  have wh := (h.extent w).mp (h.legal.rfE rf).1
  have ww := (h.legal.rfD rf).1
  have diff : w ≠ take := by
    rintro rfl
    have both : ∀ l : Label, l.reads → l.writes → False :=
      by intro l; cases l <;> simp [Label.reads,Label.writes]
    exact both _ h.isRead ww
  have loc := h.legal.rfLoc rf
  have val := h.legal.rfVal rf
  unfold Graph.same at loc; unfold Graph.W at ww
  rw [h.fixed _ wh diff,eq] at loc val
  rw [h.fixed _ wh diff] at ww
  exact single w wh ww loc (val.trans one) ▸ rf

theorem completes {g v} (h : Completed g v) : Protocol g v := by
  refine ⟨h.legal,fun i => (h.extent i).mpr,h.fixed,h.isRead,h.address,?_,?_,?_,?_,?_,?_⟩
  · intro i ei wi loc real
    have hi := (h.extent _).mp ei
    by_cases eq : i = take
    · subst i
      have both : ∀ l : Label, l.reads → l.writes → False :=
        by intro l; cases l <;> simp [Label.reads,Label.writes]
      exact (both _ h.isRead wi).elim
    rw [h.fixed i hi eq] at loc
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact False.elim real | contradiction | cases loc
  all_goals
    first
    | apply origin (r := forkRecv) h (by decide) (by decide) (by trivial) (by rfl)
    | apply origin (r := taskRecv) h (by decide) (by decide) (by trivial) (by rfl)
    | apply origin (r := yieldRecv) h (by decide) (by decide) (by trivial) (by rfl)
    | apply origin (r := doneRecv) h (by decide) (by decide) (by trivial) (by rfl)
    | apply origin (r := exitRecv) h (by decide) (by decide) (by trivial) (by rfl)
    intro i hi wr loc val
    simp only [live,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact False.elim wr | solve | cases loc | solve | cases val

theorem allCompleted {g v} (h : Completed g v) : Steps g initial (finalState v) ∧
    Inv g (finalState v) ∧ (g.lab take).val = some v := by
  have steps := run (completes h)
  exact ⟨steps,invariant (startOK _) steps,(result (completes h)).2⟩
end Demo
