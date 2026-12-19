import Integration
namespace Runtime
open Corp IMM

-- Publication evidence cannot be spent by an unrelated resume or fabricated by
-- an arbitrary write of the same value. Store it for every parked portfolio.
def Sleeping (w : Holder) := w = .queued ∨ w = .finished
def Published (g : Graph) (s : State) :=
  ∀ j w q, Sleeping w → s.jobs j = some (w,q) →
    Send g q.signal.tid q.signal ∧ Publish g s j all q.signal

def SameOrLess (b c : Heap.Bank) (j : Nat) :=
  ∀ k a, c k = some (.job j,a) → b k = some (.job j,a)

variable {s t : State} {g : Graph} {j u i a k : Nat} {q : Slot} {w : Holder}

theorem noGain (b : Heap.Bank) (src dst : Holder) (p : Heap.Region) (ne : .job i ≠ dst) :
    SameOrLess b (move b src dst p) i := by
  intro x c own
  unfold move at own
  cases e : b x with
  | none => simp [e] at own
  | some pair =>
    obtain ⟨h,v⟩ := pair
    simp [e] at own
    split at own <;> grind

theorem suspendedFrame (h : Published g s) {b : Heap.Bank} {owner : Holder} {r : Slot}
    (ne : i ≠ j) (same : SameOrLess s.heap b i)
    (sleep : Sleeping w) (job : change s.jobs j (some (owner,r)) i = some (w,q)) :
    Send g q.signal.tid q.signal ∧ Publish g ⟨change s.jobs j (some (owner,r)),b⟩ i all q.signal := by
  rw [frame _ ne] at job
  have old := h i w q sleep job
  exact ⟨old.1,fun x c own => old.2 x c (same x c own)⟩

theorem asleep (sleep : Sleeping w) (job : s.jobs i = some (w,q))
    (run : Running s j u) : i ≠ j := by
  obtain ⟨_,e⟩ := run; unfold Sleeping at sleep; grind

theorem retag {e} (h : Send g u e) : Send g e.tid e := ⟨h.live,rfl,h.writes,h.rel⟩

theorem parkPub (h : Published g s) {send pc done}
    (sent : Send g u send) (pub : Publish g s j all send) :
    Published g (park s j q send pc done) := by
  intro i w r sleep job
  by_cases eq : i = j
  · subst i
    simp [park] at job
    rw [← job.2]
    exact ⟨retag sent,pub⟩
  exact suspendedFrame h eq (fun _ _ e => e) sleep job

theorem preservePub (ok : Inv g s) (start : Published g s) (edge : Step g s t) :
    Published g t := by
  cases edge with
  | @spawnJob j u child kind send pc pick run fresh sent pub =>
    intro i w r sleep job
    by_cases eq : i = child
    · subst i; simp [spawn] at job
      rw [← job.2]
      refine ⟨retag sent,?_⟩
      intro x c own _
      change move _ _ _ _ _ = _ at own
      unfold move at own
      cases e : s.heap x with
      | none => simp [e] at own
      | some pair =>
        obtain ⟨h,v⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at own; split at own
        · rename_i choice
          exact pub x c (by rw [e,choice.1,own.2]) choice.2
        · obtain ⟨_,_,f,_⟩ := ok.custody x child v (by rw [e,own.1])
          grind
    exact suspendedFrame start eq (noGain _ _ _ _ (by simp [eq])) sleep job
  | @dispatch j u r recv _ _ _ _ =>
    intro i w p sleep job
    have ne : i ≠ j := by
      rintro rfl; simp [poll] at job; unfold Sleeping at sleep; grind
    exact suspendedFrame start ne (fun _ _ e => e) sleep job
  | suspend _ _ sent _ pub => exact parkPub start sent pub
  | finish _ sent _ pub => exact parkPub start sent pub
  | @collect j u r recv _ run _ =>
    intro i w p sleep job
    have ne : i ≠ j := by
      rintro rfl; simp [joinJob] at job; unfold Sleeping at sleep; grind
    have old : s.jobs i = some (w,p) := by simpa [joinJob,change,ne] using job
    have diff := asleep sleep old run
    exact suspendedFrame start ne (noGain _ _ _ _ (by simp [diff])) sleep job
  | @alloc j u p run _ =>
    intro i w r sleep job
    have old := start i w r sleep job
    have ne := asleep sleep (s := s) job run
    refine ⟨old.1,?_⟩
    intro x c own
    change Heap.allocate _ _ _ _ = _ at own
    unfold Heap.allocate at own
    split at own
    · simp at own; grind
    exact old.2 _ _ own
  | @access j u key z act e run _ _ _ =>
    intro i w r sleep job
    have old := start i w r sleep job
    have ne := asleep sleep (s := s) job run
    refine ⟨old.1,?_⟩
    intro x c own
    change Heap.step _ _ _ _ _ _ _ = _ at own
    by_cases eq : x = key
    · simp [Heap.step,eq] at own; grind
    simp [Heap.step,change,eq] at own
    exact old.2 _ _ own
  | @free j u p _ _ =>
    intro i w r sleep job
    have old := start i w r sleep job
    exact ⟨old.1,fun x c own => old.2 x c (noGain s.heap (.job j) .retired p
      (i := i) (by simp) x c own)⟩

theorem always (steps : Steps g Demo.initial t) : Inv g t ∧ Published g t := by
  have go : ∀ {s t}, Steps g s t → Inv g s → Published g s → Inv g t ∧ Published g t := by
    intro s t path
    induction path with
    | nil => exact fun a b => ⟨a,b⟩
    | cons e _ ih => exact fun a b => ih (preserve a e) (preservePub a b e)
  refine go steps (Demo.startOK _) ?_
  intro i owner slot sleep job
  simp [Demo.initial,change] at job
  unfold Sleeping at sleep; grind

theorem resumeSafe {recv next c} (ok : g.Legal) (steps : Steps g Demo.initial t)
    (sleep : Sleeping w) (queued : t.jobs j = some (w,q))
    (claim : Receive g u q.signal recv) (later : g.sb recv next)
    (own : t.heap k = some (.job j,c)) : Heap.After g c.log next := by
  have pub := (always steps).2 j w q sleep queued
  exact transferOrder ok pub.2 pub.1 claim own rfl later
end Runtime
