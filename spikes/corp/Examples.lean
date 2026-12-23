import Heap

namespace Examples
open Native Heap Proof Proverb.Charter

/-- Two concurrent readers. After join use both results, then retire the
    cell and return the value actually taken from the machine. -/
def reader (p : Ptr) : Code := .call (.load p .plain) .done

def cleanup (p : Ptr) (kind : Mode) : Code :=
  .call (.take p kind) fun actual =>
    .call (.free p) fun _ => .done actual

def readers (v : Word) : Code :=
  .call .alloc fun p =>
    .call (.init p .plain v) fun _ =>
      .fork (reader p) (reader p) fun x y =>
        .call (.store p .plain (x + y)) fun _ => cleanup p .plain

/-- Both threads increment the same atomic cell. Intermediate values depend
    on the scheduler. Each worker returns the old value it observed. -/
def worker (p : Ptr) (delta : Word) : Code :=
  .call (.fetchAdd p delta) .done

def increments (a b : Word) : Code :=
  .call .alloc fun p =>
    .call (.init p .atomic 0) fun _ =>
      .fork (worker p a) (worker p b) fun _ _ => cleanup p .atomic

def ends (v : Word) : Post Shares := fun actual r => actual = v ∧ r = empty

theorem cleanupChecked (p : Ptr) (k : Mode) (v : Word) :
    Checks corp (one p (record (some (.value k v)))) (cleanup p k) (ends v) := by
  refine .call ?_ (Heap.take p k v) ?_
  · cases k <;> simp [CanIssue,touch,corp,grants,record,one]
  · rintro _ _ ⟨rfl,rfl⟩
    refine .call (by simp [CanIssue,touch,corp,grants,Uninit,one]) (Heap.free p) ?_
    rintro _ _ ⟨_,rfl⟩
    exact .done ⟨rfl,rfl⟩

theorem readerChecked (p : Ptr) (v : Word) :
    Checks corp (Half p v) (reader p) (fun x r => x = v ∧ r = Half p v) := by
  refine .call ?_ (readHalf p v) ?_
  · simp [CanIssue,touch,corp,grants,Half,one]
  · exact fun _ _ h => .done h

theorem readersChecked (v : Word) :
    Checks corp empty (readers v) (ends (v + v)) := by
  refine .call trivial alloc ?_
  rintro p _ rfl
  refine .call ?_ (Heap.init p .plain v) ?_
  · simp [CanIssue,touch,corp,grants,Uninit,one]
  rintro _ _ rfl
  refine .fork (Heap.split p v) (readerChecked p v) (readerChecked p v) ?_
  rintro x y _ _ ⟨ex,rfl⟩ ⟨ey,rfl⟩
  subst x y
  rw [← Heap.split]
  refine .call ?_ (Heap.store p .plain v (v+v)) ?_
  · simp [CanIssue,touch,corp,grants,PointsTo,one]
  rintro _ _ ⟨_,rfl⟩
  exact cleanupChecked p .plain _

theorem workerChecked (p : Ptr) (d : Word) :
    Checks corp (Ticket p 0) (worker p d) (fun _ r => r = Ticket p d) := by
  refine .call ?_ (Heap.fetchAdd p 0 d) ?_
  · simp [CanIssue,touch,corp,grants,Ticket,one]
  · intro _ _ h
    exact .done (by simpa using h)

theorem incrementsChecked (a b : Word) :
    Checks corp empty (increments a b) (ends (a+b)) := by
  refine .call trivial alloc ?_
  rintro p _ rfl
  refine .call ?_ (Heap.init p .atomic 0) ?_
  · simp [CanIssue,touch,corp,grants,Uninit,one]
  rintro _ _ rfl
  refine .fork (combineTickets p 0 0).symm (workerChecked p a) (workerChecked p b) ?_
  rintro _ _ _ _ rfl rfl
  rw [combineTickets]
  exact cleanupChecked p .atomic _

/-- Instantiation of the generic scheduler theorem. A terminal state
    contains no live blocks anywhere, including cells owned by no thread. -/
def Correct (code : Code) (answer : Word) : Prop :=
  ∀ t, Steps ⟨initial,code⟩ t →
    Clean t.threads ∧ RaceFree t.threads ∧
    ((t.threads = .done answer ∧ ∀ p, t.mem.get p = none) ∨ ∃ u, Step t u)

theorem runChecked (c : Code) (v : Word) (h : Checks corp empty c (ends v)) :
    Correct c v := by
  intro t path
  have ok : Fits corp initial (join empty empty) := by rw [unit]; exact boot
  obtain ⟨a,b,ret | more⟩ := safety path h ok
  · obtain ⟨_,_,done,⟨rfl,rfl⟩,final⟩ := ret
    rw [unit] at final
    refine ⟨a,b,.inl ⟨done,fun p => ?_⟩⟩
    exact recordUnique (final p).symm
  · exact ⟨a,b,.inr more⟩

theorem readersSafe (v : Word) : Correct (readers v) (v+v) :=
  runChecked _ _ (readersChecked v)

theorem incrementsSafe (a b : Word) : Correct (increments a b) (a+b) :=
  runChecked _ _ (incrementsChecked a b)
end Examples
