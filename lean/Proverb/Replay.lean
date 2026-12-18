/-
A model of RFC 0056 replay. A query is fixed by the compiler, its options
and the declaration being checked. The continuation can choose its next
read based on any earlier answer. Missing entries and entire candidate
sets are answers too.

The model assumes that all observations go through read and that comparing
answers is exact. It does not certify the Rust recorder, a digest, or a
result supplied by an arbitrary file. In particular it gives no authority
to a cached acceptance bit.
-/
namespace Proverb.Replay

inductive Query (Key Answer Result : Type) where
  | done (result : Result)
  | read (key : Key) (next : Answer → Query Key Answer Result)

variable {K V R : Type}

structure Record (K V R : Type) where
  result : R
  reads : List (K × V)
  deriving DecidableEq

def run (env : K → V) : Query K V R → Record K V R
  | .done r => ⟨r, []⟩
  | .read k next =>
    let v := env k
    let tail := run env (next v)
    ⟨tail.result, (k, v) :: tail.reads⟩

def valid [DecidableEq V] (env : K → V) (reads : List (K × V)) : Bool :=
  reads.all fun (k, v) => decide (env k = v)

variable [DecidableEq V]

/-- Validation of the old path suffices even for branch-dependent reads.
The trace itself is preserved and can be used again on a later edit. -/
theorem replay (old now : K → V) (q : Query K V R)
    (ok : valid now (run old q).reads = true) :
    run now q = run old q := by
  induction q with
  | done r => rfl
  | read k next ih =>
    simp only [run, valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [run, ok.1, ih (old k) ok.2]

/-- Different declarations may come from different previous revisions.
Only a record produced by the same query can be reused. -/
structure Job (K V R : Type) where
  query : Query K V R
  saved : Option (Record K V R)
  origin : ∀ r, saved = some r → ∃ env, run env query = r

def update (now : K → V) (job : Job K V R) : Record K V R :=
  match job.saved with
  | some r => if valid now r.reads then r else run now job.query
  | none => run now job.query

theorem update_eq (now : K → V) (job : Job K V R) :
    update now job = run now job.query := by
  unfold update
  split
  next r hr =>
    split
    next h =>
      obtain ⟨old, ho⟩ := job.origin r hr
      subst r
      exact (replay old now job.query h).symm
    next => rfl
  next => rfl

/-- Any ordered consumer of the results (including a global check or the
first error) sees exactly what it sees after a clean run. -/
theorem reduce_eq {A : Type} (now : K → V) (jobs : List (Job K V R))
    (reduce : List (Record K V R) → A) :
    reduce (jobs.map (update now)) =
      reduce (jobs.map fun j => run now j.query) := by
  rw [show update now = fun j : Job K V R => run now j.query from funext (update_eq now)]

end Proverb.Replay
