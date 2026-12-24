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

/-- A portable result may have been collected before the revision that
decoded it. Reuse the decoded result only if both the semantic reads and
the decoder's file and item lookups still agree. The two records can
come from different revisions and the decoder depends on the payload. -/
theorem decoded_replay {I P : Type}
    (origin now : K → V) (decodedAt current : I → Option Nat)
    (collect : Query K V P) (decode : P → Query I (Option Nat) R)
    (inputs : valid now (run origin collect).reads = true)
    (numbers : valid current (run decodedAt (decode (run origin collect).result)).reads = true) :
    run current (decode (run now collect).result) =
      run decodedAt (decode (run origin collect).result) := by
  rw [replay origin now collect inputs]
  exact replay decodedAt current _ numbers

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

/-- Completed slots are listed newest first. Each slot identifies a job
in this revision, even when two jobs have the same scheduling key.
A job with no saved record represents fresh work. This models the
observable result buffer, independently of worker and queue mechanics. -/
def buffer {n : Nat} (now : K → V) (jobs : Fin n → Job K V R) :
    List (Fin n) → Fin n → Option (Record K V R)
  | [], _ => none
  | i :: rest, j => if j = i then some (update now (jobs i)) else buffer now jobs rest j

/-- A late or repeated completion cannot hide a gap at another slot.
Every occupied slot contains the same record as a clean check. -/
theorem buffer_eq {n : Nat} (now : K → V) (jobs : Fin n → Job K V R)
    (done : List (Fin n)) (i : Fin n) :
    buffer now jobs done i =
      if i ∈ done then some (run now (jobs i).query) else none := by
  induction done with
  | nil => simp [buffer]
  | cons j rest ih =>
    by_cases h : i = j
    · subst j
      simp [buffer, update_eq]
    · simp [buffer, h, ih]

/-- Reading a prefix in publication order either encounters an unfinished
slot or supplies exactly the clean prefix. This holds for every completion
order and every mix of cache hits and worker results. -/
theorem publish_eq {n : Nat} (now : K → V) (jobs : Fin n → Job K V R)
    (done slots : List (Fin n)) :
    slots.mapM (buffer now jobs done) =
      if slots.all (fun i => decide (i ∈ done)) then
        some (slots.map fun i => run now (jobs i).query)
      else none := by
  induction slots with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i ∈ done
    · simp [List.mapM_cons, buffer_eq, h, ih]
      split <;> rfl
    · simp [List.mapM_cons, buffer_eq, h]

namespace Admission

/- A row is checked against the visible prefix, before publishing its
interface. For an opaque definition the row includes the proof but the
interface excludes it. This assumes all observations by later checks
factor through the interface. It does not establish opacity in Rust. -/
variable {Env Row View Error : Type}
variable (check : Env → Row → Option Error) (publish : Env → View → Env) (view : Row → View)

def fresh (env : Env) : List Row → Option Error
  | [] => none
  | d :: ds =>
    match check env d with
    | some e => some e
    | none => fresh (publish env (view d)) ds

variable [DecidableEq Row] [DecidableEq View]

def revise (env : Env) : List Row → List Row → Option Error
  | _, [] => none
  | [], ds => fresh check publish view env ds
  | o :: os, d :: ds =>
    let next := publish env (view d)
    if o = d then revise next os ds
    else match check env d with
      | some e => some e
      | none =>
        if view o = view d then revise next os ds
        else fresh check publish view next ds

/-- Reusing exact rows across any number of invisible edits preserves
the first error, including failure in the middle of the edited rows. -/
theorem revise_eq (env : Env) (old now : List Row)
    (accepted : fresh check publish view env old = none) :
    revise check publish view env old now = fresh check publish view env now := by
  induction old generalizing env now with
  | nil => cases now <;> rfl
  | cons o os ih =>
    cases now with
    | nil => rfl
    | cons d ds =>
      simp only [fresh] at accepted
      split at accepted
      · contradiction
      next valid =>
        by_cases h : o = d
        · subst d
          simp [revise, fresh, valid, ih _ ds accepted]
        · simp only [revise, h, ↓reduceIte, fresh]
          cases check env d with
          | some e => rfl
          | none =>
            by_cases v : view o = view d
            · rw [v] at accepted
              simp [v, ih _ ds accepted]
            · simp [v]

end Admission
end Proverb.Replay
