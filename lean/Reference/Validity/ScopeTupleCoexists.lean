import Reference.Validity.ScopeTupleSame
import Reference.Validity.EntryValue

/-! The proof for one invocation is conditional on returning. A complete
agreement witness must cover every pair that coexists. Snapshot values
alone do not witness coexistence. Indexing places by their state allows
one resource to change over time. -/
namespace Reference.Validity.ScopeTupleCoexists
open ScopeTupleSame

variable {V : Type}

-- spec: perm.fungible perm.fungible.held
structure World (V : Type) where
  live : Nat → Prop
  snap : Nat → V

-- spec: perm.fungible perm.fungible.held
def Agrees (w : World V) := ∀ i j, w.live i → w.live j → w.snap i = w.snap j

-- spec: perm.fungible perm.fungible.held
def Guarantees (w : World V) (returns : Nat → Nat → Prop) :=
  ∀ i j, w.live i → w.live j → returns i j → w.snap i = w.snap j

-- spec: perm.fungible perm.fungible.held
theorem all_pairs (w : World V) (returns : Nat → Nat → Prop)
    (total : ∀ i j, w.live i → w.live j → returns i j) :
    Guarantees w returns ↔ Agrees w :=
  ⟨fun h i j a b => h i j a b (total i j a b),fun h i j a b _ => h i j a b⟩

-- spec: perm.fungible perm.fungible.held
theorem returned {w : World V} {returns : Nat → Nat → Prop}
    (h : Guarantees w returns) (ok : Valid env t req (.same a b))
    (first : w.live a) (second : w.live b) (done : returns a b) :
    req = ⟨.ordinary,[.shared a,.shared b]⟩ ∧ w.snap a = w.snap b := by
  cases ok
  exact ⟨rfl,h a b first second done⟩

-- spec: perm.fungible perm.fungible.held
theorem different {w : World V} (first : w.live a) (second : w.live b)
    (unequal : w.snap a ≠ w.snap b) :
    ¬ Agrees w ∧ ∀ returns, Guarantees w returns → ¬ returns a b :=
  ⟨fun h => unequal (h a b first second),fun _ h r => unequal (h a b first second r)⟩

-- spec: perm.fungible perm.fungible.held
theorem no_return :
    let w : World Nat := ⟨fun _ => True,id⟩
    Guarantees w (fun _ _ => False) ∧ ¬ Agrees w :=
  ⟨fun _ _ _ _ h => h.elim,fun h => Nat.zero_ne_one (h 0 1 trivial trivial)⟩

-- spec: perm.fungible perm.fungible.held
theorem successive (n : Nat) :
    let history := fun k => World.mk (fun i => i = 0) (fun _ => k)
    (∀ k : Nat, Agrees (history k)) ∧ (history n).snap 0 ≠ (history (n+1)).snap 0 :=
  ⟨fun _ _ _ _ _ => rfl,Nat.ne_of_lt (Nat.lt_succ_self n)⟩

-- spec: perm.fungible perm.fungible.builtin perm.fungible.held
theorem singleton (env : ScopeTupleLaw.Env) (t : ScopeTupleLaw.Ty)
    (evidence : ScopeTupleLaw.Has env t) (x : V) (a b : Nat) :
    (stage env t).check ⟨.ordinary,[.shared a,.shared b]⟩ = .ok (.same a b) ∧
    Agrees ⟨fun _ => True,fun _ => x⟩ :=
  ⟨(Stage.accepts ..).mpr (.apply evidence),fun _ _ _ _ => rfl⟩

-- spec: perm.fungible core.check.enter.pinned perm.fungible.held
theorem pinned {w : World V} (h : Agrees w) (observes : V → Prop)
    (pay : EntryValue.Pass required copyable o out) :
    ∃ paid, o.value = some ⟨required,paid⟩ ∧
      ∀ other, w.live other ∧ w.live paid → (observes (w.snap other) ↔ observes (w.snap paid)) :=
  EntryValue.contract w.snap (fun i j => w.live i ∧ w.live j)
    (fun i j both => h i j both.1 both.2) observes pay

open ScopeTupleTree ScopeTupleResults

-- spec: perm.fungible.builtin perm.fungible perm.fungible.held
theorem tuple {A : Type} (e : EntryMethod.Env) (t : Tree A) (part : A → Part)
    (ws : Nat → World V) (a b : A → Nat)
    (laws : ∀ p ∈ leaves t, Agrees (ws (held e (part p))))
    (live : ∀ p ∈ leaves t, (ws (held e (part p))).live (a p) ∧
      (ws (held e (part p))).live (b p)) :
    project (fun p => (ws (held e (part p))).snap (a p)) t =
      project (fun p => (ws (held e (part p))).snap (b p)) t :=
  fungible e t part (fun n => (ws n).snap) a b
    (fun p m => laws p m _ _ (live p m).1 (live p m).2)

end Reference.Validity.ScopeTupleCoexists
