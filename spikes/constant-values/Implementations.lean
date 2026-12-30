/-
Does every constant of a trait have a value (RFC 0210)?

The core hands a trait's constants to generic code as part of *evidence*: which
implementation a type has, with the evidence for the bounds of that
implementation. A constant that reads another reads it from such evidence. The
model has no associated types: `const.impl.projected` keeps an initializer from
reading anything by a path that has one.
-/
namespace Implementations

/-- Implementation `i`, with the evidence for each of its bounds. The evidence
of a type parameter is `unknown`, and stands also where there is no bound. -/
inductive Ev where
  | unknown
  | mk (i : Nat) (bounds : Nat → Ev)

/-- Evidence as an implementation writes it down: that of its bound `k`, or of
a supertrait of that, and so on along `supers`, or another implementation. -/
inductive Term where
  | bound (k : Nat) (supers : List Nat)
  | impl (j : Nat) (bounds : Nat → Term)

structure Program where
  /-- how implementation `i` meets supertrait `s` of its trait -/
  super : Nat → Nat → Term
  /-- what constant `m` of implementation `i` reads, once the constants of known
  implementations are replaced: constant `n` of bound `k`, or of a supertrait -/
  reads : Nat → Nat → List (Nat × List Nat × Nat)

variable (P : Program)

mutual
/-- Going up from the evidence `e` along supertraits leads to `e'`. -/
inductive Up : Ev → List Nat → Ev → Prop where
  | here : Up e [] e
  | unknown : Up .unknown path .unknown
  | step : Means b (P.super i s) path e → Up (.mk i b) (s :: path) e
/-- With the bounds `b`, going up from the evidence `t` leads to `e`. -/
inductive Means : (Nat → Ev) → Term → List Nat → Ev → Prop where
  | bound : Up (b k) (supers ++ path) e → Means b (.bound k supers) path e
  | impl : (∀ k, Means b (ts k) [] (es k)) → Up (.mk j es) path e → Means b (.impl j ts) path e
end

/-- Constant `m` of the evidence can be worked out: what it reads can, and
nothing on the way leads back or goes on forever. -/
inductive Works : Ev → Nat → Prop where
  | unknown : Works .unknown m
  | mk : (∀ k supers n, (k, supers, n) ∈ P.reads i m → ∀ e, Up P (b k) supers e → Works e n) →
      Works (.mk i b) m

/-- The implementations that a term names. -/
inductive Term.Names : Term → Nat → Prop where
  | here : Names (.impl j ts) j
  | inside : Names (ts k) i → Names (.impl j ts) i

/-- No implementation is built from itself: what one names to meet its
supertraits comes before it (`core.check.trait.acyclic`). -/
def Ordered : Prop := ∃ rank : Nat → Nat, ∀ i s j, (P.super i s).Names j → rank j < rank i

variable {P}

mutual
theorem Up.trans : Up P e p e' → Up P e' q e'' → Up P e (p ++ q) e''
  | .here, h => h
  | .unknown, h => by cases h <;> exact .unknown
  | .step m, h => .step (m.trans h)
theorem Means.trans : Means P b t p e → Up P e q e' → Means P b t (p ++ q) e'
  | .bound u, h => .bound (by simpa using u.trans h)
  | .impl hs u, h => .impl hs (u.trans h)
end

def Fine (P : Program) (e : Ev) : Prop := ∀ path e', Up P e path e' → ∀ m, Works P e' m

theorem fine_mk (rank : Nat → Nat) (ordered : ∀ i s j, (P.super i s).Names j → rank j < rank i) :
    ∀ r i b, rank i < r → (∀ k, Fine P (b k)) → Fine P (.mk i b) := by
  intro r
  induction r with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro i b hi hb path e' up
    cases up with
    | here => exact fun m => .mk fun k supers n _ e u => hb k supers e u n
    | step m =>
      have key : ∀ (t : Term), (∀ j, t.Names j → rank j < r) →
          ∀ path e, Means P b t path e → ∀ m, Works P e m := by
        intro t
        induction t with
        | bound k supers => intro _ path e h; cases h with | bound u => exact hb k _ _ u
        | impl j ts iht =>
          intro ht path e h
          cases h with
          | impl hs u =>
            refine ih j _ (ht j .here) (fun k p e u' => ?_) path e u
            exact iht k (fun j h => ht j (.inside h)) p e ((hs k).trans u')
      exact key _ (fun j h => by have := ordered _ _ j h; omega) _ _ m

/-- **Every constant can be worked out** if no implementation is built from
itself, whatever the arguments are. -/
theorem all_work (h : Ordered P) (e : Ev) (m : Nat) : Works P e m := by
  obtain ⟨rank, ordered⟩ := h
  have : Fine P e := by
    induction e with
    | unknown => intro path e' up m; cases up <;> exact .unknown
    | mk i b ih => exact fine_mk rank ordered _ i b (Nat.lt_succ_self _) ih
  exact this [] e .here m

#print axioms all_work

/-! ## Without that order, a constant can read itself

    trait Q<T, A>: R<T, T, S<A>> {}
    impl<T, A> P<T, S<A>> for W where W: Q<T, A> { const K: bool = !<W as R<T, T, S<A>>>::J; }      // 0
    impl<B, A> R<Loop, B, S<A>> for W where W: Q<B, A> { const J: bool = <W as P<B, S<A>>>::K; }    // 1
    impl Q<Loop, U> for W {}                                                                       // 2

Every bound is smaller than its implementation's head, no path has an
associated type, and at its declaration each constant only reads that of a
bound. `J` names `K`, which is known, so what it reads after the replacement
is `R` of its own bound. Implementation 2 needs `W: R<Loop, Loop, S<U>>`, which
implementation 1 gives with implementation 2 itself. -/
def loop : Program where
  super | 2, 0 => .impl 1 fun _ => .impl 2 fun _ => .bound 0 []
        | _, _ => .bound 0 []
  reads | 0, 0 => [(0, [0], 0)]
        | 1, 0 => [(0, [0], 0)]
        | _, _ => []

/-- The evidence for `W: Q<Loop, U>`. -/
def q : Ev := .mk 2 fun _ => .unknown
/-- The evidence for `W: P<Loop, S<U>>`, whose bound is met by `q`. -/
def start : Ev := .mk 0 fun _ => q
/-- That for `W: R<Loop, Loop, S<U>>`, the supertrait of `q`. -/
def back : Ev := .mk 1 fun _ => q

theorem up_back : Up loop q [0] back :=
  .step (.impl (es := fun _ => q) (fun _ => .impl (es := fun _ => .unknown) (fun _ => .bound .here) .here) .here)

theorem loop_fails : ¬ Works loop start 0 := by
  suffices ∀ e m, Works loop e m → m = 0 → e ≠ start ∧ e ≠ back from fun h => (this _ _ h rfl).1 rfl
  intro e m h
  induction h with
  | unknown => intro _; exact ⟨nofun, nofun⟩
  | @mk m i b _ ih =>
    rintro rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; exact (ih 0 [0] 0 (by simp [loop]) back up_back rfl).2 rfl
    · cases h; exact (ih 0 [0] 0 (by simp [loop]) back up_back rfl).2 rfl


end Implementations
