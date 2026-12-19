import Dependency

/- Pure expression semantics for fixed event paths. A coordinate is a read's
   identity, so repeated uses of one read cannot silently become two reads. -/
namespace Source
open IMM
abbrev Word := BitVec 32
abbrev Env := Event → Word
inductive Expr where
  | lit (n : Word)
  | read (r : Event)
  | unary (f : Word → Word) (x : Expr)
  | binary (f : Word → Word → Word) (x y : Expr)
  | select (c x y : Expr)

def Expr.eval (ρ : Env) : Expr → Word
  | .lit v => v
  | .read r => ρ r
  | .unary f x => f (x.eval ρ)
  | .binary f x y => f (x.eval ρ) (y.eval ρ)
  | .select c x y => if c.eval ρ = 0 then y.eval ρ else x.eval ρ

def Expr.uses (r : Event) : Expr → Prop
  | .lit _ => False
  | .read i => r = i
  | .unary _ x => x.uses r
  | .binary _ x y => x.uses r ∨ y.uses r
  | .select c x y => c.uses r ∨ x.uses r ∨ y.uses r

def Equivalent (x y : Expr) := ∀ ρ, x.eval ρ = y.eval ρ
def Except (r : Event) (ρ σ : Env) := ∀ i, i ≠ r → ρ i = σ i
def Depends (r : Event) (x : Expr) :=
  ∃ ρ σ, Except r ρ σ ∧ x.eval ρ ≠ x.eval σ

theorem independent {ρ σ r} (h : Except r ρ σ) (x : Expr) (no : ¬x.uses r) :
    x.eval ρ = x.eval σ := by
  induction x with
  | lit => rfl
  | read i => exact h i (Ne.symm no)
  | unary f x ih => exact congrArg f (ih no)
  | binary f x y ix iy =>
    simp only [Expr.eval, ix (fun hx => no (.inl hx)), iy (fun hy => no (.inr hy))]
  | select c x y ic ix iy =>
    simp only [Expr.eval, ic (fun k => no (.inl k)), ix (fun k => no (.inr (.inl k))),
      iy (fun k => no (.inr (.inr k)))]

theorem dependsInvariant {r : Event} {x y : Expr} (h : Equivalent x y) :
    Depends r x ↔ Depends r y := by unfold Equivalent at h; simp only [Depends,h]

theorem required {r x y} (e : Equivalent x y) (d : Depends r x) : y.uses r := by
  obtain ⟨_,_,exc,ne⟩ := (dependsInvariant e).mp d
  exact Classical.byContradiction fun no => ne (independent exc y no)

-- An expression table supplies the value of each store. Address, control,
-- RMW and comparison structure stay fixed at this compilation boundary.
abbrev Table := Event → Expr
def Equiv (p q : Table) := ∀ w, Equivalent (p w) (q w)
def semantic (p : Table) : Rel := fun r w => Depends r (p w)
def syntactic (p : Table) : Rel := fun r w => (p w).uses r
def replaceData (g : Graph) (d : Rel) := {g with data := d}

theorem mapPath {r s} (f : incl r s) : incl (Path r) (Path s) := by
  intro a b p
  induction p with
  | one h => exact .one (f h)
  | more _ _ x y => exact .more x y

-- Dropping data edges can only weaken IMM arbitration. The remaining
-- structural obligations and consistency conditions are replayed below.
theorem shrink {g : Graph} {d : Rel} (ok : g.Legal) (sub : incl d g.data) :
    (replaceData g d).Legal := by
  let h := replaceData g d
  have wf : h.WF :=
    { ok.toWF with
      dataSB := fun _ _ e => ok.dataSB (sub e)
      dataD := fun e => ok.dataD (sub e) }
  have dep : incl h.dep g.dep := by
    intro a b e
    exact Or.elim e (fun x => .inl (sub x)) (fun y => .inr y)
  have ppo : incl h.ppo g.ppo := by
    rintro a b ⟨x,l,y,p,r⟩
    exact ⟨x,l,y,mapPath dep p,r⟩
  have ar : incl h.ar g.ar := by
    rintro a b (f|rf|bob|p|other)
    · exact .inl f
    · exact .inr (.inl rf)
    · exact .inr (.inr (.inl bob))
    · exact .inr (.inr (.inr (.inl (ppo p))))
    exact .inr (.inr (.inr (.inr other)))
  exact ⟨wf,ok.complete,ok.coherence,fun a p => ok.external a (mapPath ar p),
    ok.sc,ok.atomicity⟩

def value (g : Graph) (e : Event) := BitVec.ofNat 32 ((g.lab e).val.getD 0)
def produces (p : Table) (g : Graph) := ∀ w, g.E w → g.W w → w.real →
  (g.lab w).val = some ((p w).eval (value g)).toNat
def allowed (p : Table) (g : Graph) :=
  produces p g ∧ (replaceData g (semantic p)).Legal

-- Source-level statements must hold across all outcomes of all local
-- implementations satisfying the expression equivalence contract.
theorem refine {p q : Table} {g : Graph} (eq : Equiv p q)
    (exec : produces q g) (cover : incl (syntactic q) g.data) (ok : g.Legal) :
    allowed p g := by
  constructor
  · intro w e write real
    rw [eq w]; exact exec _ e write real
  apply shrink ok
  exact fun _ w dep => cover (required (eq w) dep)

theorem invariant {p q : Table} (eq : Equiv p q) (g : Graph) :
    allowed p g ↔ allowed q g := by
  have data : semantic p = semantic q := by
    funext r w; exact propext (dependsInvariant (eq w))
  unfold Equiv Equivalent at eq
  simp only [allowed,data,produces,eq]

-- Every true copy depends on the copied read, even when the observed value
-- was zero. Testing only the value in the current execution would be unsound.
theorem copied (r : Event) : Depends r (.read r) := by
  refine ⟨fun _ => 0,fun i => if i = r then 1 else 0,?_,?_⟩
  · intro i ne; simp [ne]
  simp [Expr.eval]

def fold (x : Expr) : Expr :=
  .binary (· &&& ·) (.binary (· ||| ·) x (.lit 1)) (.lit 1)
theorem simplify (x) : Equivalent (fold x) (.lit 1) :=
  fun ρ => Fold.foldValue (x.eval ρ)

open IMM.Fold
def two (f : Expr → Expr) : Table := fun i =>
  if i = b then f (.read a) else if i = d then f (.read c) else .lit 0

theorem bothOne : allowed (two fold) G := by
  let q := two (fun _ => .lit 1)
  have eq : Equiv (two fold) q := by
    intro i; unfold q two
    split
    · exact simplify _
    split
    · exact simplify _
    exact fun _ => rfl
  apply refine eq _ _ optimizedAllowed
  · intro w e wr real
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact False.elim wr | exact False.elim real
  intro i j h
  unfold syntactic q two at h
  split at h
  · exact False.elim h
  split at h <;> exact False.elim h

theorem copyCycleImpossible {g : Graph} (h : allowed (two id) g)
    (bc : g.rfe b c) (da : g.rfe d a) : False := by
  apply Graph.dependentLB (a := a) (b := b) (c := c) (d := d) h.2 _ bc _ da
  · exact copied a
  exact copied c

theorem publish {p g} {i j k l w} (ok : allowed p g)
    (seq : g.sb i j) (rel : g.RelOrd j) (seen : g.rf j k) (acq : g.Acq k)
    (tail : g.sb k l) (read : g.rf w l) : ¬g.co w i :=
  Graph.publication (g := replaceData g (semantic p)) ok.2 seq rel seen acq tail read
end Source
