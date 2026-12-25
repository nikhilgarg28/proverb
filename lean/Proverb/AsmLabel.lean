/-
What the code after a label of asm code knows (RFC 0121 `asm.label`,
`asm.label.facts`), and why it is true.

Asm code is a graph. A node is a program point, and an edge is what one
instruction does on one way out of it. A jump that may or may not jump has
two edges, and the step of each says what is known of `taken` there. Logical
variables are places too, so a kept binding's template is a part of what a
label asks for: each way in proves it for the places as they are then.

The rule carries facts to a label `l` from its branch point `d`, but for what
the paths between them change. The model gives this region a certificate, a
set of points `inR`. One look at each edge checks it, and it settles both
questions at once: that every way to `l` passes `d`, and what may have
changed since. `sound` says that what is known at a point is true whenever
the code gets there. `spec_region` says that the region of the rule's own
words has a certificate, and `region_least` that it is the smallest.

Not modelled: which places are initialized, moved out or lent at a label,
and tables of labels but as several edges out of one point.
-/

namespace Proverb.AsmLabel

abbrev Store (X V : Type) := X → V

/-- One instruction on one way out of a point. `step` is what it may do,
    `writes` the places it is said to change. -/
structure Edge (P X V : Type) where
  src : P
  dst : P
  writes : X → Prop
  step : Store X V → Store X V → Prop

/-- `s` and `t` differ at most in `w`. -/
def agree {X V : Type} (w : X → Prop) (s t : Store X V) : Prop := ∀ x, ¬ w x → s x = t x

structure Code (P X V : Type) where
  entry : P
  init : Store X V → Prop
  edges : Edge P X V → Prop
  /-- An instruction changes only what it says (`asm.instr`: a trusted fact). -/
  frame : ∀ e, edges e → ∀ s s', e.step s s' → agree e.writes s' s

variable {P X V : Type}

/-- The code gets to a point with a store. -/
inductive Reach (c : Code P X V) : P → Store X V → Prop
  | start {s} : c.init s → Reach c c.entry s
  | next {e s s'} : c.edges e → Reach c e.src s → e.step s s' → Reach c e.dst s'

/-! ## The rule -/

/-- What the checker has for one label. -/
structure Label (P X V : Type) where
  at_ : P
  needs : Store X V → Prop
  /-- The branch point. -/
  from_ : P
  /-- The points between the branch point and the label. -/
  inR : P → Prop
  /-- What may change between them. -/
  changed : X → Prop

/-- The certificate of a label. No path is searched: each condition is about
    one edge. -/
structure Label.Ok (c : Code P X V) (l : Label P X V) : Prop where
  here : l.inR l.at_
  outside : ¬ l.inR c.entry
  closed : ∀ e, c.edges e → l.inR e.dst → l.inR e.src ∨ e.src = l.from_
  writes : ∀ e, c.edges e → l.inR e.dst → ∀ x, e.writes x → l.changed x

/-- What the code after a label knows: its `needs`, and all that was known at
    the branch point of a store that differs only in what may have changed. -/
def after (known : P → Store X V → Prop) (l : Label P X V) (s : Store X V) : Prop :=
  l.needs s ∧ ∃ t, known l.from_ t ∧ agree l.changed s t

/-- `known` is what the checker takes to be known at each point. -/
structure Checked (c : Code P X V) (labels : Label P X V → Prop)
    (known : P → Store X V → Prop) : Prop where
  start : ∀ s, c.init s → known c.entry s
  /-- An ordinary point has one way in, and knows what the instruction says. -/
  step : ∀ e, c.edges e → (∀ l, labels l → l.at_ ≠ e.dst) →
    ∀ s s', known e.src s → e.step s s' → known e.dst s'
  ok : ∀ l, labels l → l.Ok c
  /-- Each way into a label proves its `needs`. -/
  wayIn : ∀ l, labels l → ∀ e, c.edges e → e.dst = l.at_ →
    ∀ s s', known e.src s → e.step s s' → l.needs s'
  label : ∀ l, labels l → ∀ s, after known l s → known l.at_ s

/-- What is known at a point is true whenever the code gets there. -/
theorem sound {c : Code P X V} {labels : Label P X V → Prop} {known : P → Store X V → Prop}
    (h : Checked c labels known) {p : P} {s : Store X V} (r : Reach c p s) : known p s := by
  suffices known p s ∧ ∀ l, labels l → l.inR p → ∃ t, known l.from_ t ∧ agree l.changed s t from
    this.1
  induction r with
  | start hi => exact ⟨h.start _ hi, fun l hl hp => absurd hp (h.ok l hl).outside⟩
  | @next e s s' he _ hs ih =>
    have carried : ∀ l, labels l → l.inR e.dst →
        ∃ t, known l.from_ t ∧ agree l.changed s' t := by
      intro l hl hp
      have ok := h.ok l hl
      have same : agree l.changed s' s := fun x hx =>
        c.frame e he s s' hs x fun hw => hx (ok.writes e he hp x hw)
      cases ok.closed e he hp with
      | inl hr =>
        obtain ⟨t, ht, hst⟩ := ih.2 l hl hr
        exact ⟨t, ht, fun x hx => (same x hx).trans (hst x hx)⟩
      | inr hd => exact ⟨s, hd ▸ ih.1, same⟩
    refine ⟨?_, carried⟩
    by_cases hl : ∃ l, labels l ∧ l.at_ = e.dst
    · obtain ⟨l, hl, hat⟩ := hl
      have hn := h.wayIn l hl e he hat.symm s s' ih.1 hs
      exact hat ▸ h.label l hl s' ⟨hn, carried l hl (hat ▸ (h.ok l hl).here)⟩
    · exact h.step e he (fun l h1 h2 => hl ⟨l, h1, h2⟩) s s' ih.1 hs

/-- `f` is about `on` alone. -/
def About (on : X → Prop) (f : Store X V → Prop) : Prop :=
  ∀ s t, (∀ x, on x → s x = t x) → f t → f s

/-- The rule as it is written: a fact known at the branch point is known
    after the label if nothing that it is about may have changed. -/
theorem keeps {known : P → Store X V → Prop} {l : Label P X V} {on : X → Prop}
    {f : Store X V → Prop} (hf : About on f) (hk : ∀ t, known l.from_ t → f t)
    (hu : ∀ x, on x → ¬ l.changed x) {s : Store X V} (h : after known l s) : f s :=
  let ⟨_, t, ht, ha⟩ := h
  hf s t (fun x hx => ha x (hu x hx)) (hk t ht)

/-! ## The certificate and the words of the rule -/

/-- A path that does not visit `d`, its ends included. -/
inductive Avoids (c : Code P X V) (d : P) : P → P → Prop
  | refl {p} : p ≠ d → Avoids c d p p
  | cons {e q} : c.edges e → e.src ≠ d → Avoids c d e.dst q → Avoids c d e.src q

theorem Avoids.trans {c : Code P X V} {d p q r : P} (h : Avoids c d p q)
    (k : Avoids c d q r) : Avoids c d p r := by
  induction h with
  | refl _ => exact k
  | cons he hn _ ih => exact .cons he hn (ih k)

theorem Avoids.left {c : Code P X V} {d p q : P} (h : Avoids c d p q) : p ≠ d := by
  cases h <;> assumption

/-- Every path from the start to `p` passes `d`. -/
def Dominates (c : Code P X V) (d p : P) : Prop := ¬ Avoids c d c.entry p

/-- "What is changed on a path from there to the label": the paths that do
    not come back to the branch point. -/
def between (c : Code P X V) (d l : P) (p : P) : Prop := Avoids c d p l

def changes (c : Code P X V) (d l : P) (x : X) : Prop :=
  ∃ e, c.edges e ∧ between c d l e.dst ∧ e.writes x

/-- The region in the words of the rule has a certificate. -/
theorem spec_region (c : Code P X V) {d l : P} (needs : Store X V → Prop) (hne : l ≠ d)
    (hd : Dominates c d l) :
    Label.Ok c ⟨l, needs, d, between c d l, changes c d l⟩ where
  here := .refl hne
  outside := hd
  closed e he hp := by
    by_cases h : e.src = d
    · exact .inr h
    · exact .inl (.cons he h hp)
  writes e he hp x hx := ⟨e, he, hp, hx⟩

/-- Any certificate covers that region, so none makes more known. -/
theorem region_least {c : Code P X V} {l : Label P X V} (ok : l.Ok c) {p : P}
    (h : between c l.from_ l.at_ p) : l.inR p := by
  have go : ∀ p q, Avoids c l.from_ p q → l.inR q → l.inR p := by
    intro p q h
    induction h with
    | refl _ => exact id
    | cons he hn _ ih => exact fun hq => (ok.closed _ he (ih hq)).resolve_right hn
  exact go p _ h ok.here

theorem changes_least {c : Code P X V} {l : Label P X V} (ok : l.Ok c) {x : X}
    (h : changes c l.from_ l.at_ x) : l.changed x :=
  let ⟨e, he, hp, hx⟩ := h
  ok.writes e he (region_least ok hp) x hx

/-- A certificate shows that its branch point is one. -/
theorem dominates {c : Code P X V} {l : Label P X V} (ok : l.Ok c) :
    Dominates c l.from_ l.at_ := fun h => ok.outside (region_least ok h)

/-- What is declared before the branch point on every path to it is not
    declared again on the way to the label: the names in scope at the branch
    point mean the same after the label. `first` is the start of a path to
    the branch point up to that declaration. -/
theorem names_stay {c : Code P X V} {d l q : P} (hd : Dominates c d l)
    (first : Avoids c d c.entry q) : ¬ between c d l q := fun h => hd (first.trans h)

/-! ## An executable checker -/

/-- An edge as the checker sees it. -/
structure Line where
  src : Nat
  dst : Nat
  writes : List Nat
  deriving Repr, DecidableEq

/-- One look at each line. -/
def check (lines : List Line) (entry l d : Nat) (region changed : List Nat) : Bool :=
  region.contains l && !region.contains entry &&
  lines.all fun e => !region.contains e.dst ||
    ((region.contains e.src || e.src == d) && e.writes.all changed.contains)

/-- The points that lead to `l` without passing `d`. Not trusted: `check`
    looks at what it returns. -/
def region (lines : List Line) (l d : Nat) : List Nat :=
  let grow (r : List Nat) := lines.foldl (init := r) fun r e =>
    if r.contains e.dst && e.src != d && !r.contains e.src then e.src :: r else r
  lines.foldl (init := [l]) fun r _ => grow r

def changedIn (lines : List Line) (region : List Nat) : List Nat :=
  ((lines.filter (region.contains ·.dst)).flatMap (·.writes)).eraseDups

/-- What may change between `d` and `l`, or `none` if `d` is not a branch
    point of `l`. -/
def carried (lines : List Line) (entry l d : Nat) : Option (List Nat) :=
  let r := region lines l d
  let w := changedIn lines r
  if check lines entry l d r w then some w else none

/-- What `check` accepts is a certificate, for any code with these lines. -/
theorem check_ok {c : Code Nat Nat V} {lines : List Line} {l d : Nat} {r w : List Nat}
    (needs : Store Nat V → Prop)
    (hc : ∀ e, c.edges e → ∃ n ∈ lines, n.src = e.src ∧ n.dst = e.dst ∧
      ∀ x, e.writes x → x ∈ n.writes)
    (h : check lines c.entry l d r w = true) :
    Label.Ok c ⟨l, needs, d, (· ∈ r), (· ∈ w)⟩ := by
  simp only [check, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have line : ∀ e, c.edges e → e.dst ∈ r →
      (e.src ∈ r ∨ e.src = d) ∧ ∀ x, e.writes x → x ∈ w := by
    intro e he hr
    obtain ⟨n, hn, hs, hdst, hw⟩ := hc e he
    rcases h3 n hn with h | h
    · rw [hdst] at h
      exact absurd (List.contains_iff_mem.mpr hr) (by rw [h]; decide)
    · exact ⟨hs ▸ h.1, fun x hx => h.2 x (hw x hx)⟩
  exact {
    here := h1
    outside := fun hm => absurd (List.contains_iff_mem.mpr hm) (by rw [h2]; decide)
    closed := fun e he hr => (line e he hr).1
    writes := fun e he hr => (line e he hr).2 }

/-! ## Examples, and mistakes that the check must see -/

namespace Examples

/-- Places 0 `rax`, 1 `rcx`, 2 `rdi`, 3 `rbx`.
    `0: mov rbx, 7` · `1: 'next:` add rax · dec rcx · `3: jne 'next` · `4` -/
def loop : List Line :=
  [⟨0, 1, [3]⟩, ⟨1, 2, [0]⟩, ⟨2, 3, [1]⟩, ⟨3, 1, []⟩, ⟨3, 4, []⟩]

-- The branch point of `'next` is the end of line 0. The round changes
-- `rax` and `rcx`, so what was known of `rdi` stays known.
#guard (carried loop 0 1 0).map (·.contains 0) = some true
#guard (carried loop 0 1 0).map (·.contains 2) = some false
-- A point in the round is not a branch point: the first time, no path passed it.
#guard carried loop 0 1 3 = none

/-- `0: jne 'b` · `1: 'a:` write rdi · `2: jmp 'end` · `3: 'b:` write rcx ·
    `4: jne 'a` · `5: 'end:`. The way through `'b` goes back up in the text. -/
def crossed : List Line :=
  [⟨0, 1, []⟩, ⟨0, 3, []⟩, ⟨1, 2, [2]⟩, ⟨2, 5, []⟩, ⟨3, 4, [1]⟩, ⟨4, 1, []⟩, ⟨4, 5, []⟩]

-- At `'a` the write of `rcx`, which stands below it, may have run.
#guard carried crossed 0 1 0 = some [1]
#guard (carried crossed 0 5 0).map (·.contains 2) = some true
#guard (carried crossed 0 5 0).map (·.contains 1) = some true
-- `'b` and the line after it are on one of the two ways to `'end` only.
#guard carried crossed 0 5 3 = none

-- Planted mistakes: a write left out, a point left out, a wrong branch point.
#guard check crossed 0 1 0 [1, 4, 3] [1] = true
#guard check crossed 0 1 0 [1, 4, 3] [] = false
#guard check crossed 0 1 0 [1, 4] [1] = false
#guard check crossed 0 1 4 [1] [] = false

/-- Looking only at the lines between the branch point and the label in the
    text is wrong. `crossed` at `'a` with `rcx = 0` at the start: nothing
    stands between, and yet `rcx` is 1 there after the way through `'b`. -/
def write (x v : Nat) (s s' : Store Nat Nat) : Prop := s' = fun y => if y = x then v else s y

def bad : Code Nat Nat Nat where
  entry := 0
  init s := s 1 = 0
  edges e := e = ⟨0, 3, fun _ => False, fun s s' => s' = s⟩ ∨
    e = ⟨3, 4, (· = 1), write 1 1⟩ ∨ e = ⟨4, 1, fun _ => False, fun s s' => s' = s⟩
  frame := by
    rintro e (rfl | rfl | rfl) s s' h x hx
    · exact congrFun h x
    · have hx : x ≠ 1 := hx
      simp [show s' = _ from h, hx]
    · exact congrFun h x

theorem text_order_is_not_enough : ∃ s, Reach bad 1 s ∧ s 1 ≠ 0 := by
  have h0 : Reach bad 0 (fun _ => 0) := .start (c := bad) rfl
  have h3 := Reach.next (c := bad) (e := ⟨0, 3, fun _ => False, fun s s' => s' = s⟩) (Or.inl rfl)
    h0 rfl
  have h4 := Reach.next (c := bad) (e := ⟨3, 4, (· = 1), write 1 1⟩) (Or.inr (Or.inl rfl))
    h3 rfl
  have h1 := Reach.next (c := bad) (e := ⟨4, 1, fun _ => False, fun s s' => s' = s⟩)
    (Or.inr (Or.inr rfl)) h4 rfl
  exact ⟨_, h1, by simp⟩

end Examples

end Proverb.AsmLabel
