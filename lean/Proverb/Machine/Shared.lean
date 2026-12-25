/-
A place that several handles share, such as the inside of a lock, and what
may be stored there (`Owns.lean`, `Kinds.Apart`).

The Corp here keeps such places. A block is held whole by the one who got it
(`root`), or it is a shared cell: then any number of handles own it together,
and at most one guard may change it. Each cell takes values of one type, `lab`.

Every type of value here may not be lost. A `flat` holds no handle. A `node n`
holds a handle to a cell whose type has a level below `n`. A `chain` holds one
to a box with another `chain`, as a linked list does. A `loop` holds a handle
to any cell of `loop`s, as a graph node behind a lock does.

A guard can store in the cell while others hold handles to it
(`shared_store`), and the others own the place too (`not_alone`). Storing a
`flat`, a `node` or a `chain` is fine all the same (`flat_keeps`,
`node_keeps`, `chain_keeps`). A `loop`
is refused (`loop_leads_back`), and has to be: one that holds the handle to
its own cell is lost with every book in order (`loop_lost`).
-/
import Proverb.Machine.Owns

namespace Proverb.Machine.Shared
open Charter ByteHeap

inductive STy where
  | flat
  | node (level : Nat)
  | loop
  | chain
  deriving DecidableEq

inductive SV where
  | flat
  | handle (cell : Nat)
  deriving DecidableEq

/-- Every other cell is a box, which one owner has; the rest are behind a
    lock. A program would tell them apart by their Corp or by their type. -/
def box (i : Nat) : Bool := i % 2 == 0

variable (lab : Nat → STy)

/-- Which handles a value of each type may hold. -/
def Typed : SV → STy → Prop
  | .flat, .flat => True
  | .handle j, .node n => (∃ k, lab j = .node k ∧ k < n) ∨ lab j = .flat
  | .handle j, .loop => lab j = .loop
  | .handle j, .chain => lab j = .chain ∧ box j = true
  | _, _ => False

noncomputable instance : ∀ v t, Decidable (Typed lab v t) := fun _ _ => Classical.propDecidable _

/-- One byte each. The whole of a value is its logical part, and none may be
    lost. -/
noncomputable def vals : Values where
  Ty := STy
  V := SV
  G := SV
  size _ := 1
  align _ := 1
  hasTy := Typed lab
  encode _ := [.data 0]
  ghost v := v
  decode t bs g := if Typed lab g t ∧ bs = [.data 0] then some g else none
  copyable _ := False
  plain _ := none
  plain_copyable _ _ h := by cases h
  align_pos _ := by decide
  align_dvd_size _ := by decide
  encode_len _ _ _ := rfl
  roundtrip v t h := by simp [h]
  decode_ty t bs g v h := by split at h <;> simp_all
  decode_ghost t bs g v h := by split at h <;> simp_all

/-! ### The claims -/

/-- What is claimed of one block. -/
@[ext] structure Part where
  root : Own (Nat × Nat)
  handles : Nat
  guards : Nat

instance : Charter Part where
  join x y := ⟨join x.root y.root, x.handles + y.handles, x.guards + y.guards⟩
  valid x := valid x.root ∧ x.guards ≤ 1
  empty := ⟨empty, 0, 0⟩
  comm _ _ := Part.ext (comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _)
  assoc _ _ _ := Part.ext (assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  unit _ := Part.ext (unit _) (Nat.add_zero _) (Nat.add_zero _)
  valid_part _ _ h := ⟨valid_part _ _ h.1, Nat.le_trans (Nat.le_add_right _ _) h.2⟩
  valid_empty := ⟨valid_empty, Nat.zero_le _⟩

abbrev Pt := Nat → Part

abbrev fam : Family := ⟨fun _ => Pt, fun _ => inferInstance⟩

def at' (i : Nat) (p : Part) : Pt := fun j => if j = i then p else empty

/-- What the books say of a live block with the claims `p` out. -/
inductive Good (i : Nat) (b : Block (vals lab)) (p : Part) : Prop
  | whole : p = ⟨.held (b.size, b.align), 0, 0⟩ → b.recs = [] → Good i b p
  | shared : p.root = .none → 1 ≤ p.handles → 1 ≤ b.size →
      (∀ r ∈ b.recs, r.off = 0 ∧ r.cell = 0 ∧ r.ty = lab i) →
      (1 ≤ p.guards → b.recs = []) → Good i b p

def Books (v : View (vals lab)) (x : Pt) : Prop :=
  valid x ∧ ∀ i, match v i with
    | none => x i = empty
    | some b => Good lab i b (x i)

variable {lab}

theorem Books.live {v : View (vals lab)} {x : Pt} (h : Books lab v x) {i : Nat}
    (ne : x i ≠ empty) : ∃ b, v i = some b ∧ Good lab i b (x i) := by
  have := h.2 i
  cases e : v i with
  | none => simp only [e] at this; exact absurd this ne
  | some b => simp only [e] at this; exact ⟨b, rfl, this⟩

theorem root_alone {x : Pt} {i n al : Nat} (ok : valid (join x (at' i ⟨.held (n, al), 0, 0⟩)))
    {v : View (vals lab)} (h : Books lab v (join x (at' i ⟨.held (n, al), 0, 0⟩))) :
    x i = empty ∧ ∃ b, v i = some b ∧ b.recs = [] := by
  have hi : (join x (at' i ⟨.held (n, al), 0, 0⟩)) i = join (x i) ⟨.held (n, al), 0, 0⟩ := by
    show join (x i) (at' i _ i) = _; simp [at']
  have r := Own.alone (x := (x i).root) (a := (n, al)) (by have := (ok i).1; rw [hi] at this; exact this)
  have rt : (join (x i) (⟨.held (n, al), 0, 0⟩ : Part)).root = .held (n, al) := by
    show join (x i).root (Own.held (n, al)) = _; rw [r]; rfl
  obtain ⟨b, hv, g⟩ := h.live (i := i) (by
    rw [hi]; intro e; rw [e] at rt; cases rt)
  rw [hi] at g
  cases g with
  | whole e none =>
    refine ⟨Part.ext r ?_ ?_, b, hv, none⟩
    · have := congrArg Part.handles e; exact this
    · have := congrArg Part.guards e; exact this
  | shared e => rw [rt] at e; cases e

variable (lab)

noncomputable def corp (t : Nat) : Corp (vals lab) fam t where
  books := Books lab
  born a n al := at' a.blk ⟨.held (n, al), 0, 0⟩
  books_empty := ⟨valid_empty, fun _ => rfl⟩
  books_valid _ _ h := h.1
  born_ok v x i n al h hi := by
    have xi : x i = empty := by have := h.2 i; rwa [hi] at this
    have new : ∀ j, (join x (at' i ⟨.held (n, al), 0, 0⟩)) j =
        if j = i then ⟨.held (n, al), 0, 0⟩ else x j := by
      intro j
      show join (x j) (at' i _ j) = _
      by_cases e : j = i
      · subst e; simp only [at', ite_true, xi]; exact unit_left _
      · simp only [at', e, ite_false]; exact unit _
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [new]
      by_cases e : j = i
      · simp only [e, ite_true]; exact ⟨by simp [valid], Nat.zero_le _⟩
      · simp only [e, ite_false]; exact h.1 j
    · rw [new]
      by_cases e : j = i
      · simp only [View.put, e, ite_true]; exact .whole rfl rfl
      · simp only [View.put, e, ite_false]; exact h.2 j
  retire_ok v x i n al h := by
    refine ⟨valid_part _ _ h.1, fun j => ?_⟩
    by_cases e : j = i
    · subst e; simp only [View.drop, ite_true]; exact (root_alone h.1 h).1
    · have := h.2 j
      simp only [View.drop, e, ite_false]
      have same : (join x (at' i ⟨.held (n, al), 0, 0⟩)) j = x j := by
        show join (x j) (at' i _ j) = _
        simp only [at', e, ite_false]; exact unit _
      rwa [same] at this
  born_live v x i n al h := by obtain ⟨_, b, hb, _⟩ := root_alone h.1 h; exact ⟨b, hb⟩

/-- A stored handle holds one handle, in the Corp with tag 0. -/
noncomputable def setting : Setting where
  Vs := vals lab
  F := fam
  gst g := match g with
    | .flat => empty
    | .handle j => Holding.single 0 (at' j ⟨.none, 1, 0⟩)
  gst_copy _ h := h.elim
  C := corp lab

/-- Every handle owns a part of its cell. -/
def owning (t : Nat) : Owning ((setting lab).C t) where
  owns x l := l = ⟨⟨l.addr.blk, 0⟩, 0⟩ ∧ 1 ≤ (x l.addr.blk).handles
  owns_empty _ h := by have := h.2; exact absurd this (by show ¬ 1 ≤ 0; decide)
  owns_join x y l _ := by
    show _ ∧ 1 ≤ (x _).handles + (y _).handles ↔ _
    constructor
    · rintro ⟨e, h⟩
      by_cases h1 : 1 ≤ (x l.addr.blk).handles
      · exact .inl ⟨e, h1⟩
      · exact .inr ⟨e, by omega⟩
    · rintro (⟨e, h⟩ | ⟨e, h⟩) <;> exact ⟨e, by omega⟩
  owns_stored v x i b r h hb hr _ := by
    have g := h.2 i
    rw [hb] at g
    cases g with
    | whole _ none => rw [none] at hr; cases hr
    | shared _ one _ at_ _ =>
      obtain ⟨h1, h2, _⟩ := at_ r hr
      exact ⟨by simp [Rec.loc, h1, h2], one⟩

/-- A kind is a type and whether it lies in a box. A handle says both of its
    cell. -/
def kinds : Kinds (owning lab) where
  K := Bool × STy
  fits ty _ k := ty = k.2
  says _ _ l k := k = (box l.addr.blk, lab l.addr.blk)
  says_true t v y z i b r h _ hb _ hr _ := by
    have g := h.2 i
    rw [hb] at g
    cases g with
    | whole _ none => rw [none] at hr; cases hr
    | shared _ _ _ at_ _ => exact ⟨_, rfl, (at_ r hr).2.2⟩

/-! ### A store in a shared cell -/

theorem view_set {Vs : Values} (m : Mem Vs) (i : Nat) (b : Block Vs) (lv : b.live = true) (t j : Nat) :
    (m.set i b).view t j =
      if j = i then (if b.tag = t then some b else none) else m.view t j := by
  by_cases e : j = i <;> simp [Mem.view, Mem.live, Mem.set_blocks, e, lv]

theorem view_other {Vs : Values} {m : Mem Vs} {i t : Nat} {b : Block Vs} (hl : m.live i = some b)
    (ne : b.tag ≠ t) : m.view t i = none := by simp [Mem.view, hl, ne]

def cell (i : Nat) : Loc := ⟨⟨i, 0⟩, 0⟩

/-- The guard's holder stores in the cell, whatever others hold. -/
theorem shared_store {i : Nat} {v : SV} (ht : Typed lab v (lab i)) :
    Triple (setting lab) 0 (at' i ⟨.none, 1, 1⟩) (.store (lab i) (cell i) v)
      (fun _ => at' i ⟨.none, 1, 0⟩) := by
  intro m (rest : Pt) hm (h : Books lab (m.view 0) (join (R := Pt) (at' i ⟨.none, 1, 1⟩) rest))
  have hi : ∀ p : Part, (join (R := Pt) (at' i p) rest) i = join p (rest i) := by
    intro p; show join (at' i p i) (rest i) = _; simp [at']
  have off : ∀ (p : Part) j, j ≠ i → (join (R := Pt) (at' i p) rest) j = rest j := by
    intro p j e; show join (at' i p j) (rest j) = _
    simp only [at', e, ite_false]; exact unit_left _
  obtain ⟨b, hv, g⟩ := h.live (i := i) (by
    rw [hi]; intro e
    have := congrArg Part.handles e
    change 1 + (rest i).handles = 0 at this; omega)
  rw [hi] at g
  obtain ⟨hl, tg⟩ : m.live i = some b ∧ b.tag = 0 := by
    unfold Mem.view at hv
    split at hv
    · split at hv
      · cases hv; exact ⟨by assumption, by assumption⟩
      · cases hv
    · cases hv
  cases g with
  | whole e =>
    have := congrArg Part.handles e
    change 1 + (rest i).handles = 0 at this; omega
  | shared rt one sz at_ gd =>
    have clear : b.recs = [] := gd (by show 1 ≤ 1 + _; omega)
    refine ⟨fun f => f ⟨_, _, Step.store m (lab i) (cell i) v b ht hl
      ⟨show 0 + 1 ≤ b.size by omega, Nat.zero_mod _, Nat.one_dvd _⟩
      (fun r hr => by rw [clear] at hr; cases hr)⟩, ?_⟩
    intro r m' s
    cases s with
    | store _ _ _ b0 _ hl0 _ _ =>
      obtain rfl : b = b0 := by
        have : m.live i = some b0 := hl0
        rw [hl] at this; exact Option.some.inj this
      have lv := (Mem.live_some hl).2
      let nb : Block (vals lab) := { b with
        bytes := b.write 0 [.data 0], recs := ⟨0, 0, lab i, v⟩ :: b.kept (cell i) 1 1 }
      have view : ∀ t j, (m.set i nb).view t j =
          if j = i then (if b.tag = t then some nb else none) else m.view t j :=
        view_set (Vs := vals lab) m i nb lv
      refine ⟨fun d ne => funext fun j => (view d j).trans ?_,
        (?_ : Books lab ((m.set i nb).view 0) (join (R := Pt) (at' i ⟨.none, 1, 0⟩) rest))⟩
      · by_cases e : j = i
        · subst e
          refine (ite_eq_left rfl).trans ((ite_eq_right (by rw [tg]; exact Ne.symm ne)).trans ?_)
          exact (view_other (Vs := vals lab) hl (by rw [tg]; exact Ne.symm ne)).symm
        · simp [e]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases e : j = i
        · subst e
          have := h.1 j
          rw [hi] at this ⊢
          exact ⟨this.1, by have := this.2; change 1 + _ ≤ 1 at this; show 0 + _ ≤ 1; omega⟩
        · have := h.1 j; rw [off _ _ e] at this ⊢; exact this
      · have hj := h.2 j
        rw [view]
        by_cases e : j = i
        · subst e
          simp only [ite_true, tg]
          rw [hi]
          refine .shared rt one sz ?_ ?_
          · intro r hr
            have : r = ⟨0, 0, lab j, v⟩ := by
              simpa [nb, Block.kept, clear] using hr
            subst this; exact ⟨rfl, rfl, rfl⟩
          · intro g1
            have := (h.1 j).2
            rw [hi] at this
            change 1 + _ ≤ 1 at this
            change 1 ≤ 0 + _ at g1
            omega
        · simp only [e, ite_false]
          rw [off _ _ e] at hj ⊢
          exact hj

/-- Others may own the place then. So the rule that asks to be alone there
    refuses every store in a shared cell. -/
theorem not_alone (i : Nat) : ¬ (owning lab 0).Alone (at' i ⟨.none, 1, 0⟩) (cell i) := by
  intro h
  refine h (at' i ⟨.none, 1, 0⟩) (fun j => ?_) ⟨rfl, by simp [cell, at']⟩
  show valid (join (at' i _ j) (at' i _ j))
  by_cases e : j = i <;> simp only [at', e, ite_true, ite_false] <;>
    exact ⟨by simp [valid, join, Own.combine, empty], by simp [join, empty]⟩

/-! ### Which types lead back to themselves -/

/-- Only a handle leads anywhere: to the type of its cell. -/
theorem may {a b : Bool × STy} (h : (kinds lab).May a b) : ∃ j, Typed lab (.handle j) a.2 ∧ b = (box j, lab j) := by
  obtain ⟨v, ty, t, l, ht, e, ⟨_, o⟩, s⟩ := h
  cases (show ty = a.2 from e)
  cases v with
  | flat => exact absurd o (by show ¬ 1 ≤ 0; decide)
  | handle j =>
    refine ⟨j, ht, ?_⟩
    have : l.addr.blk = j := by
      apply Classical.byContradiction
      intro ne
      change 1 ≤ (Holding.single (F := fam) 0 (at' j ⟨.none, 1, 0⟩) t l.addr.blk).handles at o
      by_cases e : 0 = t
      · subst e; rw [Holding.single_same] at o; simp [at', ne, empty] at o
      · rw [Holding.single_ne _ e] at o; exact absurd o (by show ¬ 1 ≤ 0; decide)
    exact this ▸ s

theorem flat_open (b : Bool) : ¬ Relation.TransGen (kinds lab).May (b, .flat) (b, .flat) := by
  intro h
  have : ∀ a c, Relation.TransGen (kinds lab).May a c → a.2 ≠ .flat := by
    intro a c h
    induction h with
    | single h => obtain ⟨_, t, _⟩ := may lab h; intro e; rw [e] at t; exact t
    | tail _ _ ih => exact ih
  exact this _ _ h rfl

theorem node_open (b : Bool) (n : Nat) :
    ¬ Relation.TransGen (kinds lab).May (b, .node n) (b, .node n) := by
  intro h
  have : ∀ c, Relation.TransGen (kinds lab).May (b, .node n) c →
      (∃ k, c.2 = .node k ∧ k < n) ∨ c.2 = .flat := by
    intro c h
    induction h with
    | single h => obtain ⟨j, t, rfl⟩ := may lab h; exact t
    | tail _ h ih =>
      obtain ⟨j, t, rfl⟩ := may lab h
      rcases ih with ⟨k, e, lt⟩ | e
      · rw [e] at t
        rcases t with ⟨k', e', lt'⟩ | e'
        · exact .inl ⟨k', e', Nat.lt_trans lt' lt⟩
        · exact .inr e'
      · rw [e] at t; exact t.elim
  rcases this _ h with ⟨k, e, lt⟩ | e
  · cases e; exact Nat.lt_irrefl _ lt
  · cases e

/-- A `chain` owns more `chain`s, but each in a box. So none leads to one
    behind a lock. -/
theorem chain_open : ¬ Relation.TransGen (kinds lab).May (false, .chain) (false, .chain) := by
  intro h
  have : ∀ c, Relation.TransGen (kinds lab).May (false, .chain) c → c = (true, .chain) := by
    intro c h
    induction h with
    | single h => obtain ⟨j, ⟨t, b⟩, rfl⟩ := may lab h; rw [t, b]
    | tail _ h ih =>
      obtain ⟨j, t, rfl⟩ := may lab h
      rw [ih] at t; rw [t.1, t.2]
  cases this _ h

/-- So a store of a `flat` in a shared cell is allowed. -/
theorem flat_keeps {i : Nat} (e : lab i = .flat) :
    Keeps (S := setting lab) (kinds lab) 0 (.store (lab i) (cell i) .flat)
      (fun _ => at' i ⟨.none, 1, 0⟩) := by
  intro _ _ rest k _ _ s _
  cases (show k = (box i, lab i) from s)
  rw [e]; exact flat_open lab _

/-- And of a `node`, whose handle leads to a lower level. -/
theorem node_keeps {i j n : Nat} (e : lab i = .node n) :
    Keeps (S := setting lab) (kinds lab) 0 (.store (lab i) (cell i) (.handle j))
      (fun _ => at' i ⟨.none, 1, 0⟩) := by
  intro _ _ rest k _ _ s _
  cases (show k = (box i, lab i) from s)
  rw [e]; exact node_open lab _ n

/-- And of a `chain`, a linked list, if the cell is not itself a box. -/
theorem chain_keeps {i j : Nat} (e : lab i = .chain) (lock : box i = false) :
    Keeps (S := setting lab) (kinds lab) 0 (.store (lab i) (cell i) (.handle j))
      (fun _ => at' i ⟨.none, 1, 0⟩) := by
  intro _ _ rest k _ _ s _
  cases (show k = (box i, lab i) from s)
  rw [e, lock]; exact chain_open lab

theorem loop_leads_back {i : Nat} (e : lab i = .loop) :
    (kinds lab).May (box i, .loop) (box i, .loop) :=
  ⟨.handle i, .loop, 0, cell i, e, rfl, ⟨rfl, by
    show 1 ≤ (Holding.single (F := fam) 0 (at' i ⟨.none, 1, 0⟩) 0 i).handles
    rw [Holding.single_same]; simp [at']⟩, congrArg (Prod.mk (box i)) e.symm⟩

/-! ### What the rule prevents -/

/-- One cell, and in it the handle to itself. -/
noncomputable def tiedBlock : Block (vals lab) :=
  { tag := 0, size := 1, align := 1, live := true, bytes := fun _ => .data 0,
    recs := [⟨0, 0, lab 0, .handle 0⟩] }

noncomputable def tied : Mem (vals lab) where
  blocks j := if j = 0 then some (tiedBlock lab) else none
  next := 1

/-- Every book is in order, the program holds nothing, and a value is there
    that may not be lost. -/
theorem loop_lost (e : lab 0 = .loop) : Typed lab (.handle 0) (lab 0) ∧
    Inv (setting lab) ⟨tied lab, empty⟩ ∧
    Stored (S := setting lab) (tied lab) 0 0 ⟨0, 0, lab 0, .handle 0⟩ ∧
    ¬ (vals lab).copyable (.handle 0) := by
  refine ⟨by rw [e]; exact e, ⟨⟨fun j h => ?_, fun j b h => ?_⟩, fun t => ?_⟩, ⟨_, rfl, rfl, List.mem_singleton.mpr rfl⟩, id⟩
  · have : j ≠ 0 := by simp only [tied] at h; omega
    show (if j = 0 then _ else none) = none
    rw [ite_eq_right this]
  · by_cases e : j = 0
    · subst e
      obtain rfl : tiedBlock lab = b := Option.some.inj h
      exact ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun f => by cases f⟩
    · simp [tied, e] at h
  · have rt : recTotal (setting lab) (tied lab) t =
        Holding.single (F := fam) 0 (at' 0 ⟨.none, 1, 0⟩) t := by
      show join (join _ empty) empty = _
      rw [unit, unit]; rfl
    show Books lab _ (join empty _)
    rw [rt, unit_left]
    by_cases e : 0 = t
    · subst e
      rw [Holding.single_same]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases e : j = 0 <;> simp only [at', e, ite_true, ite_false]
        · exact ⟨by simp [valid], Nat.zero_le _⟩
        · exact valid_empty
      · by_cases e : j = 0
        · subst e
          refine .shared rfl (Nat.le_refl _) (Nat.le_refl _) (fun r hr => ?_) (fun g => ?_)
          · cases List.mem_singleton.mp hr; exact ⟨rfl, rfl, rfl⟩
          · exact absurd g (by show ¬ 1 ≤ 0; decide)
        · simp [Mem.view, Mem.live, tied, tiedBlock, at', e]
    · rw [Holding.single_ne _ e]
      refine ⟨valid_empty, fun j => ?_⟩
      have : (tied lab).view t j = none := by
        by_cases ej : j = 0 <;> simp [Mem.view, Mem.live, tied, tiedBlock, ej, e]
      show (match (tied lab).view t j with | none => _ | some b => _)
      rw [this]; rfl

end Proverb.Machine.Shared
