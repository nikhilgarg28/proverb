import Proverb.Machine.ByteViews

/- RFC 0258, design experiment. All results are conditional on *unary*
   layout facts, independently for each endpoint. No conversion axiom.
   From lean/: lake lean ../spikes/recast/Recast.lean -/
namespace Recast
open Proverb.Machine Proverb.Machine.Charter

abbrev Image := List AByte

/-- Semantic witnesses, inaccessible to a snapshot. One loan or cell has
    one realization across all its fragments in this observation. -/
structure Env where
  loan : Nat → Loc
  content : Nat → Image

inductive Byte where
  | data (b : UInt8)
  | pad
  | ptr (l : Loc) (i : Nat)
  | ref (loan i : Nat) (valid : Loc → Prop)
  | cell (id i : Nat) (allowed : Image → Prop)

def accepts (e : Env) : Byte → AByte → Prop
  | .data b, v => v = .data b
  | .pad, _ => True
  | .ptr l i, v => v = .ptr l.addr i
  | .ref k i p, v => v = .ptr (e.loan k).addr i ∧ p (e.loan k)
  | .cell k i p, v => (e.content k)[i]? = some v ∧ p (e.content k)

inductive Over : Byte → Byte → Prop where
  | data b : Over (.data b) (.data b)
  | pad b : Over b .pad
  | ptr l i : Over (.ptr l i) (.ptr l i)
  | ref k i {p q} : (∀ l, p l → q l) → Over (.ref k i p) (.ref k i q)
  | cell k i {p q} : (∀ m, p m ↔ q m) → Over (.cell k i p) (.cell k i q)

theorem Over.sound {a b v e} (h : Over a b) (r : accepts e a v) : accepts e b v := by
  cases h with
  | pad => trivial
  | ref _ _ f => exact ⟨r.1, f _ r.2⟩
  | cell _ _ f => exact ⟨r.1, (f _).mp r.2⟩
  | _ => exact r

theorem Over.trans {a b c} (h : Over a b) (k : Over b c) : Over a c := by
  cases k with
  | pad => exact .pad _
  | data => cases h; exact .data _
  | ptr => cases h; exact .ptr _ _
  | ref _ _ g => cases h with | ref _ _ f => exact .ref _ _ fun l r => g l (f l r)
  | cell _ _ g => cases h with | cell _ _ f => exact .cell _ _ fun m => (f m).trans (g m)

abbrev Mask := List Byte

def Matches (e : Env) : Mask → Image → Prop
  | [], [] => True
  | b :: bs, v :: vs => accepts e b v ∧ Matches e bs vs
  | _, _ => False

inductive Covers : Mask → Mask → Prop where
  | stop xs : Covers xs []
  | more {x y xs ys} : Over x y → Covers xs ys → Covers (x :: xs) (y :: ys)

variable {x y z : Mask} {m : Image} {e : Env}

theorem Covers.size (h : Covers x y) : y.length ≤ x.length := by
  induction h with
  | stop => exact Nat.zero_le _
  | more _ _ ih => exact Nat.succ_le_succ ih

theorem Covers.sound (h : Covers x y) (r : Matches e x m) :
    Matches e y (m.take y.length) := by
  induction h generalizing m with
  | stop => simp [Matches]
  | more a _ ih =>
    cases m with
    | nil => cases r
    | cons v vs => exact ⟨a.sound r.1, ih r.2⟩

theorem Covers.trans (h : Covers x y) (k : Covers y z) : Covers x z := by
  induction k generalizing x with
  | stop => exact .stop _
  | more a _ ih => cases h with | more b c => exact .more (b.trans a) (ih c)

theorem Covers.append {u v : Mask} (h : Covers x y) (eq : x.length = y.length)
    (k : Covers u v) : Covers (x ++ u) (y ++ v) := by
  induction h with
  | stop xs => cases xs <;> simp_all
  | more a _ ih => exact .more a (ih (Nat.succ.inj eq))

theorem noPadRead (b : UInt8) : ¬ Covers [.pad] [.data b] := by
  intro h; cases h with | more a _ => cases a

/-- Negative control: weaken the overlap test by allowing padding
    as a source of data. An uninitialized realization refutes soundness. -/
theorem weakOverlapFails (env : Env) :
    ∃ x y v, (Over x y ∨ x = .pad) ∧ accepts env x v ∧ ¬ accepts env y v :=
  ⟨.pad, .data 0, .uninit, .inr rfl, trivial, by simp [accepts]⟩

theorem noRetag {l l' : Loc} (ne : l.cell ≠ l'.cell) (i : Nat) :
    ¬ Covers [.ptr l i] [.ptr l' i] := by
  intro h; cases h with | more a _ => cases a; exact ne rfl

/-- Protected occurrences include the nominal duty even if its stake is empty.
    D is the domain of complete sealed identities, not just a type tag. -/
structure Rep (D : Type) where
  bytes : Mask
  parts : List D

variable {D : Type} {a b c : Rep D}

def Lends (a b : Rep D) := b.parts.Sublist a.parts
def Keeps (a b : Rep D) := a.parts = b.parts

structure Projects (a b : Rep D) : Prop where
  same : Covers a.bytes b.bytes
  lent : Lends a b

structure Exact (a b : Rep D) : Prop where
  same : Covers a.bytes b.bytes
  size : a.bytes.length = b.bytes.length
  keeps : Keeps a b

theorem Projects.then (p : Projects a b) (q : Projects b c) : Projects a c :=
  ⟨p.same.trans q.same, List.Sublist.trans q.lent p.lent⟩

theorem Exact.then (p : Exact a b) (q : Exact b c) : Exact a c :=
  ⟨p.same.trans q.same, p.size.trans q.size, Eq.trans p.keeps q.keeps⟩

theorem Exact.append {u v : Rep D} (p : Exact a b) (q : Exact u v) :
    Exact (D := D) ⟨a.bytes ++ u.bytes, a.parts ++ u.parts⟩
      ⟨b.bytes ++ v.bytes, b.parts ++ v.parts⟩ :=
  ⟨p.same.append p.size q.same, by simp [p.size, q.size],
   by
     change a.parts ++ u.parts = b.parts ++ v.parts
     rw [show a.parts = b.parts from p.keeps, show u.parts = v.parts from q.keeps]⟩

theorem Exact.sound (h : Exact a b) (r : Matches e a.bytes m)
    (width : m.length = a.bytes.length) : Matches e b.bytes m := by
  have k := h.same.sound r
  rwa [← h.size, ← width, List.take_length] at k

/-- The demands of a projection can be serviced in order, by distinct
    occurrences, while the lender retains its entire sequence. -/
theorem Lends.frame {R : Type} [Charter R] (p : Lends a b) (stake : D → R) :
    ∃ rest, big a.parts stake = join (big b.parts stake) rest := by
  unfold Lends at p
  generalize b.parts = ys at p ⊢
  generalize a.parts = xs at p ⊢
  induction p with
  | slnil => exact ⟨empty, (unit _).symm⟩
  | cons d _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨join (stake d) r, by rw [big_cons, hr, left_comm]⟩
  | cons_cons d _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r, by rw [big_cons, big_cons, hr, assoc]⟩

theorem noCopy (d : D) : ¬ Lends (D := D) ⟨[], [d]⟩ ⟨[], [d,d]⟩ := by
  intro h; exact Nat.not_succ_le_self 1 (List.Sublist.length_le h)

theorem noLoss (d : D) : ¬ Keeps (D := D) ⟨[], [d]⟩ ⟨[], []⟩ := by
  simp [Keeps]

/-- Total conversion on every valid content, in *both* directions.
    Each state includes all the duties of the current content. -/
def Allows (states : Rep D → Prop) (e : Env) (m : Image) :=
  ∃ a, states a ∧ m.length = a.bytes.length ∧ Matches e a.bytes m

def Total (A B : Rep D → Prop) := ∀ a, A a → ∃ b, B b ∧ Exact a b

theorem Total.write {A B : Rep D → Prop} (f : Total A B) (ok : Allows A e m) :
    Allows B e m := by
  obtain ⟨a, ha, len, read⟩ := ok
  obtain ⟨b, hb, cast⟩ := f a ha
  exact ⟨b, hb, len.trans cast.size, cast.sound read len⟩

theorem cell {A B : Rep D → Prop} (f : Total A B) (g : Total B A) (id i : Nat) (env : Env) :
    Over (.cell id i (Allows A env)) (.cell id i (Allows B env)) :=
  .cell _ _ fun _ => ⟨f.write, g.write⟩

theorem noByteToBool :
    ¬ Total (fun a : Rep Unit => ∃ b, a = ⟨[.data b], []⟩)
      (fun a => ∃ b : Bool, a = ⟨[.data (if b then 1 else 0)], []⟩) := by
  intro h
  obtain ⟨_, ⟨b, rfl⟩, p⟩ := h ⟨[.data 7], []⟩ ⟨7, rfl⟩
  have q := p.same
  cases b <;> cases q with | more a _ => cases a

/- Connection to the sequential machine. A type at given metadata has
   a fixed size. A point is a concrete realization of a snapshot. The
   environment and accounting function are common to both endpoints. -/
variable {S : Setting} {stake : D → Holding S.F}

structure Point (S : Setting) (stake : D → Holding S.F) (env : Env) where
  ty : S.Vs.Ty
  val : S.Vs.V
  desc : Rep D
  typed : S.Vs.hasTy val ty
  width : desc.bytes.length = S.Vs.size ty
  codec : ∀ bs : Image, bs.length = S.Vs.size ty →
    (S.Vs.decode ty bs (S.Vs.ghost val) = some val ↔ Matches env desc.bytes bs)
  account : S.gst (S.Vs.ghost val) = big desc.parts stake

variable {s t : Point S stake e}

def Point.read (s : Point S stake e) (bs : Image) :=
  S.Vs.decode s.ty bs (S.Vs.ghost s.val) = some s.val

theorem holdings (p : Keeps s.desc t.desc) :
    S.gst (S.Vs.ghost s.val) = S.gst (S.Vs.ghost t.val) := by
  rw [s.account, t.account, show s.desc.parts = t.desc.parts from p]

theorem transmute_by (p : Exact s.desc t.desc) (bs : Image)
    (len : bs.length = S.Vs.size s.ty) (read : s.read bs)
    (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost s.val)) frame⟩) :
    t.read bs ∧ Inv S ⟨mem, join (S.gst (S.Vs.ghost t.val)) frame⟩ := by
  have width := len.trans s.width.symm
  exact ⟨(t.codec bs (width.trans (p.size.trans t.width))).mpr
    (p.sound ((s.codec bs len).mp read) width), by rwa [← holdings p.keeps]⟩

/-- A place fact, in the machine's offset/block alignment model. -/
def Aligned (b : Raw.Block) (off n : Nat) := off % n = 0 ∧ n ∣ b.align

theorem weakenAlignment {b : Raw.Block} {off n k : Nat}
    (a : Aligned b off n) (d : k ∣ n) : Aligned b off k :=
  ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero a.1)), Nat.dvd_trans d a.2⟩

def ViewAt (s : Point S stake e) (mem : Mem S.Vs) (l : Loc) :=
  ∃ b, mem.live l.addr.blk = some b ∧ fits b s.ty l.addr.off ∧
    s.read (b.read l.addr.off (S.Vs.size s.ty))

theorem project (p : Projects s.desc t.desc) {mem : Mem S.Vs} {l : Loc}
    (view : ViewAt s mem l)
    (al : ∀ b, mem.live l.addr.blk = some b → Aligned b.toBlock l.addr.off (S.Vs.align t.ty)) :
    ViewAt t mem l := by
  obtain ⟨b, live, fit, read⟩ := view
  have size := p.same.size
  rw [t.width, s.width] at size
  refine ⟨b, live, ⟨Nat.le_trans (Nat.add_le_add_left size _) fit.1, al b live⟩, ?_⟩
  have ok := p.same.sound ((s.codec _ (b.read_length ..)).mp read)
  rw [t.width] at ok
  apply (t.codec _ (b.read_length ..)).mpr
  have eq := b.read_part l.addr.off (S.Vs.size s.ty) 0 (S.Vs.size t.ty) (by simpa using size)
  simp only [Nat.add_zero, List.drop_zero] at eq
  rwa [eq]

theorem by_ref (p : Projects s.desc t.desc) (mem : Mem S.Vs) (loan i : Nat)
    (al : S.Vs.align t.ty ∣ S.Vs.align s.ty) :
    Over (.ref loan i (ViewAt s mem)) (.ref loan i (ViewAt t mem)) := by
  refine .ref _ _ fun l v => project p v ?_
  intro b live
  obtain ⟨b', h, fit, _⟩ := v
  have eq := Option.some.inj (h.symm.trans live)
  subst b'
  exact weakenAlignment fit.2 al

theorem transmute_ref_by (p : Projects s.desc t.desc) {mem : Mem S.Vs} {l : Loc}
    (obs : observe mem s.ty l = some s.val)
    (al : ∀ b, mem.live l.addr.blk = some b → Aligned b.toBlock l.addr.off (S.Vs.align t.ty)) :
    (∃ bs, Raw.Step mem.raw (.read l.addr (S.Vs.size t.ty) (S.Vs.align t.ty))
        (.bytes bs) mem.raw ∧ t.read bs) ∧
    ∃ rest, S.gst (S.Vs.ghost s.val) = join (S.gst (S.Vs.ghost t.val)) rest := by
  obtain ⟨b, live, ob⟩ := observe_live (S := S) obs
  obtain ⟨fit, r, _, dec⟩ := observe_parts ob
  have src : s.read (b.read l.addr.off (S.Vs.size s.ty)) := by
    unfold Point.read
    rwa [S.Vs.decode_ghost _ _ _ _ dec]
  obtain ⟨block, h, fits', read⟩ := project p (mem := mem) (l := l) ⟨b, live, fit, src⟩ al
  exact ⟨⟨_, .read _ _ _ _ _ (Mem.raw_live h) fits', read⟩,
    by rw [s.account, t.account]; exact p.lent.frame stake⟩

/-- Metadata is fixed independently of the extent, even at stride zero. -/
structure Slice (S : Setting) (stake : D → Holding S.F) (e : Env) extends Point S stake e where
  count : Nat
  elem : S.Vs.Ty
  extent : S.Vs.size ty = count * S.Vs.size elem
  alignment : S.Vs.align ty = S.Vs.align elem

theorem transmute_slice_by {u : Slice S stake e} {n : Nat} (count : n = u.count)
    (p : Projects s.desc u.desc) {mem : Mem S.Vs} {l : Loc}
    (view : ViewAt s mem l)
    (al : ∀ b, mem.live l.addr.blk = some b → Aligned b.toBlock l.addr.off (S.Vs.align u.elem)) :
    ViewAt u.toPoint mem l ∧ ∀ i < n, ∃ b, mem.live l.addr.blk = some b ∧
      fits b u.elem (l.elem (S.Vs.size u.elem) i).addr.off := by
  have h := project (t := u.toPoint) p view (by rw [u.alignment]; exact al)
  refine ⟨h, ?_⟩
  obtain ⟨b, live, fit, _⟩ := h
  intro i hi
  refine ⟨b, live, ?_, ?_, (al b live).2⟩
  · have le := Nat.mul_le_mul_right (S.Vs.size u.elem) (show i+1 ≤ u.count by omega)
    rw [Nat.add_mul, Nat.one_mul] at le
    have bound := fit.1
    rw [u.extent] at bound
    simp only [Loc.elem]
    omega
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero (al b live).1)
      (Nat.dvd_trans (S.Vs.align_dvd_size u.elem) (Nat.dvd_mul_left _ i)))

/-- Every possible closing value, not just the one observed at entry.
    The index Z ranges over whole replacements at fixed metadata. -/
structure Returns (S : Setting) (stake : D → Holding S.F) (e : Env)
    (Z : Type) (src dst : S.Vs.Ty) where
  written : Z → Point S stake e
  back : Z → Point S stake e
  target : ∀ z, (written z).ty = dst
  source : ∀ z, (back z).ty = src
  restore : ∀ z, Exact (written z).desc (back z).desc

variable {Z : Type} {src dst : S.Vs.Ty}

/-- Restore the actual bytes, without running a setter. -/
theorem close (r : Returns S stake e Z src dst) (z : Z) (bs : Image)
    (len : bs.length = S.Vs.size dst) (read : (r.written z).read bs) :
    bs.length = S.Vs.size src ∧ (r.back z).read bs ∧
    S.gst (S.Vs.ghost (r.written z).val) = S.gst (S.Vs.ghost (r.back z).val) := by
  have width : bs.length = (r.written z).desc.bytes.length := by
    rw [(r.written z).width, r.target, len]
  have size := width.trans ((r.restore z).size.trans (r.back z).width)
  exact ⟨by rw [← r.source z]; exact size, ((r.back z).codec bs size).mpr
    ((r.restore z).sound (((r.written z).codec _ (width.trans (r.written z).width)).mp read) width),
    holdings (r.restore z).keeps⟩

/-- A whole replacement via the original typed place, including incoming
    and outgoing resources. The existing place theorem implements this by
    take/store, which may re-encode padding. See close for in-place decode. -/
theorem transmute_mut_by (r : Returns S stake e Z src dst) (z : Z)
    {c : Nat} {l : Loc} {P : Type} (I : TypedPlaceMut S c src l Z P)
    (repr : ∀ z, I.repr z = (r.back z).val)
    {w : World S} (inv : Inv S w) (p : P) (ready : I.read.ready p)
    (frame : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost (r.written z).val)) frame)) :
    ∃ m, Replace w.mem src l (r.back z).val (I.read.value p ready) m ∧
      Inv S ⟨m, join (I.read.stakes (I.set p z)) (join (S.gst (S.Vs.ghost (I.read.value p ready))) frame)⟩ ∧
      observe m src l = some (r.back z).val := by
  rw [holdings (r.restore z).keeps, ← repr z] at own
  obtain ⟨⟨m, step⟩, post⟩ := via_write_typed inv I p z ready frame own
  rw [← repr z]
  exact ⟨m, step, (post _ _ step).2⟩

theorem transmute_slice_mut_by (r : Returns S stake e Z src dst)
    (lenA lenB : Z → Nat) (n m : Nat) (returns : ∀ z, lenB z = m → lenA z = n)
    (z : Z) (fixed : lenB z = m) (bs : Image)
    (len : bs.length = S.Vs.size dst) (read : (r.written z).read bs) :
    lenA z = n ∧ bs.length = S.Vs.size src ∧ (r.back z).read bs :=
  ⟨returns z fixed, (close r z bs len read).1, (close r z bs len read).2.1⟩

/-- Quantify over actual target values. An implementation must supply
    a closing case at every well-typed value at the fixed metadata.
    Entry uses the forward map, restoration only uses the reverse map. -/
theorem mutableLoan (p : Exact s.desc t.desc) {mem : Mem S.Vs} {l : Loc}
    (view : ViewAt s mem l)
    (al : ∀ b, mem.live l.addr.blk = some b → Aligned b.toBlock l.addr.off (S.Vs.align t.ty))
    (r : Returns S stake e Z s.ty t.ty)
    (all : ∀ v, S.Vs.hasTy v t.ty → ∃ z, (r.written z).val = v) :
    ViewAt t mem l ∧
    ∀ v bs, (bs : Image).length = S.Vs.size t.ty →
      S.Vs.decode t.ty bs (S.Vs.ghost v) = some v →
      ∃ z, (r.written z).val = v ∧ (r.back z).read bs ∧
        S.gst (S.Vs.ghost v) = S.gst (S.Vs.ghost (r.back z).val) := by
  have lent : Lends s.desc t.desc := by
    unfold Lends
    rw [show s.desc.parts = t.desc.parts from p.keeps]
    exact List.Sublist.refl _
  refine ⟨project ⟨p.same, lent⟩ view al, ?_⟩
  intro v bs len dec
  obtain ⟨z, rfl⟩ := all v (S.Vs.decode_ty _ _ _ _ dec)
  have read : (r.written z).read bs := by
    unfold Point.read
    rwa [r.target]
  exact ⟨z, rfl, (close r z bs len read).2⟩

/-- Pure logical history can change without changing a single byte or
    protected occurrence. Exact in both directions does not imply GetPut. -/
theorem history :
    ∃ (repr : Bool → Rep Unit) (get : Bool → Unit) (put : Unit → Bool),
      (∀ x, Exact (repr x) (repr (put (get x)))) ∧
      (∀ y, Exact (repr (put y)) (repr false)) ∧ put (get true) ≠ true := by
  let d : Rep Unit := ⟨[], []⟩
  have h : Exact d d := ⟨.stop _, rfl, rfl⟩
  exact ⟨fun _ => d, fun _ => (), fun _ => false, fun _ => h, fun _ => h, by decide⟩

/- A run changes a list of records. This proof works for arbitrary numbers
   of records on either side, including none for an empty run. -/
abbrev Records (S : Setting) := List (Rec S.Vs)

def charges (S : Setting) (rs : Records S) (t : Nat) :=
  big rs (fun r => S.gst r.g t)

/-- The endpoint's accounting law applied to this run alone. -/
def Accounts (stake : D → Holding S.F) (rs : Records S) (a : Rep D) :=
  ∀ t, charges S rs t = big a.parts (fun d => stake d t)

theorem transmute_slots_by {old new : Records S}
    (srcAcc : Accounts stake old a) (dstAcc : Accounts stake new b)
    (p : Exact a b) {mem : Mem S.Vs} {i : Nat} {block : Block S.Vs}
    (live : mem.live i = some block) (rest : Records S)
    (split : block.recs = old ++ rest)
    (unique : ((new ++ rest).map Rec.key).Nodup)
    (x y : S.F.S block.tag) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (Holding.single block.tag x) frame⟩)
    (books : ∀ f, (S.C block.tag).books (mem.view block.tag) (join x f) →
      (S.C block.tag).books ((mem.set i {block with recs := new ++ rest}).view block.tag)
        (join y f)) :
    let next := mem.set i {block with recs := new ++ rest}
    next.raw = mem.raw ∧ Inv S ⟨next, join (Holding.single block.tag y) frame⟩ := by
  let b' := {block with recs := new ++ rest}
  obtain ⟨hb, lv⟩ := Mem.live_some live
  have total (t : Nat) : recTotal S (mem.set i b') t = recTotal S mem t := by
    obtain ⟨f, oldTotal, newTotal⟩ := recTotal_split (S := S) inv.1 hb t
    rw [newTotal, oldTotal]
    have eq : charges S new t = charges S old t := by
      rw [srcAcc t, dstAcc t, show a.parts = b.parts from p.keeps]
    simp only [blockRec, b', split, big_append]
    unfold charges at eq
    rw [eq]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Mem.raw_set]
    exact (Mem.raw_set mem i block).symm.trans (congrArg Mem.raw (Mem.set_same hb))
  · intro j hj
    have lt : i < mem.next := lt_next (S := S) inv.1 hb
    change mem.next ≤ j at hj
    rw [Mem.set_blocks, ite_eq_right (by omega : j ≠ i)]
    exact inv.1.1 j hj
  · intro j q h
    rw [Mem.set_blocks] at h
    split at h
    · cases h
      exact ⟨unique, by simp [lv]⟩
    · exact inv.1.2 _ _ h
  · intro t
    have h := inv.2 t
    change (S.C t).books ((mem.set i b').view t)
      (join ((join (Holding.single block.tag y) frame) t) (recTotal S (mem.set i b') t))
    rw [total]
    simp only [Holding.join_apply] at h ⊢
    by_cases tag : block.tag = t
    · subst t
      simp only [Holding.single_same, assoc] at h ⊢
      exact books _ h
    · have untouched : (mem.set i b').view t = mem.view t := by
        funext j
        by_cases eq : j = i
        · subst j
          simp [Mem.view, Mem.live, Mem.set_blocks, hb, lv, b', tag]
        · simp [Mem.view, Mem.live, Mem.set_blocks, eq]
      rw [untouched, Holding.single_ne _ tag]
      rwa [Holding.single_ne _ tag] at h

/-- The independent physical side of the run rule. The length equations
    belong to the layout of each endpoint, not to the books transition. -/
theorem runImage (p : Exact a b) {n m stride step off : Nat}
    (left : a.bytes.length = n * stride) (right : b.bytes.length = m * step)
    (block : Raw.Block) (al : Nat) (valid : block.fits off (n * stride) al)
    (read : Matches e a.bytes (block.read off (n * stride))) :
    block.fits off (m * step) al ∧ Matches e b.bytes (block.read off (m * step)) := by
  rw [← right, ← p.size, left]
  exact ⟨valid, p.sound read (by simp [Raw.Block.read, left])⟩

/-- The mixed-width example in little-endian order. The last field
    can have any four fragments. Padding need not be initialized. -/
theorem pack (u v : Nat) (hu : u < 256) (hv : v < 256) (c : UInt8)
    (d : Mask) (word : Nat) (h : word = u + 256 * v) (bs : Image)
    (r : Matches e (.data (UInt8.ofNat u) :: .data (UInt8.ofNat v) ::
      .data c :: .pad :: d) bs) :
    word < 65536 ∧ Matches e (.data (UInt8.ofNat (word % 256)) ::
      .data (UInt8.ofNat (word / 256)) :: .data c :: .pad :: d) bs := by
  have low : word % 256 = u := by omega
  have high : word / 256 = v := by omega
  exact ⟨by omega, by rwa [low, high]⟩

/-- Distinct addresses with the same value need not share alignment. -/
theorem alignmentIsLocal :
    ∃ (b : Raw.Block) (i j : Nat), b.read i 4 = b.read j 4 ∧
      Aligned b i 4 ∧ ¬ Aligned b j 4 := by
  refine ⟨⟨8, 4, true, fun _ => .data 0⟩, 0, 1, rfl, ?_, ?_⟩ <;>
    simp [Aligned]

#print axioms pack
#print axioms mutableLoan
#print axioms transmute_by
#print axioms transmute_ref_by
#print axioms transmute_mut_by
#print axioms transmute_slice_by
#print axioms transmute_slice_mut_by
#print axioms transmute_slots_by
#print axioms runImage
#print axioms by_ref
#print axioms cell
end Recast
