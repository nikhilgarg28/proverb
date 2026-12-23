/-
Range-aware Heap books for a block that is one run. `ByteHeap.lean` has the
books `std::heap` keeps, where a block may be split into several. Keep the carve token
separate from the cells. In particular, a zero byte extent determines
neither the number of cells nor whether the block has been carved.
-/
import Proverb.Machine.Contiguous

namespace Proverb.Machine.RangeHeap
open Charter RunCells
variable {V : Values}

inductive Token (V : Values) where
  | none
  | own (bytes align : Nat) (carve : Option (V.Ty × Nat))
  | bad

def Token.combine : Token V → Token V → Token V
  | .none, x => x
  | x, .none => x
  | _, _ => .bad

instance : Charter (Token V) where
  join := Token.combine
  valid x := x ≠ .bad
  empty := .none
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b h := by cases a <;> cases b <;> simp_all [Token.combine]
  valid_empty := by simp

@[ext] structure Piece (V : Values) where
  tok : Token V
  cells : Nat → CellPart V

noncomputable instance : Charter (Piece V) where
  join x y := ⟨join x.tok y.tok, join x.cells y.cells⟩
  valid x := valid x.tok ∧ valid x.cells
  empty := ⟨empty,empty⟩
  comm a b := by simp only [comm a.tok, comm a.cells]
  assoc a b c := by simp only [assoc]
  unit a := by simp only [unit]
  valid_part _ _ h := ⟨valid_part _ _ h.1, valid_part _ _ h.2⟩
  valid_empty := ⟨valid_empty,valid_empty⟩

abbrev Stake (V : Values) := Nat → Piece V

def Raw (b : Block V) (x : Piece V) : Prop :=
  b.recs = [] ∧ (x.tok = .none ∨ x.tok = .own b.size b.align none) ∧
  ∀ j, x.cells j = .none

def Carved (i : Nat) (b : Block V) (x : Piece V) (t : V.Ty) (n : Nat) : Prop :=
  Layout b t n ∧ (x.tok = .none ∨ x.tok = .own b.size b.align (some (t,n))) ∧
  ∀ j u f s, x.cells j = .part u f s →
    j < n ∧ u = t ∧ cellOk b t (atIndex i (V.size t) j) s

def Accept (i : Nat) (x : Piece V) : Option (Block V) → Prop
  | none => x = empty
  | some b => valid x ∧ (Raw b x ∨ ∃ t n, Carved i b x t n)

def books (v : View V) (x : Stake V) := ∀ i, Accept i (x i) (v i)

theorem tok_sub {a b t : Token V} (h : join a b = .none ∨ join a b = t) :
    a = .none ∨ a = t ∨ t = .bad := by
  cases a <;> cases b <;> simp_all [join, Token.combine]

theorem sub {i : Nat} {x y : Piece V} {b : Option (Block V)}
    (h : Accept i (join x y) b) : Accept i x b := by
  cases b with
  | none =>
    change join x y = empty at h
    apply Piece.ext
    · have e : join x.tok y.tok = Token.none := congrArg Piece.tok h
      cases a : x.tok <;> cases c : y.tok <;> simp_all [join, Token.combine,empty]
    · funext j
      exact cell_none (a := x.cells j) (b := y.cells j) (congrArg (fun z => z.cells j) h)
  | some b =>
    obtain ⟨hv,hr⟩ := h
    refine ⟨valid_part _ _ hv, ?_⟩
    rcases hr with ⟨clean,tok,no⟩ | ⟨t,n,lay,tok,ok⟩
    · left
      refine ⟨clean, ?_, fun j => cell_none (b := y.cells j) (no j)⟩
      simpa using tok_sub (a := x.tok) (b := y.tok) tok
    · right
      refine ⟨t,n,lay,?_,?_⟩
      · simpa using tok_sub (a := x.tok) (b := y.tok) tok
      · intro j u f s e
        obtain ⟨g,hg⟩ := cell_part (b := y.cells j) (hv.2 j) e
        exact ok j u g s hg

def bytes (n a : Nat) : Piece V := ⟨.own n a none, fun _ => .none⟩
noncomputable def single (i : Nat) (p : Piece V) : Stake V := fun j => if j = i then p else empty
noncomputable def born (a : Addr) (n al : Nat) : Stake V := single a.blk (bytes n al)

theorem accepts_bytes {b : Block V} {i n a : Nat}
    (sz : b.size = n) (al : b.align = a) (clean : b.recs = []) :
    Accept i (bytes n a) (some b) :=
  ⟨⟨by simp [bytes,valid], fun _ => trivial⟩,.inl ⟨clean,.inr (by rw [sz,al]; rfl),fun _ => rfl⟩⟩

theorem clean_frame {x : Piece V} {i n a : Nat} {v : Option (Block V)}
    (h : Accept i (join x (bytes n a)) v) :
    x = empty ∧ ∃ b, v = some b ∧ b.size = n ∧ b.align = a ∧ b.recs = [] := by
  cases v with
  | none =>
    have e : join x.tok (.own n a none) = Token.none :=
      congrArg Piece.tok (show join x (bytes n a) = empty from h)
    cases et : x.tok <;> simp [et,join,Token.combine] at e
  | some b =>
    obtain ⟨hv,hr⟩ := h
    have et : x.tok = .none := by
      have : join x.tok (.own n a none) ≠ Token.bad := hv.1
      cases e : x.tok <;> simp_all [join, Token.combine]
    have jt : (join x (bytes n a)).tok = .own n a none := by
      change join x.tok _ = _
      rw [et]; rfl
    rcases hr with ⟨clean,tok,no⟩ | ⟨_,_,_,tok,_⟩
    · simp [jt] at tok
      refine ⟨Piece.ext et ?_, b, rfl,tok.1.symm,tok.2.symm,clean⟩
      funext j
      exact cell_none (a := x.cells j) (b := .none) (no j)
    · simp [jt] at tok

noncomputable def family (V : Values) (R : Nat → Type _) [∀ i, Charter (R i)] : Family where
  S := fun | 0 => Stake V | i+1 => R i
  ch := fun | 0 => inferInstanceAs (Charter (Stake V)) | i+1 => inferInstanceAs (Charter (R i))

theorem at_born {v : View V} {x : Stake V} {i n a : Nat}
    (h : books v (join x (born ⟨i,0⟩ n a))) :
    x i = empty ∧ ∃ b, v i = some b ∧ b.size = n ∧ b.align = a ∧ b.recs = [] := by
  apply clean_frame (i := i)
  have hi := h i
  change Accept i (join (x i) (single i (bytes n a) i)) _ at hi
  simpa only [single, ite_true] using hi

noncomputable def corp (V : Values) (R : Nat → Type _) [∀ i, Charter (R i)] :
    Corp V (family V R) 0 where
  books := books
  born := born
  books_empty _ := rfl
  books_valid v x h := by
    intro i
    have hi := h i
    cases e : v i with
    | none =>
      rw [e] at hi
      change valid ((x : Stake V) i)
      rw [show (x : Stake V) i = empty from hi]
      exact valid_empty
    | some b => rw [e] at hi; exact hi.1
  books_drop _ x y h i := sub (x := (x : Stake V) i) (y := (y : Stake V) i) (h i)
  born_ok v x i n a h hi := by
    intro j
    change Accept j (join ((x : Stake V) j) (single i (bytes n a) j)) _
    by_cases e : j = i
    · subst j
      have hx := h i
      rw [hi] at hx
      rw [show (x : Stake V) i = empty from hx, unit_left]
      simp only [single,ite_true,View.put]
      exact accepts_bytes rfl rfl rfl
    · simpa [single,e,unit,View.put] using h j
  retire_ok v x i n a h j := by
    by_cases e : j = i
    · subst j
      simp only [View.drop,ite_true]
      exact (at_born h).1
    · have hj := h j
      change Accept j (join ((x : Stake V) j) (single i (bytes n a) j)) _ at hj
      simpa [single,e,unit,View.drop] using hj
  born_live _ _ _ _ _ h := by
    obtain ⟨_,b,hb,_⟩ := at_born h
    exact ⟨b,hb⟩

/-- The residual token never moves into a subrange. -/
def spent (t : V.Ty) (n a : Nat) : Piece V :=
  ⟨.own (n * V.size t) a (some (t,n)),fun _ => .none⟩

def run (t : V.Ty) (lo hi : Nat) (s : Nat → Option V.V) : Piece V :=
  ⟨.none,fun j => if lo ≤ j ∧ j < hi then .part t PFrac.one (s j) else .none⟩

theorem split (t : V.Ty) (s : Nat → Option V.V) {lo k hi : Nat}
    (le : lo ≤ k) (ge : k ≤ hi) :
    join (run t lo k s) (run t k hi s) = run t lo hi s := by
  refine Piece.ext rfl ?_
  funext j
  change join ((run t lo k s).cells j) ((run t k hi s).cells j) = _
  simp only [run]
  split <;> split <;> split <;> first | rfl | omega

noncomputable def uninit (t : V.Ty) (n a : Nat) : Piece V :=
  join (spent t n a) (run t 0 n (fun _ => none))

theorem empty_cells (t : V.Ty) (n a j : Nat) :
    (uninit t n a).cells j =
      if j < n then .part t PFrac.one none else .none := by
  simp [uninit,spent,run,join]

theorem open_bytes {i : Nat} {b : Block V} {t : V.Ty} {n a : Nat}
    (sz : b.size = n * V.size t) (al : b.align = a) (fit : V.align t ∣ a)
    (clean : b.recs = []) : Accept i (uninit t n a) (some b) := by
  refine ⟨⟨?_,?_⟩,.inr ⟨t,n,⟨sz,al.symm ▸ fit,by simp [clean]⟩,
    .inr (by rw [sz,al]; rfl),?_⟩⟩
  · intro e; cases e
  · intro j
    rw [empty_cells]
    split
    · change (1 : Rat) ≤ 1; grind
    · trivial
  · intro j u f s h
    rw [empty_cells] at h
    split at h
    · cases h
      exact ⟨by assumption,rfl,by simp [cellOk,Block.find,clean]⟩
    · cases h

noncomputable def whole (t : V.Ty) (n a : Nat) (slots : Nat → Option V.V) : Piece V :=
  join (spent t n a) (run t 0 n slots)

theorem whole_cells (t : V.Ty) (n a : Nat) (slots : Nat → Option V.V) (j : Nat) :
    (whole t n a slots).cells j =
      if j < n then .part t PFrac.one (slots j) else .none := by
  simp [whole,spent,run,join]

/-- Owning the carve token and all slots rules out even a fractional
    frame in this allocation. This includes the uninitialized suffix. -/
theorem whole_spec {i : Nat} {b : Block V} {x : Piece V} {t : V.Ty} {n a : Nat}
    {slots : Nat → Option V.V} (h : Accept i (join x (whole t n a slots)) (some b)) :
    x = empty ∧ Layout b t n ∧ b.align = a ∧
      ∀ j, j < n → cellOk b t (atIndex i (V.size t) j) (slots j) := by
  obtain ⟨hv,hr⟩ := h
  have et : x.tok = .none := by
    have : join x.tok (.own (n * V.size t) a (some (t,n))) ≠ Token.bad := hv.1
    cases e : x.tok <;> simp [e,join,Token.combine] at this ⊢
  have jt : (join x (whole t n a slots)).tok = .own (n * V.size t) a (some (t,n)) := by
    change join x.tok _ = _
    rw [et]; rfl
  rcases hr with ⟨_,tok,_⟩ | ⟨u,m,lay,tok,ok⟩
  · simp [jt] at tok
  simp [jt] at tok
  obtain ⟨sz,al,rfl,rfl⟩ := tok
  have no : ∀ j, x.cells j = .none := by
    intro j
    have v : valid (join (x.cells j) ((whole t n a slots).cells j)) := hv.2 j
    rw [whole_cells] at v
    split at v
    · rw [comm] at v
      exact cell_whole v
    · cases he : x.cells j with
      | none => rfl
      | bad => simp [he,valid,join,CellPart.valid] at v
      | part u f s =>
        have z : (join x (whole t n a slots)).cells j = .part u f s := by
          change join (x.cells j) ((whole t n a slots).cells j) = _
          rw [he,whole_cells,ite_eq_right (by assumption)]
          rfl
        have := (ok j u f s z).1
        contradiction
  refine ⟨Piece.ext et (funext no),lay,al.symm,fun j lt => ?_⟩
  apply (ok j t PFrac.one (slots j) ?_).2.2
  change join (x.cells j) ((whole t n a slots).cells j) = _
  rw [no,whole_cells,ite_eq_left lt]
  rfl

theorem close_cells {i : Nat} {b : Block V} {x : Piece V} {t : V.Ty} {n a : Nat}
    (h : Accept i (join x (uninit t n a)) (some b)) :
    x = empty ∧ b.size = n * V.size t ∧ b.align = a ∧ b.recs = [] := by
  obtain ⟨hx,lay,al,ok⟩ := whole_spec (slots := fun _ => none) h
  refine ⟨hx,lay.size,al,?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨_,off,lt⟩ := lay.records r hr
  have clear : b.find (r.cell * V.size t) r.cell = none := ok r.cell lt
  exact Block.find_none_key clear (List.mem_map.mpr ⟨r,hr,by simp [Rec.key,off]⟩)

/-- Both directions of the ownership exchange, under the same arbitrary
    frame. The reverse direction rules out hidden records even at width zero. -/
theorem carve {v : View V} {x : Stake V} {i n a : Nat} {t : V.Ty}
    (fit : V.align t ∣ a) :
    books v (join x (single i (bytes (n * V.size t) a))) ↔
    books v (join x (single i (uninit t n a))) := by
  unfold books
  apply forall_congr'
  intro j
  change Accept j (join (x j) (single i _ j)) _ ↔ Accept j (join (x j) (single i _ j)) _
  by_cases e : j = i
  · subst j
    simp only [single,ite_true]
    constructor
    · intro h
      obtain ⟨hx,b,hb,sz,al,clean⟩ := clean_frame h
      rw [hx,unit_left,hb]
      exact open_bytes sz al fit clean
    · intro h
      cases he : v i with
      | none =>
        rw [he] at h
        have eq : join (x i).tok (.own (n * V.size t) a (some (t,n))) = Token.none :=
          congrArg Piece.tok (show join (x i) (uninit t n a) = empty from h)
        cases et : (x i).tok <;> simp [et,join,Token.combine] at eq
      | some b =>
        rw [he] at h
        obtain ⟨hx,sz,al,clean⟩ := close_cells h
        rw [hx,unit_left]
        exact accepts_bytes sz al clean
  · simp [single,e]

end Proverb.Machine.RangeHeap
