/-
Representation-preserving conversions for the sequential machine.
A copyable ghost may still record information. A byte-only view requires
one canonical ghost and exact decoding, including pointer provenance.
-/
import Proverb.Machine.Place

namespace Proverb.Machine
open Charter

/-- Evidence for a byte-only representation of a small type. In particular,
    decoding cannot silently normalize invalid bits or discard padding. -/
structure ByteRepr (V : Values) (t : V.Ty) (A : Type) where
  repr : A → V.V
  typed : ∀ x, V.hasTy (repr x) t
  g : V.G
  fixed : V.plain t = some g
  canonical : ∀ v, V.hasTy v t → V.ghost v = g
  exactBytes : ∀ bs v, V.decode t bs g = some v → V.encode v = bs
  read : List AByte → Option A
  agrees : ∀ bs, (read bs).map repr = V.decode t bs g
  inverse : ∀ x, read (V.encode (repr x)) = some x

namespace ByteRepr
variable {V : Values} {t u : V.Ty} {A B : Type}

def convert (src : ByteRepr V t A) (dst : ByteRepr V u B) (x : A) :=
  dst.read (V.encode (src.repr x))

theorem bytes (d : ByteRepr V t A) {bs x} (h : d.read bs = some x) :
    V.encode (d.repr x) = bs :=
  d.exactBytes bs _ (by rw [← d.agrees, h]; rfl)

theorem roundtrip (src : ByteRepr V t A) (dst : ByteRepr V u B) {x y}
    (ok : src.convert dst x = some y) :
    V.encode (dst.repr y) = V.encode (src.repr x) ∧ V.size u = V.size t ∧
    dst.convert src y = some x := by
  have e := dst.bytes ok
  exact ⟨e, by rw [← V.encode_len _ _ (dst.typed y), e, V.encode_len _ _ (src.typed x)],
    by rw [convert, e, src.inverse]⟩

/-- A borrowed view must fit the actual block. The source record remains
    tagged with its original type, so ordinary typed access stays unchanged. -/
def view (src : ByteRepr V t A) (dst : ByteRepr V u B) (b : Block V) (a : Loc) (y : B) : Prop :=
  fits b u a.addr.off ∧ ∃ x, b.observe t a = some (src.repr x) ∧ src.convert dst x = some y

theorem view_bytes (src : ByteRepr V t A) (dst : ByteRepr V u B) {b a y}
    (h : src.view dst b a y) :
    dst.read (b.read a.addr.off (V.size u)) = some y := by
  obtain ⟨_, x, hx, ok⟩ := h
  obtain ⟨_, r, _, dec⟩ := observe_parts hx
  have eq := V.decode_ghost _ _ _ _ dec
  rw [src.canonical _ (src.typed x)] at eq
  rw [← eq] at dec
  rw [(src.roundtrip dst ok).2.1, ← src.exactBytes _ _ dec]
  exact ok

/-- A mutable borrow must accept every write, including a write of a
    value different from the one that made the initial view succeed. -/
def Writable (src : ByteRepr V t A) (dst : ByteRepr V u B) : Prop :=
  ∀ y, ∃ x, dst.convert src y = some x

/-- A single invalid write rules out a mutable view, even if the
    initial read succeeds (e.g. the byte 2 written to a bool). -/
theorem reject_write (src : ByteRepr V t A) (dst : ByteRepr V u B)
    (y : B) (bad : src.read (V.encode (dst.repr y)) = none) :
    ¬ src.Writable dst := by
  intro safe
  obtain ⟨x, hx⟩ := safe y
  unfold convert at hx
  rw [bad] at hx
  cases hx

variable {S : Setting} {c : Nat} {s d : S.Vs.Ty} {a : Loc} {P : Type}

theorem no_holdings (src : ByteRepr S.Vs s A) (x : A) :
    S.gst (S.Vs.ghost (src.repr x)) = empty := by
  rw [src.canonical _ (src.typed x)]
  exact S.gst_copy _ (S.Vs.plain_copyable _ _ src.fixed)

/-- Write a borrowed view through the original Corp's setter, preserving
    the entire frame. The old contents must themselves be byte-only. -/
theorem writeback (src : ByteRepr S.Vs s A) (dst : ByteRepr S.Vs d B)
    (safe : src.Writable dst) (I : TypedPlaceMut S c s a A P) (repr : I.repr = src.repr)
    {w : World S} (h : Inv S w) (p : P) (hr : I.read.ready p)
    (o : Holding S.F) (own : w.own = join (I.read.stakes p) o)
    (b : Block S.Vs) (live : w.mem.live a.addr.blk = some b)
    (old : A) (read : I.read.value p hr = src.repr old)
    (initial : B) (viewed : src.view dst b a initial) (y : B) :
    ∃ x m, src.convert dst x = some y ∧
      Replace w.mem s a (src.repr x) (src.repr old) m ∧
      Inv S ⟨m, join (I.read.stakes (I.set p x)) o⟩ ∧
      observe m s a = some (src.repr x) ∧
      (w.mem.live a.addr.blk).bind (fun block =>
        dst.read (block.read a.addr.off (S.Vs.size d))) = some initial := by
  obtain ⟨x, conv⟩ := safe y
  obtain ⟨⟨m, st⟩, post⟩ := via_write_typed h I p x hr o
    (by rw [repr, no_holdings, unit_left, own])
  obtain ⟨_, inv, obs⟩ := post _ _ st
  rw [read, no_holdings, unit_left] at inv
  rw [repr, read] at st
  rw [repr] at obs
  exact ⟨x, m, (dst.roundtrip src conv).2.2, st, inv, obs, by
    rw [live]; exact src.view_bytes dst viewed⟩

end ByteRepr
end Proverb.Machine
