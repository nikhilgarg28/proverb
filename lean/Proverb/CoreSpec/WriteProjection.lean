import Proverb.CoreSpec.RecordProjection
import Proverb.Machine.ByteViews

/-!
Completed replacements through a projected record. The exposed value
need not have the same ghost as the owner. The proof uses the protected
occurrences to exchange the holdings. For a physical store it also checks
that the two encoders write the same image. This rule does not permit
taking a field out of a still open parent.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {P : Program} {S : Setting} {D : Type} {lower : Ty → S.Vs.Ty}
    {caller : Option String} {A B C : Type}

theorem Transport.stakes {x y : Endpoint P S D lower caller} (h : Transport x y) :
    S.gst (S.Vs.ghost x.val) = S.gst (S.Vs.ghost y.val) := by
  rw [(x.repr.keeps x.checked).1, (y.repr.keeps y.checked).1, h.parts]

/-- A family at one fixed record type. The source domain can restrict
entry, for instance after checking an integer's range. -/
structure Domain (P : Program) (S : Setting) (D : Type) (lower : Ty → S.Vs.Ty)
    (caller : Option String) (A : Type) where
  ty : Ty
  point : A → Endpoint P S D lower caller
  fixed : ∀ x, (point x).ty = ty
  exact : ∀ x y, (point x).val = (point y).val → x = y

variable {src : Domain P S D lower caller A} {dst : Domain P S D lower caller B}
    {endp : Domain P S D lower caller C}

/-- A lawful lens on a single record. In particular no encoded payload
may be supplied by a logical-only field. -/
structure Lens (src : Domain P S D lower caller A) (dst : Domain P S D lower caller B) where
  get : A → B
  put : A → B → A
  getPut : ∀ x, put x (get x) = x
  putGet : ∀ x y, get (put x y) = y
  putPut : ∀ x y z, put (put x y) z = put x z
  view : ∀ x, Transport (src.point x) (dst.point (get x))
  back : ∀ x, Transport (dst.point (get x)) (src.point x)
  align : S.Vs.align (lower src.ty) = S.Vs.align (lower dst.ty)
  encode : ∀ x, S.Vs.encode (src.point x).val = S.Vs.encode (dst.point (get x)).val

/-- A value's forced bytes are unchanged in any image accepted with
its own ghost. Other positions may be uninitialized in the encoding. -/
def CanonicalField (V : Values) (t : V.Ty) (v : V.V) : Prop :=
  ∀ bs, V.decode t bs (V.ghost v) = some v → ∀ i : Nat,
    (V.encode v)[i]? = bs[i]? ∨ (V.encode v)[i]? = some AByte.uninit

/-- A codec writes uninitialized bytes only at holes. At every other
position, including a pointer fragment, its output is forced by decoding.
This is a law of each codec separately. -/
def CanonicalImage (x : Endpoint P S D lower caller) : Prop :=
  CanonicalField S.Vs (lower x.ty) x.val

/-- Bidirectional acceptance gives the same stored image for two
canonical codecs. One direction alone can forget initialized bytes. -/
theorem canonical_eq {x y : Endpoint P S D lower caller}
    (left : CanonicalImage x) (right : CanonicalImage y)
    (forward : Transport x y) (reverse : Transport y x) :
    S.Vs.encode x.val = S.Vs.encode y.val := by
  apply List.ext_getElem?
  intro i
  rcases left _ reverse.read i with eq | hole
  · exact eq
  rcases right _ forward.read i with eq | other
  · exact eq.symm
  exact hole.trans other.symm

/-- Keep the original owner fixed in the setter. Its range is the
domain of this loan, including any logical history captured at entry. -/
def editDomain (src : Domain P S D lower caller A) (read : A → B) (write : B → A) :
    Domain P S D lower caller {x : A // write (read x) = x} where
  ty := src.ty
  point x := src.point x.val
  fixed x := src.fixed x.val
  exact _ _ h := Subtype.ext (src.exact _ _ h)

/-- A caller can discharge the laws at just one owner. Replacing twice
uses the original setter each time. No callback survives erasure. -/
def wholeLens (read : A → B) (write : B → A)
    (again : ∀ y, read (write y) = y)
    (front : ∀ y, Transport (src.point (write y)) (dst.point y))
    (back : ∀ y, Transport (dst.point y) (src.point (write y)))
    (aligned : S.Vs.align (lower src.ty) = S.Vs.align (lower dst.ty))
    (left : ∀ x, CanonicalImage (src.point x))
    (right : ∀ y, CanonicalImage (dst.point y)) :
    Lens (editDomain src read write) dst where
  get x := read x.val
  put _ y := ⟨write y, congrArg write (again y)⟩
  getPut x := Subtype.ext x.property
  putGet _ y := again y
  putPut _ _ _ := rfl
  view x := by
    have h := front (read x.val)
    rw [x.property] at h
    exact h
  back x := by
    have h := back (read x.val)
    rw [x.property] at h
    exact h
  align := aligned
  encode x := by
    have e := canonical_eq (left _) (right _) (front (read x.val)) (back (read x.val))
    rw [x.property] at e
    exact e

theorem whole_entry (a : A) (read : A → B) (write : B → A)
    (first : write (read a) = a) (again : ∀ y, read (write y) = y) :
    ∃ y, a = write y ∧ ∀ z, a = write z → y = z := by
  refine ⟨read a,first.symm,?_⟩
  intro z h
  exact (congrArg read h).trans (again z)

/-- Canonical record storage. A store places each field at the next
aligned offset and leaves the gap and final padding uninitialized.
A read still has to tolerate every possible content of those holes. -/
def fieldBytes (lower : Ty → S.Vs.Ty) (extent off : Nat) :
    List (Occurrence S D) → List AByte
  | [] => List.replicate (extent - off) .uninit
  | f :: fs =>
    let t := lower f.ty
    let p := Storage.alignUp off (S.Vs.align t)
    List.replicate (p - off) .uninit ++ S.Vs.encode f.value ++
      fieldBytes lower extent (p + S.Vs.size t) fs

def FieldEncoder (x : Endpoint P S D lower caller) : Prop :=
  S.Vs.encode x.val = fieldBytes lower (S.Vs.size (lower x.ty)) 0 x.runtimeFields

/-- For an ordinary byte writer there are no holes at all. -/
theorem writer_canonical {V : Values} {t : V.Ty} (w : Writer V t A) (x : A) :
    CanonicalField V t (w.repr x) := by
  intro bs ok i
  rw [w.canonical _ (w.typed x)] at ok
  obtain ⟨y,h,e⟩ := w.of_decode ok
  have bytes := w.exact bs y h
  rw [e] at bytes
  exact Or.inl (by rw [bytes])

private theorem next_boundary (n a : Nat) (pos : 0 < a) : n ≤ Storage.alignUp n a := by
  unfold Storage.alignUp
  rw [Nat.mul_comm]
  have := Nat.mod_lt (n + a - 1) pos
  have := Nat.div_add_mod (n + a - 1) a
  omega

private theorem canonical_fields (bs : List AByte) (off : Nat) (fs : List (Occurrence S D))
    (h : fieldReads lower bs off fs)
    (leaves : ∀ f ∈ fs, CanonicalField S.Vs (lower f.ty) f.value) (i : Nat) :
    (fieldBytes lower bs.length off fs)[i]? = bs[off + i]? ∨
    (fieldBytes lower bs.length off fs)[i]? = some AByte.uninit := by
  induction fs generalizing i off with
  | nil =>
    rw [fieldBytes, List.getElem?_replicate]
    split
    · exact Or.inr rfl
    · exact Or.inl (List.getElem?_eq_none (by omega)).symm
  | cons f fs ih =>
    let t := lower f.ty
    let p := Storage.alignUp off (S.Vs.align t)
    let n := S.Vs.size t
    have ahead : off ≤ p := next_boundary _ _ (S.Vs.align_pos t)
    obtain ⟨_,decoded,tail⟩ := h
    have len : (S.Vs.encode f.value).length = n :=
      S.Vs.encode_len _ _ (S.Vs.decode_ty _ _ _ _ decoded)
    simp only [fieldBytes, List.append_assoc, List.getElem?_append, List.length_replicate, len]
    by_cases gap : i < p - off
    · right
      rw [ite_eq_left gap, List.getElem?_replicate, ite_eq_left gap]
    rw [ite_eq_right gap]
    by_cases inside : i - (p - off) < n
    · rw [ite_eq_left inside]
      have same := leaves f List.mem_cons_self _ decoded (i - (p - off))
      rw [List.getElem?_take, ite_eq_left inside, List.getElem?_drop] at same
      have eq : p + (i - (p - off)) = off + i := by omega
      rw [← eq]
      exact same
    rw [ite_eq_right inside]
    have eq : p + n + (i - (p - off) - n) = off + i := by omega
    rw [← eq]
    exact ih _ tail (fun g hg => leaves g (List.mem_cons_of_mem _ hg)) _

/-- The codec premises of a mutable loan can be discharged separately
for the two records. A target gap has no premise about its contents. -/
theorem record_canonical {x : Endpoint P S D lower caller}
    (enc : FieldEncoder x) (dec : FieldDecoder x)
    (leaves : ∀ f ∈ x.runtimeFields, CanonicalField S.Vs (lower f.ty) f.value) :
    CanonicalImage x := by
  intro bs ok i
  obtain ⟨size,h⟩ := (dec bs).mp ok
  rw [enc, ← size]
  simpa using canonical_fields bs 0 _ h leaves i

/-- Given two *individual* record codecs, it suffices to prove ordered
field equality for the getter and the three lens equations. The source
domain may carry arbitrary pure history. Neither direction of transport,
the equality of encodings nor the exchange of holdings is a user axiom. -/
def recordLens (get : A → B) (put : A → B → A)
    (gp : ∀ x, put x (get x) = x)
    (pg : ∀ x y, get (put x y) = y)
    (pp : ∀ x y z, put (put x y) z = put x z)
    (layout : Storage.bytesOf P src.ty = Storage.bytesOf P dst.ty)
    (left : ∀ x, FieldDecoder (src.point x) ∧ FieldEncoder (src.point x) ∧
      S.Vs.hasTy (src.point x).val (lower (src.point x).ty))
    (right : ∀ y, FieldDecoder (dst.point y) ∧ FieldEncoder (dst.point y) ∧
      S.Vs.hasTy (dst.point y).val (lower (dst.point y).ty))
    (fields : ∀ x, (src.point x).runtimeFields = (dst.point (get x)).runtimeFields)
    (entry : A) : Lens src dst := by
  have sizes (x : A) : Storage.bytesOf P (src.point x).ty =
      Storage.bytesOf P (dst.point (get x)).ty := by rw [src.fixed, dst.fixed, layout]
  have read (x : A) := records (left x).1 (right (get x)).1 (left x).2.2 (sizes x) (fields x)
  refine ⟨get,put,gp,pg,pp,fun x => (read x).1,?_,?_,?_⟩
  · intro x
    exact (records (right (get x)).1 (left x).1 (right (get x)).2.2
      (sizes x).symm (fields x).symm).1
  · simpa only [src.fixed,dst.fixed] using (read entry).2
  · intro x
    have l := (left x).2.1
    have r := (right (get x)).2.1
    unfold FieldEncoder at l r
    rw [l,r,(read x).1.extent,fields x]

def Lens.comp (l : Lens src dst) (r : Lens dst endp) : Lens src endp where
  get x := r.get (l.get x)
  put x z := l.put x (r.put (l.get x) z)
  getPut x := by rw [r.getPut,l.getPut]
  putGet x z := by rw [l.putGet,r.putGet]
  putPut x y z := by rw [l.putGet,r.putPut,l.putPut]
  view x := (l.view x).trans (r.view (l.get x))
  back x := (r.back (l.get x)).trans (l.back x)
  align := l.align.trans r.align
  encode x := (l.encode x).trans (r.encode (l.get x))

theorem Lens.restore (l : Lens src dst) (x : A) (y : B) :
    Transport (src.point (l.put x y)) (dst.point y) ∧
    S.Vs.encode (src.point (l.put x y)).val = S.Vs.encode (dst.point y).val := by
  have h := l.view (l.put x y)
  have e := l.encode (l.put x y)
  rw [l.putGet] at h e
  exact ⟨h,e⟩

/-- The reverse direction is needed even for images that neither
encoder produces. This preserves the mask under an in-place update. -/
theorem Lens.write_image (l : Lens src dst) (x : A) (y : B) (bs : List AByte) :
    (dst.point y).admits bs ↔ (src.point (l.put x y)).admits bs := by
  have back := l.back (l.put x y)
  rw [l.putGet] at back
  exact ⟨back.accepts bs, (l.restore x y).1.accepts bs⟩

/-- On close, all intermediate writes disappear from the restored
owner. This equality covers its hidden history, even after reborrows. -/
theorem Lens.close (l : Lens src dst) (x : A) (writes : List B) (last : B) :
    (src.point (l.put (writes.foldl l.put x) last)).val =
      (src.point (l.put x last)).val := by
  induction writes generalizing x with
  | nil => rfl
  | cons y ys ys_ih =>
    rw [List.foldl_cons, ys_ih, l.putPut]

/-- A typed take followed by a store lowers to a raw read of the old
image and a write of the incoming image. Taking the ghost record does
not affect the intervening bytes. -/
private theorem physical {m m' : Mem S.Vs} {a : Loc} {t : S.Vs.Ty} {v old : S.Vs.V}
    (step : Proverb.Machine.Replace (S := S) m t a v old m') :
    ∃ bs g mid, S.Vs.decode t bs g = some old ∧
      Raw.Step m.raw (.read a.addr (S.Vs.size t) (S.Vs.align t)) (.bytes bs) mid ∧
      Raw.Step mid (.write a.addr (S.Vs.encode v) (S.Vs.align t)) .unit m'.raw := by
  obtain ⟨m1,take,store⟩ := step
  obtain ⟨r,raw,ag⟩ := take.lowers
  obtain ⟨u,write,unit⟩ := store.lowers
  cases u <;> try contradiction
  cases r <;> try contradiction
  obtain ⟨b,q,_,_,dec⟩ := ag
  exact ⟨_,_,_,dec,raw,write⟩

/-- A *whole value* replacement. Quantify over every legal target,
without requiring the old domain to contain every source value. -/
theorem Lens.replace (l : Lens src dst)
    (complete : ∀ v, S.Vs.hasTy v (lower dst.ty) → ∃ y, (dst.point y).val = v)
    {a : Loc} {c : Nat} {Q : Type} (I : TypedPlaceMut S c (lower src.ty) a A Q)
    (repr : ∀ x, I.repr x = (src.point x).val)
    {w : World S} (inv : Inv S w) (p : Q) (ready : I.read.ready p)
    (x : A) (atSource : I.read.value p ready = (src.point x).val)
    (v : S.Vs.V) (valid : S.Vs.hasTy v (lower dst.ty))
    (frame : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost v)) frame)) :
    ∃ y m bs mid, (dst.point y).val = v ∧
      (dst.point (l.get (l.put x y))).val = v ∧
      observe m (lower src.ty) a = some (src.point (l.put x y)).val ∧
      Inv S ⟨m, join (I.read.stakes (I.set p (l.put x y)))
        (join (S.gst (S.Vs.ghost (dst.point (l.get x)).val)) frame)⟩ ∧
      (dst.point (l.get x)).admits bs ∧
      Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower dst.ty)) (S.Vs.align (lower dst.ty)))
        (.bytes bs) mid ∧
      Raw.Step mid (.write a.addr (S.Vs.encode v) (S.Vs.align (lower dst.ty))) .unit m.raw := by
  obtain ⟨y,rfl⟩ := complete v valid
  obtain ⟨back,enc⟩ := l.restore x y
  have incoming := back.stakes
  rw [← incoming, ← repr (l.put x y)] at own
  obtain ⟨⟨m,step⟩,post⟩ := via_write_typed inv I p (l.put x y) ready frame own
  obtain ⟨_,held,obs⟩ := post _ _ step
  obtain ⟨bs,g,mid,dec,read,write⟩ := physical step
  have view := l.view x
  have size := view.extent
  rw [src.fixed,dst.fixed] at size
  rw [atSource,view.stakes] at held
  rw [repr] at obs
  rw [repr,enc,l.align] at write
  rw [size,l.align] at read
  refine ⟨y,m,bs,mid,rfl,by rw [l.putGet],obs,held,?_,read,write⟩
  apply view.accepts
  unfold Endpoint.admits
  rw [atSource] at dec
  rw [src.fixed,S.Vs.decode_ghost _ _ _ _ dec]
  exact dec

/-- A setter fixed at loan entry. The source may have values outside
the range, with no corresponding target, even when B is empty. The
entry proof separately supplies a value in the range. -/
structure Setter (src : Domain P S D lower caller A) (dst : Domain P S D lower caller B) where
  put : B → A
  one : ∀ y z, put y = put z → y = z
  view : ∀ y, Transport (src.point (put y)) (dst.point y)
  back : ∀ y, Transport (dst.point y) (src.point (put y))
  align : S.Vs.align (lower src.ty) = S.Vs.align (lower dst.ty)
  encode : ∀ y, S.Vs.encode (src.point (put y)).val = S.Vs.encode (dst.point y).val

def Lens.freeze (l : Lens src dst) (x : A) : Setter src dst where
  put := l.put x
  one y z h := (l.putGet x y).symm.trans ((congrArg l.get h).trans (l.putGet x z))
  view y := (l.restore x y).1
  back y := by
    have h := l.back (l.put x y)
    rw [l.putGet] at h
    exact h
  align := l.align
  encode y := (l.restore x y).2

theorem Setter.unique (s : Setter src dst) (x : A) (start : B) (first : s.put start = x) :
    ∃ y, s.put y = x ∧ ∀ z, s.put z = x → z = y :=
  ⟨start, first, fun y h => s.one y start (h.trans first.symm)⟩

/-- Index the owner by the reachable values only. The domain is exact
because the setter is injective. There is no choice of a default B. -/
def Setter.range (s : Setter src dst) : Domain P S D lower caller B where
  ty := src.ty
  point y := src.point (s.put y)
  fixed y := src.fixed (s.put y)
  exact y z h := s.one y z (src.exact _ _ h)

def Setter.lens (s : Setter src dst) : Lens s.range dst where
  get y := y
  put _ z := z
  getPut _ := rfl
  putGet _ _ := rfl
  putPut _ _ _ := rfl
  view := s.view
  back := s.back
  align := s.align
  encode := s.encode

/-- Restrict only what can be written. The owner retains the same
read protocol, readiness, stakes and machine address. -/
def Setter.place (s : Setter src dst) {c : Nat} {a : Loc} {Q : Type}
    (I : TypedPlaceMut S c (lower src.ty) a A Q) :
    TypedPlaceMut S c (lower s.range.ty) a B Q where
  read := I.read
  repr y := I.repr (s.put y)
  typed y := I.typed (s.put y)
  set p y := I.set p (s.put y)
  ready p y := I.ready p (s.put y)
  result p y := I.result p (s.put y)
  frame p y := I.frame p (s.put y)
  write p y := I.write p (s.put y)

theorem Setter.replace (s : Setter src dst)
    (complete : ∀ v, S.Vs.hasTy v (lower dst.ty) → ∃ y, (dst.point y).val = v)
    {a : Loc} {c : Nat} {Q : Type} (I : TypedPlaceMut S c (lower src.ty) a A Q)
    (repr : ∀ x, I.repr x = (src.point x).val)
    {w : World S} (inv : Inv S w) (p : Q) (ready : I.read.ready p)
    (x : A) (atSource : I.read.value p ready = (src.point x).val)
    (start : B) (first : s.put start = x)
    (v : S.Vs.V) (valid : S.Vs.hasTy v (lower dst.ty))
    (other : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost v)) other)) :
    ∃ y m bs mid, (dst.point y).val = v ∧
      observe m (lower src.ty) a = some (src.point (s.put y)).val ∧
      Inv S ⟨m, join (I.read.stakes (I.set p (s.put y)))
        (join (S.gst (S.Vs.ghost (dst.point start).val)) other)⟩ ∧
      (dst.point start).admits bs ∧
      Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower dst.ty)) (S.Vs.align (lower dst.ty)))
        (.bytes bs) mid ∧
      Raw.Step mid (.write a.addr (S.Vs.encode v) (S.Vs.align (lower dst.ty))) .unit m.raw := by
  subst x
  obtain ⟨y,m,bs,mid,h,_,rest⟩ := s.lens.replace complete (s.place I)
    (fun z => repr (s.put z)) inv p ready start atSource v valid other own
  exact ⟨y,m,bs,mid,h,rest⟩

end Proverb.CoreSpec.Kernel.Protection
