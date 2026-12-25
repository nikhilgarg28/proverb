import Proverb.Machine.HeapOps

open Proverb.Machine Proverb.Machine.Charter Classical
namespace Spike
noncomputable section

-- B with only footprint stakes loses exact reads. Two worlds with the same
-- footprint and bytes can disagree about an erased bit. Even a nondeterministic
-- books predicate cannot justify both exact read claims from the same stake.
theorem footprint_gap {S W : Type} (books : W → S → Prop) (read : W → Bool)
    (s : S) (w : W) (ok : books w s)
    (claim : ∀ b : Bool, ∀ m, books m s → read m = b) : False := by
  have h := (claim true w ok).symm.trans (claim false w ok)
  contradiction

-- C-lite. Only the semantic interpretation contains a dependent package.
-- Children are directly held whole grants, never transitive closure.
inductive Record : Type 1 where
  | mk (A : Type) (x : A) (children : List (Nat × AByte × Record))

def Record.tag : Record → Type
  | .mk A _ _ => A

def Record.links : Record → List (Nat × AByte × Record)
  | .mk _ _ l => l

abbrev Value := AByte × Record
def decode (A : Type) (bs : List AByte) (g : Record) : Option Value :=
  match bs with
  | [b] => if g.tag = A then some (b,g) else none
  | _ => none

-- One runtime byte per slot. Restrict copy conservatively to no children.
abbrev vs : Values where
  Ty := Type
  V := Value
  G := Record
  tyEq := Classical.typeDecidableEq _
  size _ := 1
  align _ := 1
  hasTy v t := v.2.tag = t
  encode v := [v.1]
  ghost := Prod.snd
  decode := decode
  copyable g := g.links = []
  plain _ := none
  plain_copyable _ _ h := by contradiction
  align_pos _ := by decide
  align_dvd_size _ := by decide
  encode_len _ _ _ := rfl
  roundtrip v t h := by simp [decode, h]
  decode_ty t bs g v h := by
    unfold decode at h
    split at h <;> simp_all
    obtain ⟨ht, rfl⟩ := h
    exact ht
  decode_ghost t bs g v h := by
    unfold decode at h
    split at h <;> simp_all
    obtain ⟨_, rfl⟩ := h
    rfl

structure Desc (A : Type) where
  byte : A → AByte
  children : A → List (Nat × Value)

variable {A B : Type}

def pack (d : Desc A) (x : A) : Value :=
  (d.byte x, .mk A x (d.children x))

theorem pack_inj (d : Desc A) {x y : A} (h : pack d x = pack d y) : x = y := by
  unfold pack at h
  injection h with _ hg
  cases hg
  rfl

def stored (d : Desc A) (i : Nat) (f : PFrac) (x : A) : HStake vs :=
  cellS (Vs := vs) A (cellLoc i) f (some (pack d x))

def own (p : Nat × Value) : HStake vs :=
  join (cellS (Vs := vs) p.2.2.tag (cellLoc p.1) PFrac.one (some p.2))
       (tokS p.1 1 1)

abbrev R := fun _ : Nat => HStake vs
def params : HeapParams vs R where
  gst g := Holding.single 0 (big (Record.links g) own)
  gst_copy g h := by
    change Record.links g = [] at h
    rw [h]
    change Holding.single (F := heapFamily vs R) 0 empty = empty
    funext i
    by_cases hi : 0 = i
    · subst i; simp
    · simp [Holding.single_ne _ hi]
  Cs := heapCorpSucc

abbrev machine := heapSetting params

theorem typed_init (d : Desc A) (i : Nat) (x : A) :
    Triple machine 0 (cellS (Vs := vs) A (cellLoc i) PFrac.one none)
      (.store A (cellLoc i) (pack d x)) (fun _ => stored d i PFrac.one x) :=
  init_triple params A (cellLoc i) (pack d x) rfl

theorem typed_take (d : Desc A) (i : Nat) (x : A) :
    Triple machine 0 (stored d i PFrac.one x) (.take A (cellLoc i))
      (fun _ => cellS (Vs := vs) A (cellLoc i) PFrac.one none) :=
  take_triple params A (cellLoc i) (pack d x)

theorem halves (d : Desc A) (i : Nat) (x : A) :
    stored d i PFrac.one x = join (stored d i PFrac.half x) (stored d i PFrac.half x) :=
  halves_eq _ _ _

theorem agree (d : Desc A) (x y : A) (f g : PFrac)
    (h : ((CellPart.part (Vs := vs) A f (some (pack d x))).join
      (.part A g (some (pack d y)))).valid) : x = y := by
  erw [CellPart.join_pp] at h
  split at h
  · rename_i e
    exact pack_inj d (Option.some.inj e.2)
  · exact False.elim h

-- Source snapshots stay in Type, even under arbitrary function domains.
structure Box (A : Type) where
  block : Nat
  slot : A

structure Vec (A : Type) where
  base : Nat
  slots : List A

def ghost (A : Type) : Desc A := ⟨fun _ => .data 0, fun _ => []⟩
def box (d : Desc A) : Desc (Box A) :=
  ⟨fun b => .ptr ⟨b.block,0⟩ 0, fun b => [(b.block,pack d b.slot)]⟩

def cells (d : Desc A) (i : Nat) : List A → List (Nat × Value)
  | [] => []
  | x :: xs => (i,pack d x) :: cells d (i+1) xs

def vec (d : Desc A) : Desc (Vec A) :=
  ⟨fun v => .ptr ⟨v.base,0⟩ 0, fun v => cells d v.base v.slots⟩

def held (d : Desc A) (x : A) : HStake vs :=
  machine.gst (pack d x).2 0

theorem accounting (d : Desc A) (x : A) :
    held d x = big (d.children x) own := Holding.single_same (F := heapFamily vs R) 0 (big (d.children x) own)

theorem nested (d : Desc A) (i j : Nat) (x : A) :
    held (box (box d)) ⟨i,⟨j,x⟩⟩ =
    join (stored (box d) i PFrac.one ⟨j,x⟩) (tokS i 1 1) := by
  rw [accounting]
  change join _ empty = _
  rw [unit]
  rfl

-- Reallocation moves records, so every element's internal holdings remain
-- unchanged, even when the backing address changes.
theorem relocate (d : Desc A) (xs : List A) (i j : Nat) :
    (cells d i xs).map Prod.snd = (cells d j xs).map Prod.snd := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih => simp [cells, ih (i+1) (j+1)]

theorem range_split (d : Desc A) (l r : List A) (i : Nat) :
    cells d i (l ++ r) = cells d i l ++ cells d (i+l.length) r := by
  induction l generalizing i with
  | nil => simp [cells]
  | cons x xs ih => simp [cells, ih, Nat.add_assoc, Nat.add_comm 1]

abbrev History := (Box Nat → Prop) × (Nat → Nat)
def stress := vec (box (box (ghost History)))
theorem stress_exact (x y : Vec (Box (Box History)))
    (h : pack stress x = pack stress y) : x = y := pack_inj stress h

-- Interpret small claims only at the boundary to the semantic model.
abbrev Rights := Holding machine.F
def full (d : Desc A) (i : Nat) (x : A) : Rights :=
  Holding.single 0 (stored d i PFrac.one x)
def vacant (A : Type) (i : Nat) : Rights :=
  Holding.single 0 (cellS (Vs := vs) A (cellLoc i) PFrac.one none)

theorem exact_read (d : Desc A) (x : A) (i : Nat) (m : Mem vs) (o : Rights)
    (h : Inv machine ⟨m, join (full d i x) o⟩) :
    observe m A (cellLoc i) = some (pack d x) :=
  via_read h (grantPlace params A (cellLoc i) PFrac.one)
    (s := some (pack d x)) (o := o) rfl rfl

-- A genuine two-step machine execution. The frame is arbitrary and may
-- include the rest of a vector. Nested resources pass through moveOut/In.
theorem move_one (d : Desc A) (x : A) (i j : Nat) (m : Mem vs) (o : Rights)
    (h : Inv machine ⟨m, join (full d i x) (join (vacant A j) o)⟩) :
    ∃ m' m'' r, Step m (.take A (cellLoc i)) (.val (pack d x)) m' ∧
      Step m' (.store A (cellLoc j) (pack d x)) r m'' ∧
      Inv machine ⟨m'', join (full d j x) (join (vacant A i) o)⟩ := by
  have read := exact_read d x i m _ h
  obtain ⟨nf, after⟩ := triple_step h (typed_take d i x) (o := join (vacant A j) o)
    (by change join _ _ = join _ (join empty _); rw [unit_left]; rfl)
  obtain ⟨r, m', ht⟩ := not_not.mp nf
  have er := take_reply (S := machine) ht read
  subst r
  have mid := after _ _ ht
  change Inv machine ⟨m', join (vacant A i)
    (join (machine.gst (pack d x).2) (join (vacant A j) o))⟩ at mid
  have swap (a b c z : Rights) : join a (join b (join c z)) =
      join c (join b (join a z)) := by ac_rfl
  rw [swap] at mid
  obtain ⟨nf', post⟩ := triple_step mid (typed_init d j x) (o := join (vacant A i) o) rfl
  obtain ⟨r', m'', hs⟩ := not_not.mp nf'
  refine ⟨m',m'',r', ht,hs,?_⟩
  have result := post _ _ hs
  change Inv machine ⟨m'', join (full d j x) (join empty (join (vacant A i) o))⟩ at result
  rwa [unit_left] at result

def runCells (d : Desc A) (i : Nat) (xs : List A) : Rights :=
  big (cells d i xs) (fun p => Holding.single 0
    (cellS (Vs := vs) A (cellLoc p.1) PFrac.one (some p.2)))
def holes (A : Type) (i : Nat) (n : Nat) : Rights :=
  big (List.range' i n) (vacant A)

inductive Moved (d : Desc A) : Nat → Nat → List A → Mem vs → Mem vs → Prop where
  | done i j m : Moved d i j [] m m
  | next {i j x xs m m' m'' out r} :
    Step m (.take A (cellLoc i)) (.val (pack d x)) m' →
    Step m' (.store A (cellLoc j) (pack d x)) r m'' →
    Moved d (i+1) (j+1) xs m'' out → Moved d i j (x::xs) m out

theorem grow (d : Desc A) (xs : List A) (i j : Nat) (m : Mem vs) (o : Rights)
    (h : Inv machine ⟨m, join (runCells d i xs) (join (holes A j xs.length) o)⟩) :
    ∃ out, Moved d i j xs m out ∧
      Inv machine ⟨out, join (runCells d j xs) (join (holes A i xs.length) o)⟩ := by
  induction xs generalizing i j m o with
  | nil => exact ⟨m, .done .., h⟩
  | cons x xs ih =>
    have cons (k : Nat) : runCells d k (x::xs) = join (full d k x) (runCells d (k+1) xs) := rfl
    have room (k : Nat) : holes A k (x::xs).length = join (vacant A k) (holes A (k+1) xs.length) := rfl
    rw [cons,room] at h
    have perm (a b c e z : Rights) :
        join (join a b) (join (join c e) z) = join a (join c (join b (join e z))) := by ac_rfl
    rw [perm] at h
    obtain ⟨_,m'',_,ht,hs,mid⟩ := move_one d x i j m _ h
    have flip (a b c e z : Rights) :
        join a (join c (join b (join e z))) = join b (join e (join a (join c z))) := by ac_rfl
    rw [flip] at mid
    obtain ⟨out, steps, post⟩ := ih (i+1) (j+1) m'' _ mid
    refine ⟨out, .next ht hs steps, ?_⟩
    rw [cons,room,perm,flip]
    exact post

-- C as a change of presentation: every existing semantic Corp factors
-- through assertions with exactly the original arguments and frame law.
abbrev Assertion (v : Values) := View v → Prop
def interpret {v : Values} {f : Family} {t : Nat} (c : Corp v f t)
    (s : f.S t) : Assertion v := fun w => c.books w s
theorem books_iff {v : Values} {f : Family} {t : Nat} (c : Corp v f t)
    (s rest : f.S t) (w : View v) :
    interpret c (join s rest) w ↔ c.books w (join s rest) := Iff.rfl

-- Relate two different semantic cell types with any relation.
theorem related (d : Desc A) (e : Desc B) (x : A) (y : B) (i j : Nat)
    (m : Mem vs) (o : Rights) (P : A → B → Prop) (p : P x y)
    (h : Inv machine ⟨m, join (full d i x) (join (full e j y) o)⟩) :
    ∃ a b, observe m A (cellLoc i) = some (pack d a) ∧
      observe m B (cellLoc j) = some (pack e b) ∧ P a b := by
  refine ⟨x,y, exact_read d x i m _ h, ?_, p⟩
  rw [← assoc, comm (full d i x), assoc] at h
  exact exact_read e y j m _ h

end
end Spike

#print axioms Spike.grow
#print axioms Spike.related
#print axioms Spike.stress_exact
#print axioms Spike.nested
#print axioms Proverb.Machine.adequacy
