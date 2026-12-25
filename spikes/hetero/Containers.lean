import Protocol
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section
variable {A B : Type}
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

def ghost (A : Type) : Desc A := ⟨fun _ => .data 0, fun _ => [], fun _ => []⟩
def box (d : Desc A) : Desc (Box A) :=
  ⟨fun b => .ptr ⟨b.block,0⟩ 0, fun b => [(b.block,pack d b.slot)], fun _ => []⟩

def cells (d : Desc A) (i : Nat) : List A → List (Nat × Value)
  | [] => []
  | x :: xs => (i,pack d x) :: cells d (i+1) xs

def vec (d : Desc A) : Desc (Vec A) :=
  ⟨fun v => .ptr ⟨v.base,0⟩ 0, fun v => cells d v.base v.slots, fun _ => []⟩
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

def token (i : Nat) : Rights := Holding.single 0 (tokS (Vs := vs) i 1 1)
theorem distribute (a b : HStake vs) :
    Holding.single (F := machine.F) 0 (join a b) =
      join (Holding.single 0 a) (Holding.single 0 b) := by
  funext i
  change Holding.single (F := machine.F) 0 (join a b) i = join (Holding.single (F := machine.F) 0 a i) (Holding.single (F := machine.F) 0 b i)
  by_cases hi : 0 = i
  · subst i; simp [Holding.single]
  · simp [Holding.single, hi, unit]

theorem fresh (A : Type) {m : Mem vs} {o : Rights} (h : Inv machine ⟨m,o⟩) :
    Inv machine ⟨m.grow (Block.fresh 0 1 1),
      join (vacant A m.next) (join (token m.next) o)⟩ := by
  have b := birth_step h (Step.birth m 0 1 1 (by decide))
  have e := exchange_step b (c := 0) (o := o) (x := hborn ⟨m.next,0⟩ 1 1)
    (comm _ _) (carve (Vs := vs) A m.next 1 1 (Nat.le_refl 1) (Nat.dvd_refl 1))
  erw [distribute, assoc] at e
  exact e

def resources (d : Desc A) (x : A) : Rights := machine.gst (pack d x).2

theorem build_box (d : Desc A) (x : A) {m : Mem vs} {o : Rights}
    (h : Inv machine ⟨m,join (resources d x) o⟩) :
    ∃ out : Mem vs, out.next = m.next + 1 ∧
      Inv machine ⟨out,join (resources (box d) ⟨m.next,x⟩) o⟩ := by
  have b := fresh A h
  rw [← assoc (token _), comm (token _), assoc] at b
  obtain ⟨nf,post⟩ := triple_step b (typed_init d m.next x) (o := join (token m.next) o) rfl
  obtain ⟨r,out,s⟩ := not_not.mp nf
  refine ⟨out, ?_, ?_⟩
  · cases s; rfl
  have k := post _ _ s
  change Inv machine ⟨out,join (full d m.next x) (join empty (join (token m.next) o))⟩ at k
  rw [unit_left, ← assoc] at k
  have eq : resources (box d) ⟨m.next,x⟩ = join (full d m.next x) (token m.next) := by
    change join (Holding.single (F := machine.F) 0 (join (own (m.next, pack d x)) empty)) empty = _
    rw [unit]; erw [unit,distribute]
    rfl
  rw [eq]; exact k
