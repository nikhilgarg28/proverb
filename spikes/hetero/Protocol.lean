import Places
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section
variable {A : Type} {m : Mem vs} {o : Rights}

def permit (p : Ticket) := issued (closedClaim p)
def cell (d : Desc A) (i : Nat) (x : A) := issued (edit (stored d i PFrac.one x))
def pending (i j : Nat) (b : Bool) (y : UInt8) :=
  join (cell primary i b) (cell backup j y)

theorem issued_join (x y : Stake) :
    issued (join x y) = join (issued x) (issued y) := by
  funext t
  change Holding.single (F := machine.F) 1 (join x y) t = join
    (Holding.single (F := machine.F) 1 x t) (Holding.single (F := machine.F) 1 y t)
  by_cases h : 1 = t
  · subst t; simp [Holding.single]
  · simp [Holding.single,h,unit]

theorem exchange {x y : Stake} (e : total x = total y)
    (h : Inv machine ⟨m, join (issued x) o⟩) :
    Inv machine ⟨m, join (issued y) o⟩ := by
  refine exchange_step h (c := 1) (x := x) (y := y) (o := o) rfl ?_
  intro v rest hb
  change hbooks _ (total (join x rest)) at hb
  change hbooks _ (total (join y rest))
  erw [total_join,e] at hb
  erw [total_join]
  exact hb

theorem openClose (p : Ticket) :
    Inv machine ⟨m,join (permit p) o⟩ ↔
      Inv machine ⟨m,join (pending p.left p.right p.bit (code p.bit)) o⟩ := by
  unfold permit pending cell
  rw [← issued_join]
  have eq : total (closedClaim p) = total (join (edit (stored primary p.left PFrac.one p.bit))
      (edit (stored backup p.right PFrac.one (code p.bit)))) := by
    rw [total_join,total_edit,total_edit,total_seal]; rfl
  exact ⟨exchange eq,exchange eq.symm⟩

theorem readCell (d : Desc A) (i : Nat) (x : A)
    (h : Inv machine ⟨m, join (cell d i x) o⟩) :
    observe m A (cellLoc i) = some (pack d x) :=
  via_read h (place A (cellLoc i)).toPlaceImpl (s := pack d x) (o := o) trivial rfl

theorem writeCell (d : Desc A) (i : Nat) (x y : A)
    (hx : machine.gst (pack d x).2 = empty)
    (hy : machine.gst (pack d y).2 = empty)
    (h : Inv machine ⟨m, join (cell d i x) o⟩) :
    ∃ out, Replace m A (cellLoc i) (pack d y) (pack d x) out ∧
      Inv machine ⟨out, join (cell d i y) o⟩ := by
  have e : join (cell d i x) o = join (cell d i x) (join (machine.gst (pack d y).2) o) := by
    rw [hy,unit_left]
  obtain ⟨⟨out,st⟩,post,_⟩ := via_write h (place A (cellLoc i))
    (s := pack d x) (v := pack d y) (o := o) trivial rfl e
  have ok := (post _ _ st).2
  change Inv machine ⟨out,join (cell d i y) (join (machine.gst (pack d x).2) o)⟩ at ok
  rw [hx,unit_left] at ok
  exact ⟨out,st,ok⟩

theorem bothRead (i j : Nat) (b : Bool) (y : UInt8)
    (h : Inv machine ⟨m,join (pending i j b y) o⟩) :
    observe m Bool (cellLoc i) = some (pack primary b) ∧
    observe m UInt8 (cellLoc j) = some (pack backup y) := by
  unfold pending at h
  constructor
  · rw [assoc] at h; exact readCell _ _ _ h
  · rw [comm (cell primary i b),assoc] at h; exact readCell _ _ _ h

-- Even switching frames cannot close a mismatched pair at the same two locations.
theorem reject_partial (i j : Nat) (b : Bool) (y : UInt8) (bad : y ≠ code b)
    (h : Inv machine ⟨m,join (pending i j b y) o⟩) (c : Bool) (r : Rights) :
    ¬ Inv machine ⟨m,join (permit ⟨i,j,c⟩) r⟩ := by
  intro ok
  obtain ⟨a,z⟩ := bothRead i j b y h
  obtain ⟨a',z'⟩ := bothRead i j c (code c) ((openClose _).mp ok)
  have eq := pack_inj primary (Option.some.inj (a.symm.trans a'))
  subst c
  exact bad (pack_inj backup (Option.some.inj (z.symm.trans z')))

theorem update (p : Ticket) (b : Bool) (h : Inv machine ⟨m,join (permit p) o⟩) :
    ∃ mid out, Replace m Bool (cellLoc p.left) (pack primary b) (pack primary p.bit) mid ∧
      Inv machine ⟨mid,join (pending p.left p.right b (code p.bit)) o⟩ ∧
      Replace mid UInt8 (cellLoc p.right) (pack backup (code b)) (pack backup (code p.bit)) out ∧
      Inv machine ⟨out,join (permit {p with bit := b}) o⟩ := by
  have start := (openClose p).mp h
  unfold pending at start
  rw [assoc] at start
  obtain ⟨mid,s,k⟩ := writeCell primary p.left p.bit b
    (params.gst_copy _ ⟨rfl,rfl⟩) (params.gst_copy _ ⟨rfl,rfl⟩) start
  rw [← assoc] at k
  have saved := k
  rw [comm (cell primary _ _),assoc] at k
  obtain ⟨out,t,last⟩ := writeCell backup p.right (code p.bit) (code b)
    (params.gst_copy _ ⟨rfl,rfl⟩) (params.gst_copy _ ⟨rfl,rfl⟩) k
  rw [← assoc,comm (cell backup _ _)] at last
  exact ⟨mid,out,s,saved,t,(openClose _).mpr last⟩
end
end Twin
