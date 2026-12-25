import Containers
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section
variable {A : Type} {m : Mem vs} {o : Rights}

def retained (i : Nat) := issued (edit (tokS (Vs := vs) i 1 1))

theorem newCell (d : Desc A) (x : A) (free : machine.gst (pack d x).2 = empty)
    (h : Inv machine ⟨m,o⟩) :
    ∃ out : Mem vs, out.next = m.next+1 ∧
      Inv machine ⟨out, join (cell d m.next x) (join (retained m.next) o)⟩ := by
  have b := birth_step h (Step.birth m 1 1 1 (by decide))
  let slot := openCell A (cellLoc m.next) none
  let tok := edit (tokS (Vs := vs) m.next 1 1)
  have e := exchange_step b (c := 1) (o := o)
    (x := edit (hborn ⟨m.next,0⟩ 1 1)) (y := join slot tok)
    (comm _ _) (by
      intro v rest hb
      change hbooks _ (total (join (edit _) rest)) at hb
      change hbooks _ (total (join (join slot tok) rest))
      erw [total_join,total_edit] at hb
      unfold slot tok openCell
      erw [total_join,total_join,total_edit,total_edit]
      exact carve (Vs := vs) A _ 1 1 (Nat.le_refl 1) (Nat.dvd_refl 1) _ _ hb)
  change Inv machine ⟨_,join (issued (join slot tok)) o⟩ at e
  rw [issued_join,assoc] at e
  have shift : join (issued slot) (join (issued tok) o) =
      join (issued slot) (join (machine.gst (pack d x).2) (join (issued tok) o)) := by
    rw [free,unit_left]
  obtain ⟨nf,post⟩ := triple_step e (initCell A (cellLoc m.next) (pack d x) rfl)
    (o := join (issued tok) o) shift
  obtain ⟨r,out,st⟩ := not_not.mp nf
  refine ⟨out,?_,?_⟩
  · cases st; rfl
  have k := post _ _ st
  change Inv machine ⟨out,join (cell d m.next x) (join empty (join (retained m.next) o))⟩ at k
  rwa [unit_left] at k

theorem newPair (b : Bool) :
    ∃ out : Mem vs, ∃ frame : Rights, Inv machine ⟨out,join (permit ⟨0,1,b⟩) frame⟩ := by
  obtain ⟨m1,n1,h1⟩ := newCell primary b (params.gst_copy _ ⟨rfl,rfl⟩) Inv.initial
  obtain ⟨m2,_,h2⟩ := newCell backup (code b) (params.gst_copy _ ⟨rfl,rfl⟩) h1
  rw [n1,← assoc (retained _),comm (retained _) (cell _ _ _),assoc (cell primary _ _),
      ← assoc, comm (cell backup _ _)] at h2
  exact ⟨m2,_,(openClose _).mpr h2⟩

def ticket : Desc Ticket := ⟨fun _ => .data 0, fun _ => [], fun p => [p]⟩

theorem single_empty (i : Nat) : Holding.single (F := machine.F) i empty = empty := by
  funext j; by_cases e : i = j
  · subst j; simp
  · simp [Holding.single_ne _ e]

theorem ticket_owns (p : Ticket) : resources ticket p = permit p := by
  change join (Holding.single (F := machine.F) 0 empty)
    (join (issued (closedClaim p)) empty) = _
  rw [single_empty,unit_left,unit]; rfl

theorem box_owns (d : Desc A) (i : Nat) (x : A) :
    resources (box d) ⟨i,x⟩ = join (full d i x) (token i) := by
  change join (Holding.single (F := machine.F) 0 (join (own (i,pack d x)) empty))
    empty = _
  rw [unit]; erw [unit,distribute]; rfl

-- Moving out recovers exactly the stored value's directly held resources.
theorem extract (d : Desc A) (x : A) (i : Nat)
    (h : Inv machine ⟨m,join (full d i x) o⟩) :
    ∃ out, Step m (.take A (cellLoc i)) (.val (pack d x)) out ∧
      Inv machine ⟨out, join (resources d x) (join (vacant A i) o)⟩ := by
  obtain ⟨nf,post⟩ := triple_step h (typed_take d i x) (o := o)
    (by change join _ _ = join _ (join empty _); rw [unit_left]; rfl)
  obtain ⟨r,out,s⟩ := not_not.mp nf
  have eq := take_reply (S := machine) s (exact_read d x i m o h)
  subst r
  refine ⟨out,s,?_⟩
  have k := post _ _ s
  change Inv machine ⟨out,join (vacant A i) (join (resources d x) o)⟩ at k
  rwa [← assoc, comm (vacant _ _), assoc] at k
end
end Twin
