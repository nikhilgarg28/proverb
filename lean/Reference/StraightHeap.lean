import Reference.StraightPlace
import Proverb.CoreSpec.Lemmas

/-! From a resolved Core place to a machine slot, and from ownership
inside its block to ownership across the entire heap. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned Shared.Sample

variable {m : Machine} {s : Slot} {v root : Stored} {q : Place KTm KTy}

def Runs (m : Machine) (a : Action α) (x : α) (n : Machine) :=
  a.run m = .ok (x,n)

theorem Runs.bind {a : Action α} {b : α → Action β} {n u : Machine} {x y}
    (first : Runs m a x n) (second : Runs n (b x) y u) : Runs m (a >>= b) y u := by
  unfold Runs at *
  simp only [StateT.run_bind,first]
  exact second

theorem Runs.access (noLoans : m.frame.loans = []) (s : Slot) (reason : Option Fault) :
    Runs m (access s reason) () m := by
  simp [Runs,Owned.access,StateT.run_bind,noLoans]
  <;> rfl

theorem Runs.localSlot (noLoans : m.frame.loans = []) {x b}
    (found : m.frame.locals.lookup x = some b) : Runs m (slot (.loc x)) ⟨b,[]⟩ m := by
  rw [slot]
  simp [Runs,Owned.localSlot,StateT.run_bind,noLoans,found]
  <;> rfl

theorem Runs.field (base : Runs m (slot q) s m) (f : String) :
    Runs m (slot (.field q f)) {s with path := s.path ++ [f]} m := by
  rw [slot]
  exact base.bind (by rfl)

def install (m : Machine) (b : Nat) (x : Stored) : Machine :=
  {m with heap := updateEntry m.heap b x}

theorem Runs.change {op : Stored → Except Failure (α × Stored)} {x a}
    (found : m.heap.lookup s.block = some root) (ok : op root = .ok (a,x)) :
    Runs m (Owned.change s op) a (install m s.block x) := by
  have h : m.change s op = .ok (a,install m s.block x) := by
    simp only [Machine.change,found,ok]
    <;> rfl
  simp [Runs,Owned.change,StateT.run_bind,h]
  <;> rfl

structure Located (m : Machine) (s : Slot) (v : Stored) where
  root : Stored
  found : m.heap.lookup s.block = some root
  focus : Focus root s.path v

def Located.replace (l : Located m s v) (x : Stored) := install m s.block (l.focus.put x)

theorem Located.balance (l : Located m s v) (unique : (m.heap.map Prod.fst).Nodup) :
    ∃ outside, (storedIds m.heap).Perm (outside ++ v.ids) ∧
      ∀ x, (storedIds (l.replace x).heap).Perm (outside ++ x.ids) := by
  obtain ⟨back,others,split⟩ := splitEntry unique l.found
  have all (x : Stored) :
      (storedIds (l.replace x).heap).Perm ((others ++ l.focus.outside) ++ x.ids) := by
    rw [List.append_assoc]
    exact (split _).trans ((l.focus.ids x).append_left _)
  refine ⟨_,?_,all⟩
  simpa only [replace,install,l.focus.back,back] using all v

theorem Located.copy (l : Located m s v) (atSlot : Runs m (slot q) s m)
    (unique : (m.heap.map Prod.fst).Nodup)
    (whole : v.whole s false = .ok ()) (plain : v.ids = []) :
    Runs m (operand (.copy q)) v m := by
  rw [Owned.operand]
  have same : install m s.block l.root = m := by
    simp [install, (splitEntry unique l.found).1]
  apply atSlot.bind
  have h := Runs.change (s := s) (op := readAt s none) l.found (l.focus.copy s rfl whole plain)
  rw [same] at h
  exact h

theorem Located.move (l : Located m s v) (atSlot : Runs m (slot q) s m)
    (noLoans : m.frame.loans = []) (whole : v.whole s false = .ok ()) :
    Runs m (operand (.move q)) v (l.replace (.gone v.ids .moved)) := by
  rw [Owned.operand]
  apply atSlot.bind
  apply (Runs.access noLoans s (some .moveBorrowed)).bind
  exact Runs.change l.found (l.focus.move s .moved rfl whole)

theorem Located.write (l : Located m s v) (x : Stored)
    (noLoans : m.frame.loans = []) (empty : v.ids = []) :
    Runs m (Owned.write s x) () (l.replace x) := by
  unfold Owned.write
  apply (Runs.access noLoans s none).bind
  apply Runs.change l.found
  simp only [l.focus.write s x rfl empty]
  rfl


/-- Only the correspondence of local names is needed to resolve an
address. The contents may still be moved out or under construction. -/
def Names (S : State Term SortOf) (m : Machine) : Prop :=
  m.frame.loans = [] ∧ ∀ x l, S.lookup x = some l → ∃ b, m.frame.locals.lookup x = some b

def Resolved (S : State Term SortOf) (m : Machine) (rp : RPlace Term) (s : Slot) : Prop :=
  ∃ x l, S.lookup x = some l ∧ m.frame.locals.lookup x = some s.block ∧
    rp = ⟨.loc x,s.path.map RProj.field⟩

theorem resolvePlace {m : Machine} {q : Place KTm KTy}
    {K : Logic Term SortOf} {D : Decls Term SortOf} {S : State Term SortOf}
    {p : Place Term SortOf} {rp : RPlace Term} {T : CTy Term SortOf}
    {c : Content Term SortOf} (names : Names S m)
    (ok : PlaceOk K D S p rp T c) (project : Input.place p = .ok q) (path : Path q) :
    ∃ s, Resolved S m rp s ∧ Runs m (slot q) s m := by
  cases p <;> simp only [Input.place] at project
  case loc x =>
    change Except.ok (Place.loc x) = Except.ok q at project
    cases project
    obtain ⟨rfl,_,found⟩ := ok.loc_inv
    obtain ⟨b,addr⟩ := names.2 _ _ found
    exact ⟨⟨b,[]⟩,⟨_,_,found,addr,rfl⟩,Runs.localSlot names.1 addr⟩
  case field parent f =>
    cases eq : Input.place parent with
    | error e => rw [eq] at project; contradiction
    | ok base =>
      rw [eq] at project
      change Except.ok (Place.field base f) = Except.ok q at project
      cases project
      obtain ⟨_,_,_,prev,rfl,_⟩ := ok.field_inv
      obtain ⟨s,⟨x,l,found,addr,rfl⟩,run⟩ := resolvePlace names prev eq (show Path base from path)
      refine ⟨{s with path := s.path ++ [f]},⟨x,l,found,addr,?_⟩,run.field f⟩
      simp [RPlace.push]
  case payload p t =>
    cases h : Input.place p <;> rw [h] at project <;> cases project
    exact False.elim path
  case elem p i _ =>
    cases h : Input.place p <;> rw [h] at project
    · contradiction
    cases hi : Input.op i <;> rw [hi] at project <;> cases project
    exact False.elim path
  all_goals contradiction
termination_by sizeOf p

end Reference.Straight
