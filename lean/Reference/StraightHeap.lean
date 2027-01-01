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

private theorem alter_append (s : Slot) (d : Bool) (op : Stored → Except Failure (α × Stored))
    (p q : List String) (v : Stored) :
    alter s d op (p ++ q) v = alter s d (alter s d op q) p v := by
  induction p generalizing v with
  | nil => rfl
  | cons f p ih => simp only [List.cons_append,alter,ih]

def Focus.thenFocus {v w x : Stored} {p q : List String}
    (a : Focus v p w) (b : Focus w q x) : Focus v (p ++ q) x where
  put y := a.put (b.put y)
  back := by rw [b.back,a.back]
  outside := a.outside ++ b.outside
  ids y := by
    rw [List.append_assoc]
    exact (a.ids _).trans ((b.ids y).append_left _)
  alter_ok := by
    intro α s d op z y ok
    rw [alter_append]
    exact a.alter_ok s d _ (b.alter_ok s d op ok)

/-- A moved place has no outstanding debt. A whole place is readable,
and Copy never duplicates an identity. An opened record may contain
vacant fields as well as live ones. -/
inductive Readable (K : Logic Term SortOf) (D : Decls Term SortOf) :
    CTy Term SortOf → Content Term SortOf → Stored → Prop where
  | moved {T v} (empty : Stored.ids v = []) : Readable K D T .moved v
  | whole {T t v} (live : ∀ s d, Stored.whole s d v = .ok ())
      (plain : D.copy T → v.ids = [])
      (child : String → Stored)
      (focus : ∀ fs, D.fieldsOf T = some fs → ∀ f U, fs.lookup f = some U →
        Nonempty (Focus v [f] (child f)))
      (fields : ∀ fs, D.fieldsOf T = some fs → ∀ f U, fs.lookup f = some U →
        Readable K D (K.substTy (K.siblings t fs) U) (.whole (K.part t (.field f))) (child f)) :
      Readable K D T (.whole t) v
  | opened {T} {fs : List (String × CTy Term SortOf × Content Term SortOf)} {ob v}
      (child : String → Stored)
      (focus : ∀ f U c, fs.lookup f = some (U,c) → Nonempty (Focus v [f] (child f)))
      (fields : ∀ f U c, fs.lookup f = some (U,c) → Readable K D U c (child f)) :
      Readable K D T (.opened fs ob) v

def ReadsState (K : Logic Term SortOf) (D : Decls Term SortOf)
    (S : State Term SortOf) (m : Machine) : Prop :=
  m.frame.loans = [] ∧ ∀ x l, S.lookup x = some l →
    ∃ b v, m.frame.locals.lookup x = some b ∧ m.heap.lookup b = some v ∧
      Readable K D l.ty l.content v

def Resolved (S : State Term SortOf) (m : Machine) (rp : RPlace Term) (s : Slot) : Prop :=
  ∃ x l, S.lookup x = some l ∧ m.frame.locals.lookup x = some s.block ∧
    rp = ⟨.loc x,s.path.map RProj.field⟩

theorem resolvePlace {m : Machine} {q : Place KTm KTy}
    {K : Logic Term SortOf} {D : Decls Term SortOf} {S : State Term SortOf}
    {p : Place Term SortOf} {rp : RPlace Term} {T : CTy Term SortOf}
    {c : Content Term SortOf} (state : ReadsState K D S m)
    (ok : PlaceOk K D S p rp T c) (project : Input.place p = .ok q) (path : Path q) :
    ∃ s, Resolved S m rp s ∧ Runs m (slot q) s m ∧
      ∃ v, Nonempty (Located m s v) ∧ Readable K D T c v := by
  cases p <;> simp only [Input.place] at project
  case loc x =>
    change Except.ok (Place.loc x) = Except.ok q at project
    cases project
    obtain ⟨rfl,_,found⟩ := ok.loc_inv
    obtain ⟨b,v,addr,heap,read⟩ := state.2 _ _ found
    exact ⟨⟨b,[]⟩,⟨_,_,found,addr,rfl⟩,Runs.localSlot state.1 addr,
      v,⟨⟨v,heap,Focus.here v⟩⟩,read⟩
  case field parent f =>
    cases eq : Input.place parent with
    | error e => rw [eq] at project; contradiction
    | ok base =>
      rw [eq] at project
      change Except.ok (Place.field base f) = Except.ok q at project
      cases project
      obtain ⟨_,_,_,prev,rfl,field⟩ := ok.field_inv
      obtain ⟨s,⟨x,l,found,addr,rfl⟩,run,v,⟨loc⟩,read⟩ :=
        resolvePlace state prev eq (show Path base from path)
      refine ⟨{s with path := s.path ++ [f]},⟨x,l,found,addr,?_⟩,run.field f,?_⟩
      · simp [RPlace.push]
      suffices ∃ w, Nonempty (Focus v [f] w) ∧ Readable K D T c w by
        obtain ⟨w,⟨focus⟩,wread⟩ := this
        exact ⟨w,⟨⟨loc.root,loc.found,loc.focus.thenFocus focus⟩⟩,wread⟩
      rcases field with ⟨fs,ob,rfl,h⟩ | ⟨t,fs,U,rfl,decl,h,rfl,rfl⟩
      · cases read with
        | opened child focus fields => exact ⟨_,focus _ _ _ h,fields _ _ _ h⟩
      · cases read with
        | whole _ _ child focus fields => exact ⟨_,focus _ decl _ _ h,fields _ decl _ _ h⟩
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

variable {K : Logic Term SortOf} {D : Decls Term SortOf} {S S' : State Term SortOf}
  {p : Place Term SortOf} {T : CTy Term SortOf} {t : Term}

theorem ReadsState.copy (state : ReadsState K D S m) (unique : (m.heap.map Prod.fst).Nodup)
    (ok : OperandOk K D S (.copy p) T t S') (project : Input.place p = .ok q) (path : Path q) :
    S' = S ∧ ∃ v, Runs m (operand (.copy q)) v m ∧ Readable K D T (.whole t) v ∧ v.ids = [] := by
  obtain ⟨rfl,_,place,copy,_⟩ := ok.copy_inv
  obtain ⟨s,_,run,v,⟨loc⟩,read⟩ := resolvePlace state place project path
  refine ⟨rfl,v,?_,read,?_⟩
  · cases read with
    | whole live plain _ _ _ => exact loc.copy run unique (live s false) (plain copy)
  · cases read with
    | whole _ plain _ _ _ => exact plain copy

/-- The debt on a moved value leaves the heap exactly once, even if
the source was a field of a partly initialized enclosing record. -/
theorem ReadsState.move (state : ReadsState K D S m) (unique : (m.heap.map Prod.fst).Nodup)
    (ok : OperandOk K D S (.move p) T t S') (project : Input.place p = .ok q) (path : Path q) :
    ∃ n v, Runs m (operand (.move q)) v n ∧ Readable K D T (.whole t) v ∧
      (storedIds m.heap).Perm (storedIds n.heap ++ v.ids) := by
  cases ok with
  | move place _ _ _ _ _ _ =>
    obtain ⟨s,_,run,v,⟨loc⟩,read⟩ := resolvePlace state place project path
    refine ⟨loc.replace (.gone v.ids .moved),v,?_,read,?_⟩
    · cases read with
      | whole live _ _ _ _ => exact loc.move run state.1 (live s false)
    · obtain ⟨outside,before,after⟩ := loc.balance unique
      have rest := after (.gone v.ids .moved)
      simp only [Stored.ids,List.append_nil] at rest
      exact before.trans (rest.symm.append_right _)

end Reference.Straight
