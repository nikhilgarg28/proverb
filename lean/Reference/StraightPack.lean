import Reference.StraightOpen

/-! Packing preserves a live node's identity. Building a record from
vacant storage allocates a new identity exactly when it needs Drop. -/
namespace Reference.Straight
open Proverb.CoreSpec Kernel Owned Shared.Sample

variable {P : Program} {m n : Machine} {s : Slot} {v : Stored}
  {fs : List (String × Stored)} {name : String} {id : Option Identity}

theorem Located.peek (loc : Located m s v) (unique : (m.heap.map Prod.fst).Nodup)
    (live : v.available s false = .ok ()) : Runs m (Owned.peek s) v m := by
  have same : install m s.block loc.root = m := by
    simp [install,(splitEntry unique loc.found).1]
  have h := loc.focus.alter_ok s false
    (fun u => do u.available s false; return (u,u)) (a := v) (x := v) (by rw [live]; rfl)
  rw [loc.focus.back] at h
  have run := Runs.change (s := s) (op := alter s false
    (fun u => do u.available s false; return (u,u)) s.path) loc.found h
  rw [same] at run
  exact run

theorem Located.repack (loc : Located m s (.node name id none fs))
    (unique : (m.heap.map Prod.fst).Nodup) (live : wholeFields s false fs = .ok ()) :
    Runs m (packAt P s) () m := by
  unfold packAt
  apply (loc.peek unique rfl).bind
  simp only [Stored.whole,live,checked]
  rfl

private def getField (values : List (String × Stored)) (e : String × Ty) :
    Action (String × Stored) := do
  let some value := values.lookup e.1 | gap "missing field"
  return (e.1,value)

private theorem ordered {decl : List (String × Ty)} {values : List (String × Stored)}
    (names : decl.map Prod.fst = fs.map Prod.fst)
    (found : ∀ f u, (f,u) ∈ fs → values.lookup f = some u) :
    Runs m (decl.mapM (getField values)) fs m := by
  induction decl generalizing fs with
  | nil => cases fs <;> first | rfl | contradiction
  | cons e decl ih =>
    obtain ⟨f,t⟩ := e
    cases fs with
    | nil => contradiction
    | cons first fs =>
      obtain ⟨g,u⟩ := first
      simp only [List.map_cons,List.cons.injEq] at names
      obtain ⟨rfl,tail⟩ := names
      have one : Runs m (getField values (f,t)) (f,u) m := by
        simp [getField,found f u List.mem_cons_self]; rfl
      rw [List.mapM_cons]
      apply one.bind
      exact (ih tail (fun k x h => found k x (List.mem_cons_of_mem _ h))).bind (by rfl)

def newId (m : Machine) (drop : Bool) : Option Identity :=
  if drop then some ⟨m.nextId,.drop⟩ else none

def issued (m : Machine) (drop : Bool) : Machine :=
  if drop then {m with nextId := m.nextId + 1} else m

theorem constructRecord {d : StructDecl}
    (decl : P.structs.find? (·.name == name) = some d) (ordinary : d.linear = false)
    (names : d.fields.map Prod.fst = fs.map Prod.fst) (unique : (fs.map Prod.fst).Nodup) :
    Runs m (construct P (.named name [] [] []) none fs)
      (.node name (newId m d.drop.isSome) none fs) (issued m d.drop.isSome) := by
  unfold construct
  simp only [decl]
  have order := ordered (m := m) (values := fs) names (fun _ _ h => byName unique h)
  apply order.bind
  apply (show Runs m (pure (d.linear,d.drop,fs)) (d.linear,d.drop,fs) m from rfl).bind
  simp only [ordinary,Bool.false_eq_true,↓reduceIte]
  cases h : d.drop.isSome <;> rfl

theorem Located.packRecord {d : StructDecl}
    (loc : Located m s (.building (.named name [] [] []) fs))
    (unique : (m.heap.map Prod.fst).Nodup) (live : wholeFields s false fs = .ok ())
    (decl : P.structs.find? (·.name == name) = some d) (ordinary : d.linear = false)
    (names : d.fields.map Prod.fst = fs.map Prod.fst) (distinct : (fs.map Prod.fst).Nodup) :
    Runs m (packAt P s) () (install (issued m d.drop.isSome) s.block
      (loc.focus.put (.node name (newId m d.drop.isSome) none fs))) := by
  unfold packAt
  apply (loc.peek unique rfl).bind
  simp only [live,checked]
  apply (show Runs m (pure ()) () m from rfl).bind
  apply (constructRecord decl ordinary names distinct).bind
  have found : (issued m d.drop.isSome).heap.lookup s.block = some loc.root := by
    cases d.drop.isSome <;> exact loc.found
  exact Runs.change (s := s) (op := alter s false (fun _ =>
    .ok ((),Stored.node name (newId m d.drop.isSome) none fs)) s.path) found
    (loc.focus.alter_ok s false _ (a := ()) (x := .node name (newId m d.drop.isSome) none fs) rfl)

variable {K : Logic Term SortOf} {D : Decls Term SortOf} {S : State Term SortOf}

theorem Related.issue (r : Related K D S m) (drop : Bool) :
    Related K D S (issued m drop) (newId m drop).toList := by
  cases drop with
  | false => exact r
  | true =>
    refine ⟨r.loans,r.opened,r.payloads,r.unique,r.fresh,?_,r.names,r.localOk,r.back,r.own⟩
    have h := r.account
    simp only [Accounted,List.append_nil] at h
    simp only [Accounted,issued,newId,↓reduceIte,Option.toList_some,List.map_append,
      List.map_cons,List.map_nil,List.range_succ,List.append_assoc]
    have next := h.append_right [m.nextId]
    rw [List.append_assoc] at next
    exact (List.Perm.append_left _ List.perm_append_comm).trans next

theorem packStep {k q proofs} (pc : m.pc = .exec (.pack q proofs k))
    (address : Runs m (slot q) s m) (pack : Runs m (packAt P s) () n)
    (closed : n.frame.opened = []) : Step P m {n with pc := .exec k} := by
  apply execStep (n := n) pc
  rw [exec]
  apply address.bind
  apply pack.bind
  have same : {n with frame := {n.frame with opened := n.frame.opened.erase s}} = n := by
    simp [closed]
    rw [← closed]
  apply (show Runs n (modify (fun m : Machine =>
    {m with frame := {m.frame with opened := m.frame.opened.erase s}})) () n from ?_).bind
  · rfl
  · conv => rhs; rw [← same]
    rfl

private theorem focusedChild {parent : Parent} {f : String}
    (loc : Focus (parent.wrap fs) [f] v) : fs.lookup f = some v := by
  have h := loc.alter_ok ⟨0,[]⟩ false (fun u => .ok (u,u)) (a := v) (x := v) rfl
  rw [loc.back] at h
  cases e : fs.lookup f with
  | none => cases parent <;> simp [Parent.wrap,alter,Stored.available,e] at h <;> contradiction
  | some u =>
    cases parent <;> simp [Parent.wrap,alter,Stored.available,e,bind,Except.bind,pure,Except.pure] at h
    all_goals rw [h.1]

private theorem allLive (s : Slot) (d : Bool)
    (live : ∀ f u, (f,u) ∈ fs → ∀ s d, Stored.whole s d u = .ok ()) :
    wholeFields s d fs = .ok () := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    obtain ⟨f,u⟩ := e
    rw [wholeFields,live _ _ List.mem_cons_self]
    exact ih (fun _ _ h => live _ _ (List.mem_cons_of_mem _ h))

/-- Link the pack rule's list of whole terms to the machine's recursive
check, for both live nodes and partially constructed records. -/
theorem Readable.packFields {parent : Parent} {T cs ob ts}
    (read : Readable K D T (.opened cs ob) (parent.wrap fs))
    (names : cs.map Prod.fst = fs.map Prod.fst) (unique : (fs.map Prod.fst).Nodup)
    (terms : Forall₂ (fun (c : String × CTy Term SortOf × Content Term SortOf) t =>
      c.2.2 = .whole t) cs ts) (s : Slot) (d : Bool) : wholeFields s d fs = .ok () := by
  have whole : ∀ c ∈ cs, ∃ t, c.2.2 = .whole t := by
    clear read names
    induction terms with
    | nil => simp
    | cons h _ ih =>
      intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,h⟩
      exact ih c mem
  apply allLive
  intro f u mem
  have present : f ∈ cs.map Prod.fst := names.symm ▸ List.mem_map_of_mem (f := Prod.fst) mem
  obtain ⟨⟨g,U,c⟩,entry,eq⟩ := List.mem_map.mp present
  change g = f at eq
  subst g
  obtain ⟨t,full⟩ := whole _ entry
  change c = .whole t at full
  subst c
  have found := byName (names.symm ▸ unique) entry
  cases read with
  | opened child focus fields =>
    obtain ⟨loc⟩ := focus _ _ _ found
    have same := focusedChild loc
    rw [byName unique mem] at same
    cases same
    cases fields _ _ _ found with
    | whole live _ _ _ _ => exact live


private theorem storedLocal {b : Nat} {x l} (r : Related K D S m)
    (found : S.lookup x = some l) (addr : m.frame.locals.lookup x = some b)
    (heap : m.heap.lookup b = some v) : Contents K D l.ty l.content v := by
  obtain ⟨_,_,_,a,_,_,h,c⟩ := r.localOk _ _ (member found)
  rw [addr] at a; cases a
  rw [heap] at h; cases h
  exact c

abbrev OpenFields := List (String × CTy Term SortOf × Content Term SortOf)

def AllWhole (cs : OpenFields) (ts : List Term) :=
  Forall₂ (fun (c : String × CTy Term SortOf × Content Term SortOf) t => c.2.2 = .whole t) cs ts

theorem Related.packRecord {x b k proofs} {S' : State Term SortOf}
    {l : Local Term SortOf} {t : Term} {d : StructDecl} (r : Related K D S m)
    (pc : m.pc = .exec (.pack (.loc x) proofs k))
    (found : S.lookup x = some l) (addr : m.frame.locals.lookup x = some b)
    (heap : m.heap.lookup b = some (.building (.named name [] [] []) fs))
    {cs : OpenFields} {ob ts} (opened : l.content = .opened cs ob)
    (aligned : cs.map Prod.fst = fs.map Prod.fst) (terms : AllWhole cs ts)
    (decl : P.structs.find? (·.name == name) = some d) (ordinary : d.linear = false)
    (names : d.fields.map Prod.fst = fs.map Prod.fst) (distinct : (fs.map Prod.fst).Nodup)
    (new : Contents K D l.ty (.whole t) (.node name (newId m d.drop.isSome) none fs))
    (write : Writes K D S ⟨.loc x,[]⟩ (.whole t) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
  obtain ⟨y,u,c,eq,orig,repl,rfl⟩ := here
  cases eq
  rw [found] at orig; cases orig
  have same : c = .whole t := by
    generalize l.content = content at repl
    change Replace K D l.ty content [] (.whole t) c at repl
    cases repl; rfl
  subst c
  let v := Stored.building (.named name [] [] []) fs
  let loc : Located m ⟨b,[]⟩ v := ⟨_,heap,Focus.here _⟩
  have read := (storedLocal r found addr heap).read
  rw [opened] at read
  have live := Readable.packFields (parent := .building (.named name [] [] [])) read
    aligned distinct terms ⟨b,[]⟩ false
  have run := loc.packRecord r.unique live decl ordinary names distinct
  have mid := r.issue d.drop.isSome
  have prev : (issued m d.drop.isSome).heap = m.heap ∧
      (issued m d.drop.isSome).frame = m.frame ∧ (issued m d.drop.isSome).trace = m.trace := by
    cases d.drop.isSome <;> exact ⟨rfl,rfl,rfl⟩
  let loc' : Located (issued m d.drop.isSome) ⟨b,[]⟩ v :=
    ⟨_,by rw [prev.1]; exact heap,Focus.here _⟩
  have acc := mid.transfer (w := .node name (newId m d.drop.isSome) none fs) (rest := []) loc'
    (by rw [List.append_nil]; exact List.perm_append_comm)
  have next := mid.installRoot found (by rw [prev.2.1]; exact addr) new acc ⟨.loc x,[]⟩
  refine ⟨_,packStep pc (Runs.localSlot r.loans addr) run next.opened,rfl,?_,prev.2.2⟩
  cases next; constructor <;> assumption

theorem Related.repack {x b k proofs} {S' : State Term SortOf}
    {l : Local Term SortOf} {t : Term} (r : Related K D S m)
    (pc : m.pc = .exec (.pack (.loc x) proofs k))
    (found : S.lookup x = some l) (addr : m.frame.locals.lookup x = some b)
    (heap : m.heap.lookup b = some (.node name id none fs))
    {cs : OpenFields} {ob ts} (opened : l.content = .opened cs ob)
    (aligned : cs.map Prod.fst = fs.map Prod.fst) (terms : AllWhole cs ts)
    (distinct : (fs.map Prod.fst).Nodup)
    (new : Contents K D l.ty (.whole t) (.node name id none fs))
    (write : Writes K D S ⟨.loc x,[]⟩ (.whole t) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
  obtain ⟨y,u,c,eq,orig,repl,rfl⟩ := here
  cases eq
  rw [found] at orig; cases orig
  have same : c = .whole t := by
    generalize l.content = content at repl
    change Replace K D l.ty content [] (.whole t) c at repl
    cases repl; rfl
  subst c
  let loc : Located m ⟨b,[]⟩ (.node name id none fs) := ⟨_,heap,Focus.here _⟩
  have read := (storedLocal r found addr heap).read
  rw [opened] at read
  have live := Readable.packFields (parent := .record name id) read aligned distinct terms ⟨b,[]⟩ false
  have back : install m b (.node name id none fs) = m := by
    simp [install,(splitEntry r.unique heap).1]
  have next := r.installRoot found addr new (rest := []) (by rw [back]; exact r.account) ⟨.loc x,[]⟩
  rw [back] at next
  refine ⟨_,packStep pc (Runs.localSlot r.loans addr) (loc.repack r.unique live) r.opened,rfl,?_,rfl⟩
  cases next; constructor <;> assumption

theorem Contents.unit {t : Term} (decl : D.fieldsOf (.tuple [] []) = some []) :
    Contents K D (.tuple [] []) (.whole t) (anonymous []) := by
  refine ⟨.whole (fun _ _ => rfl) (fun _ => rfl) (fun _ => .empty) ?_ ?_,
    trivial,(fun _ => rfl),?_⟩
  · intro fs h f U found
    rw [decl] at h; cases h; contradiction
  · intro fs h f U found
    rw [decl] at h; cases h; contradiction
  · intro _ _ _ _
    exact ⟨⟨"",none,[],rfl⟩,fun _ => rfl⟩

theorem Related.assignUnit {x k t} {S' : State Term SortOf} {a : Access}
    (r : Related K D S m) (pc : m.pc = .exec (.assign (.loc x) (.use (.const .unit)) k))
    (found : S.lookup x = some {ty := .tuple [] [],access := a,content := .moved})
    (decl : D.fieldsOf (.tuple [] []) = some [])
    (write : Writes K D S ⟨.loc x,[]⟩ (.whole t) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  have run : Runs m (operand (.const .unit)) (anonymous []) m := by rw [Owned.operand]; rfl
  exact r.assignUse pc run rfl rfl r found rfl (Contents.unit decl) write

theorem Related.packUnit {x b k proofs t} {S' : State Term SortOf} {a : Access} {ob}
    (r : Related K D S m) (pc : m.pc = .exec (.pack (.loc x) proofs k))
    (found : S.lookup x = some {ty := .tuple [] [],access := a,content := .opened [] ob})
    (addr : m.frame.locals.lookup x = some b)
    (heap : m.heap.lookup b = some (.building (.tuple [] []) []))
    (decl : D.fieldsOf (.tuple [] []) = some [])
    (write : Writes K D S ⟨.loc x,[]⟩ (.whole t) S') :
    ∃ n, Step P m n ∧ n.pc = .exec k ∧ Related K D S' n ∧ n.trace = m.trace := by
  have here := write.here (by simp [State.payloadUnder,r.payloads]) (by simp)
  obtain ⟨_,_,_,eq,orig,repl,rfl⟩ := here
  cases eq
  rw [found] at orig; cases orig; cases repl
  let loc : Located m ⟨b,[]⟩ (.building (.tuple [] []) []) := ⟨_,heap,Focus.here _⟩
  have run : Runs m (packAt P ⟨b,[]⟩) () (install m b (anonymous [])) := by
    unfold packAt
    apply (loc.peek r.unique rfl).bind
    apply (show Runs m (checked (wholeFields ⟨b,[]⟩ false [])) () m from rfl).bind
    apply (show Runs m (pure (anonymous [])) (anonymous []) m from rfl).bind
    exact Runs.change (s := ⟨b,[]⟩) (op := alter ⟨b,[]⟩ false (fun _ => .ok ((),anonymous [])) []) heap rfl
  have acc := r.transfer (w := anonymous []) (rest := []) loc (.refl _)
  have next := r.installRoot found addr (Contents.unit (t := t) decl) acc ⟨.loc x,[]⟩
  refine ⟨_,packStep pc (Runs.localSlot r.loans addr) run next.opened,rfl,?_,rfl⟩
  cases next; constructor <;> assumption

end Reference.Straight
