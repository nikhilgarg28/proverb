import Reference.StraightHeap
import Reference.FinishLogic

/-! Ownership depends on the record layout and the shape of the
initialized fields. Two different logical values may have the same
shape, including at a join. -/
namespace Reference.Straight
open Proverb.CoreSpec Owned Shared.Sample

inductive Shape where
  | moved
  | whole
  | opened (children : List (String × Shape))
  | unsupported

def eraseContent : Content Term SortOf → Shape
  | .moved => .moved
  | .whole _ => .whole
  | .opened fs false => .opened (fs.attach.map fun (e : {x // x ∈ fs}) =>
      have smaller : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have lt : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨_,_,_⟩,_⟩; simp; omega
        omega
      (e.1.1,eraseContent e.1.2.2))
  | _ => .unsupported
termination_by c => sizeOf c

/-- Each represented field type is independent of its siblings' terms. -/
theorem fieldType (w : Shared.World) (t : Term) (fs : List (String × CTy Term SortOf))
    (u : Shared.Ty) : (logicFor w).substTy ((logicFor w).siblings t fs) u.core = u.core :=
  (worldLogicLaws w).subst_represented _ _

abbrev Layout := List (String × Shared.Ty)
abbrev Shapes := List (String × Shape)
abbrev Values := List (String × Stored)

def full (ds : Layout) : Shapes := ds.map fun e => (e.1,.whole)

/-- This world has no linear declarations. A Drop record gets its
identity on construction, and retains it on opening a live node. -/
inductive ProductOf (rs : Records) : Shared.Ty → Layout → String → Option Identity → Prop where
  | unit : ProductOf rs .unit [] "" none
  | record {n d id} : rs.lookup n = some d →
      (if d.drop then ∃ i, id = some ⟨i,.drop⟩ else id = none) →
      ProductOf rs (.record n) d.fields n id

inductive Container (rs : Records) (t : Shared.Ty) (ds : Layout) : Parent → Prop where
  | live {n id} : ProductOf rs t ds n id → Container rs t ds (.record n id)
  | building {n id} : ProductOf rs t ds n id → Container rs t ds (.building t.core)

mutual
  inductive Fits (rs : Records) : Shared.Ty → Shape → Stored → Prop where
    | empty {t} : Fits rs t .moved .empty
    | gone {t ids how} : Fits rs t .moved (.gone ids how)
    | bool {b} : Fits rs .bool .whole (.scalar (.bool b))
    | int {w s z i} : Fits rs (.int w s z) .whole (.scalar (.int i))
    | node {t ds n id vs} : ProductOf rs t ds n id → Children rs ds (full ds) vs →
        Fits rs t .whole (.node n id none vs)
    | opened {t ds p cs vs} : Container rs t ds p → Children rs ds cs vs →
        Fits rs t (.opened cs) (p.wrap vs)
  inductive Children (rs : Records) : Layout → Shapes → Values → Prop where
    | nil : Children rs [] [] []
    | cons {f t c v ds cs vs} : f ∉ vs.map Prod.fst → Fits rs t c v → Children rs ds cs vs →
        Children rs ((f,t)::ds) ((f,c)::cs) ((f,v)::vs)
end

variable {rs : Records} {ds : Layout} {cs : Shapes} {vs : Values}

theorem Children.names (h : Children rs ds cs vs) :
    cs.map Prod.fst = vs.map Prod.fst ∧ (vs.map Prod.fst).Nodup := by
  induction vs generalizing ds cs with
  | nil => cases h; exact ⟨rfl,.nil⟩
  | cons e vs ih =>
    cases h with
    | cons fresh _ more =>
      obtain ⟨same,unique⟩ := ih more
      exact ⟨by simp [same],List.nodup_cons.mpr ⟨fresh,unique⟩⟩

theorem Children.select (h : Children rs ds cs vs) {f : String} {c : Shape}
    (atField : cs.lookup f = some c) :
    ∃ t v, ds.lookup f = some t ∧ vs.lookup f = some v ∧ Fits rs t c v ∧
      ∀ d w, Fits rs t d w → Children rs ds (updateEntry cs f d) (updateEntry vs f w) := by
  induction vs generalizing ds cs with
  | nil => cases h; contradiction
  | cons e vs ih =>
    cases h with
    | @cons g t a v ds cs vs fresh one more =>
      by_cases eq : f = g
      · subst g
        simp at atField
        subst a
        refine ⟨t,v,by simp,by simp,one,fun d w good => ?_⟩
        have noShape : f ∉ cs.map Prod.fst := more.names.1 ▸ fresh
        have sc := unchanged cs f d noShape
        have sv := unchanged vs f w fresh
        simp [updateEntry] at sc sv ⊢
        rw [sc,sv]
        exact .cons fresh good more
      · have ne := beq_eq_false_iff_ne.mpr eq
        simp [List.lookup,ne] at atField
        obtain ⟨u,x,ty,addr,fit,put⟩ := ih more atField
        refine ⟨u,x,by simp [List.lookup,ne,ty],by simp [List.lookup,ne,addr],fit,fun d w good => ?_⟩
        simp [updateEntry,Ne.symm eq]
        exact .cons (by simpa [updateEntry,Function.comp_def] using fresh) one (by simpa [updateEntry] using put d w good)

abbrev CoreFields := List (String × CTy Term SortOf × Content Term SortOf)

def shapes (fs : CoreFields) : Shapes := fs.map fun e => (e.1,eraseContent e.2.2)

theorem eraseOpened (fs : CoreFields) :
    eraseContent (.opened fs false) = .opened (shapes fs) := by
  rw [eraseContent]
  exact congrArg Shape.opened (List.attach_map_val (f := fun e : String × CTy Term SortOf × Content Term SortOf => (e.1,eraseContent e.2.2)))

theorem lookupMapped {α β} (g : α → β) (xs : List (String × α)) (f : String) :
    (xs.map fun e => (e.1,g e.2)).lookup f = (xs.lookup f).map g := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e; simp only [List.map_cons,List.lookup]; split <;> simp [ih]

inductive ReplaceShape : Shape → List String → Shape → Shape → Prop where
  | here {a b} : ReplaceShape a [] b b
  | field {cs : Shapes} {f a p b d} : cs.lookup f = some a → ReplaceShape a p b d →
      ReplaceShape (.opened cs) (f::p) b (.opened (updateEntry cs f d))
  | bad {p b d} : ReplaceShape .unsupported p b d
  | part {f p} : ReplaceShape .whole (f::p) .whole .whole

variable {K : Logic Term SortOf} {D : Decls Term SortOf}

theorem eraseReplace {T a p b d} (h : Replace K D T a (List.map RProj.field p) b d) :
    ReplaceShape (eraseContent a) p (eraseContent b) (eraseContent d) := by
  induction p generalizing T a d with
  | nil => cases h; exact .here
  | cons f p ih =>
    cases h with
    | part => simp only [eraseContent]; exact .part
    | opened found rest =>
      rename_i fs ob U c c1
      cases ob
      · rw [eraseOpened,eraseOpened]
        have atField : (shapes fs).lookup f = some (eraseContent c) := by
          rw [shapes,lookupMapped (fun (x : CTy Term SortOf × Content Term SortOf) => eraseContent x.2) fs f,found]; rfl
        have eq : shapes (fs.map fun e => if e.1 = f then (f,U,c1) else e) =
            updateEntry (shapes fs) f (eraseContent c1) := by
          simp only [shapes,List.map_map,updateEntry]
          apply List.map_congr_left
          intro e _
          by_cases same : e.1 = f <;> simp [same]
        rw [eq]
        exact .field atField (ih rest)
      · simp only [eraseContent]; exact .bad

variable {w : Shared.World}
local notation "Decl" => Shared.declarations K w

theorem ProductOf.fields {t ds n id} (h : ProductOf w.records t ds n id) :
    (Decl).fieldsOf t.core = some (ds.map fun e => (e.1,e.2.core)) := by
  cases h with
  | unit => rfl
  | record found _ => simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core,found]

theorem Container.fields {t ds parent} (h : Container w.records t ds parent) :
    (Decl).fieldsOf t.core = some (ds.map fun e => (e.1,e.2.core)) := by
  cases h with
  | live layout | building layout => exact layout.fields

theorem updateFull (ds : Layout) (f : String) : updateEntry (full ds) f .whole = full ds := by
  simp [full,updateEntry,Function.comp_def]

def Shape.atPath : Shape → List String → Option Shape
  | a, [] => some a
  | .whole, _::_ => some .whole
  | .opened cs, f::p => (cs.lookup f).bind (·.atPath p)
  | _, _::_ => none

/-- A Core write at arbitrary depth changes exactly the selected subtree.
A write through a whole record must itself supply a whole value. -/
theorem Fits.replace {t a p b d v T} (old : Fits w.records t a v)
    (path : ReplaceShape a p b d) (typed : tyAt Decl t.core (p.map RProj.field) = some T) :
    ∃ u c x, T = u.core ∧ a.atPath p = some c ∧ Fits w.records u c x ∧ ∃ loc : Focus v p x,
      ∀ y, Fits w.records u b y → Fits w.records t d (loc.put y) := by
  induction p generalizing t a v d with
  | nil =>
    cases path with
    | bad => cases old
    | here => exact ⟨_,_,_,(Option.some.inj typed).symm,rfl,old,Focus.here _,fun _ good => good⟩
  | cons f p ih =>
    simp only [List.map_cons,tyAt,bind,Option.bind_eq_some_iff] at typed
    obtain ⟨fs,decl,U,found,tail⟩ := typed
    cases path with
    | bad => cases old
    | field atField rest =>
      cases old with
      | @opened ty ds parent cs vs layout kids =>
        obtain ⟨u,x,tyEq,addr,fit,put⟩ := kids.select atField
        rw [layout.fields] at decl
        cases decl
        rw [lookupMapped (fun t : Shared.Ty => t.core) ds f,tyEq] at found
        cases found
        obtain ⟨u,c,x,eq,pos,selected,focus,fill⟩ := ih fit rest tail
        obtain ⟨outer,back⟩ := Focus.extend parent kids.names.2 addr focus
        refine ⟨u,c,x,eq,by simp [Shape.atPath,atField,pos],selected,outer,fun y good => ?_⟩
        rw [back]
        exact .opened layout (put _ _ (fill y good))
    | part =>
      cases old with
      | bool | int => contradiction
      | @node ty ds n id vs layout kids =>
        rw [layout.fields] at decl
        cases decl
        rw [lookupMapped (fun t : Shared.Ty => t.core) ds f] at found
        obtain ⟨u,tyEq,rfl⟩ := Option.map_eq_some_iff.mp found
        have atField : (full ds).lookup f = some .whole := by
          rw [full,lookupMapped (fun _ : Shared.Ty => Shape.whole) ds f,tyEq]; rfl
        obtain ⟨u',x,same,addr,fit,put⟩ := kids.select atField
        rw [tyEq] at same
        cases same
        have rest : ReplaceShape .whole p .whole .whole := by
          cases p; exact .here; exact .part
        obtain ⟨u,c,x,eq,pos,selected,focus,fill⟩ := ih fit rest tail
        obtain ⟨outer,back⟩ := Focus.extend (.record n id) kids.names.2 addr focus
        refine ⟨u,c,x,eq,by cases p <;> exact pos,selected,outer,fun y good => ?_⟩
        rw [back]
        exact .node layout (by simpa only [updateFull] using put _ _ (fill y good))

mutual
  theorem Fits.live {rs : Records} {t : Shared.Ty} {v : Stored} (fit : Fits rs t .whole v) (s : Slot) (d : Bool) :
      v.whole s d = .ok () := by
    cases fit with
    | bool | int => rfl
    | node _ kids => exact Children.live kids s d
  termination_by sizeOf v
  decreasing_by subst v; simp

  theorem Children.live {rs : Records} {ds : Layout} {vs : Values} (kids : Children rs ds (full ds) vs) (s : Slot) (d : Bool) :
      wholeFields s d vs = .ok () := by
    cases ds with
    | nil => cases kids; rfl
    | cons e ds =>
      obtain ⟨f,t⟩ := e
      change Children rs ((f,t)::ds) ((f,.whole)::full ds) vs at kids
      cases kids with
      | cons _ first tail =>
        rw [wholeFields,Fits.live first]
        exact Children.live tail s d
  termination_by sizeOf vs
  decreasing_by all_goals subst vs; simp <;> omega
end

/-- A moved-out destination can be filled without a runtime fault.
The block still owns all its siblings and gains exactly the new identities. -/
theorem Fits.write {t : Shared.Ty} {a b d p T v} {m : Machine} {block : Nat}
    (old : Fits w.records t (eraseContent a) v)
    (replace : Replace K Decl t.core a (List.map RProj.field p) b d)
    (typed : tyAt Decl t.core (p.map RProj.field) = some T)
    (vacant : (eraseContent a).atPath p = some .moved)
    (found : m.heap.lookup block = some v) (noLoans : m.frame.loans = [])
    (unique : (m.heap.map Prod.fst).Nodup) :
    ∃ u, T = u.core ∧ ∀ y, Fits w.records u (eraseContent b) y →
      ∃ z, Fits w.records t (eraseContent d) z ∧
        Runs m (Owned.write ⟨block,p⟩ y) () (install m block z) ∧
        (storedIds (install m block z).heap).Perm (storedIds m.heap ++ y.ids) := by
  obtain ⟨u,c,x,eq,pos,fit,focus,fill⟩ := old.replace (eraseReplace replace) typed
  rw [vacant] at pos
  cases pos
  have empty : x.ids = [] := by cases fit <;> rfl
  let loc : Located m ⟨block,p⟩ x := ⟨v,found,focus⟩
  refine ⟨u,eq,fun y good => ⟨_,fill y good,loc.write y noLoans empty,?_⟩⟩
  obtain ⟨outside,before,after⟩ := loc.balance unique
  rw [empty,List.append_nil] at before
  exact (after y).trans (before.symm.append_right _)

/-- The Core pack premises alone recover the full shape. Field order
and uniqueness come from Children, with no extra alignment premise. -/
theorem Children.pack {fs : CoreFields} {ts : List Term}
    (kids : Children rs ds (shapes fs) vs)
    (terms : Forall₂ (fun (e : String × CTy Term SortOf × Content Term SortOf) t =>
      e.2.2 = .whole t) fs ts) : Children rs ds (full ds) vs := by
  induction terms generalizing ds vs with
  | nil => cases kids; exact .nil
  | cons eq _ ih =>
    simp only [shapes,List.map_cons,eq,eraseContent] at kids
    cases kids with
    | cons fresh child rest => exact .cons fresh child (ih rest)

end Reference.Straight
