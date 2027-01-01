import Reference.StraightSafety
import Proverb.CoreSpec.Lemmas

/-! Typed field paths in this slice never select a Merged side. -/
namespace Reference.Straight
open Proverb.CoreSpec Shared.Sample

private theorem lookupMem {xs : List (String × α)} {x a} (h : xs.lookup x = some a) :
    (x,a) ∈ xs := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

theorem RecordsOk.field {rs : Records} (ok : RecordsOk rs) {n d f u}
    (decl : (n,d) ∈ rs) (field : (f,u) ∈ d.fields) : otherSide f = none ∧ DataTy rs u := by
  induction rs with
  | nil => contradiction
  | cons head rs ih =>
    obtain ⟨name,r⟩ := head
    obtain ⟨prev,_,_,_,_,fields⟩ := ok
    have h : otherSide f = none ∧ DataTy rs u := by
      rcases List.mem_cons.mp decl with eq | mem
      · cases eq
        exact fields _ field
      · exact ih prev mem
    refine ⟨h.1,?_⟩
    have small := h.2
    cases u <;> simp [DataTy] at small ⊢ <;> exact Or.inr small

variable {w : Shared.World} {K : Logic Term SortOf}
local notation "D" => Shared.declarations K w

theorem RecordsOk.child (ok : RecordsOk w.records) {t : Shared.Ty} {fs f U}
    (data : DataTy w.records t) (decl : (Shared.declarations K w).fieldsOf t.core = some fs)
    (field : List.lookup f fs = some U) :
    otherSide f = none ∧ ∃ u, DataTy w.records u ∧ U = u.core := by
  cases t <;> simp only [DataTy] at data <;> try contradiction
  case record x =>
    cases found : w.records.lookup x with
    | none => simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core,found] at decl
    | some d =>
      simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core,found] at decl
      subst fs
      obtain ⟨⟨g,u⟩,mem,eq⟩ := List.mem_map.mp (lookupMem field)
      cases eq
      obtain ⟨side,ty⟩ := ok.field (lookupMem found) mem
      exact ⟨side,u,ty,rfl⟩
  all_goals
    simp [Decls.fieldsOf,Shared.declarations,Shared.World.fields,Shared.Ty.core] at decl
    subst fs
    contradiction

/-- A resolved Path is a list of field projections (resolvePlace).
The type lookup rules out arbitrary strings that are not fields. -/
theorem RecordsOk.twins (ok : RecordsOk w.records) {t : Shared.Ty} {path : List String} {U}
    (data : DataTy w.records t)
    (typed : tyAt D t.core (path.map RProj.field) = some U) (root : CTy Term SortOf) (before : List (RProj Term)) :
    Proverb.CoreSpec.twins D root before (path.map RProj.field) = some [] := by
  induction path generalizing before t with
  | nil => rfl
  | cons f path ih =>
    simp only [List.map_cons,tyAt,bind,Option.bind_eq_some_iff] at typed
    obtain ⟨fs,decl,V,found,tail⟩ := typed
    obtain ⟨side,u,sub,rfl⟩ := ok.child data decl found
    have rest := ih sub tail (before ++ [.field f])
    simp [Proverb.CoreSpec.twins,rest,side]

theorem RecordsOk.writeHere (ok : RecordsOk w.records) {t : Shared.Ty}
    {path : List String} {U S S' x c}
    (data : DataTy w.records t) (typed : tyAt D t.core (path.map RProj.field) = some U)
    (plain : State.payloadUnder S ⟨.loc x,path.map RProj.field⟩ = none)
    (write : Writes K D S ⟨.loc x,path.map RProj.field⟩ c S') :
    WritesHere K D S ⟨.loc x,path.map RProj.field⟩ c S' := by
  obtain ⟨S1,y,l,qs,_,_,hq,hw,hu⟩ := write
  change Proverb.CoreSpec.twins D l.ty [] (path.map RProj.field) = some qs at hq
  rw [ok.twins data typed] at hq
  cases hq
  cases hu
  simpa only [plain] using hw

end Reference.Straight
