import Reference.Validity.LibraryLink

/-! Build the library once, then link a list of uses without
extending the checked library. Compare results across modes with
the same component operations, including failing operations. -/
namespace Reference.Validity.LibraryProgram
open TupleCatalog LibraryBuild LibraryCode LibraryUse LibraryLink

variable {I X Y R S B E F : Type} (mode : Mode) (lib : Library (Template I X Y R))

-- spec: gen.std.tuple-impl gen.compile
def uses (qs : List Query) := qs.mapM fun q => link mode q lib

-- spec: gen.std.tuple-impl gen.compile
theorem linked_all (qs : List Query) (os : List (Output I X Y R)) :
    uses mode lib qs = .ok os ↔ Each (fun q => LibraryLink.Valid mode q lib) qs os :=
  traverse _ _ _ (fun q _ => linked mode q lib) os

-- spec: gen.std.tuple-impl gen.compile
def stage (qs : List Query) : Stage (Library (Template I X Y R)) (List (Output I X Y R)) Unit :=
  Stage.ofDecision (fun l => uses mode l qs)
    (fun l => Each (fun q => LibraryLink.Valid mode q l) qs)
    (fun l => linked_all mode l qs)

-- spec: gen.std.tuple-impl gen.compile
theorem unchanged (qs : List Query) (os : List (Output I X Y R))
    (yes : uses mode lib qs = .ok os) (o : Output I X Y R) (mem : o ∈ os) :
    o.library = lib ∧ ∃ q ∈ qs, link mode q lib = .ok o := by
  have all := (linked_all ..).mp yes
  clear yes
  induction all with
  | nil => contradiction
  | @cons q x qs xs h tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨h.1,q,.head _,(linked ..).mpr h⟩
    · obtain ⟨eq,k,inQs,ok⟩ := ih rest
      exact ⟨eq,k,.tail _ inQs,ok⟩

variable (ordinary : Stage (Key × B) (Template I X Y R) E)

-- spec: gen.std.tuple-impl gen.compile
def program (qs : List Query) := (LibraryBuild.stage ordinary).thenDo (stage mode qs)

-- spec: gen.std.tuple-impl gen.compile
theorem accepted (qs : List Query) (src : Source B) (os : List (Output I X Y R)) :
    (program mode ordinary qs).check src = .ok os ↔
      ∃ l, Each (Checked ordinary src) catalog l ∧
        Each (fun q => LibraryLink.Valid mode q l) qs os :=
  Stage.accepts ..

-- spec: gen.std.tuple-impl gen.compile
theorem independent (qs rs : List Query) (src : Source B) (os ts : List (Output I X Y R))
    (left : (program mode ordinary qs).check src = .ok os)
    (right : (program mode ordinary rs).check src = .ok ts)
    (x y : Output I X Y R) (hx : x ∈ os) (hy : y ∈ ts) :
    x.library = y.library ∧ (x.selected.request = y.selected.request → x = y) := by
  obtain ⟨a,ca,la⟩ := (accepted ..).mp left
  obtain ⟨b,cb,lb⟩ := (accepted ..).mp right
  have eq : a = b := (LibraryBuild.stage ordinary).unique ca cb
  subst b
  obtain ⟨ea,k,_,ok⟩ := unchanged _ _ _ _ ((linked_all ..).mpr la) _ hx
  obtain ⟨eb,j,_,ok'⟩ := unchanged _ _ _ _ ((linked_all ..).mpr lb) _ hy
  refine ⟨ea.trans eb.symm,fun same => ?_⟩
  have keys : k = j :=
    ((linked ..).mp ok).2.1.2.1.symm.trans (same.trans ((linked ..).mp ok').2.1.2.1)
  subst j
  exact Except.ok.inj (ok.symm.trans ok')

variable (invoke : Invoke X Y S F)

-- spec: gen.std.tuple-impl gen.compile
def observe (out : Output I X Y R) :=
  (out.library,out.selected,out.function.map fun f =>
    (f.key,f.request,f.interface,invokeAt invoke f))

-- spec: gen.std.tuple-impl gen.compile
theorem strategies (q : Query) :
    (observe invoke <$> link .specialized q lib) =
      (observe invoke <$> link .dictionary q lib) := by
  unfold link
  split
  · rfl
  · rename_i inst ok
    have meets : Meets inst.request := by
      obtain ⟨met,eq,_⟩ := (LibraryUse.selected ..).mp ok
      exact eq.symm ▸ met
    simp only [Functor.map,Except.map,observe,emit]
    cases bound inst.request.key with
    | inr => rfl
    | inl =>
      have result : invokeAt invoke (lower inst meets .specialized) =
          invokeAt invoke (lower inst meets .dictionary) :=
        funext fun i => funext fun s => same inst meets invoke i s
      simp only [Option.map_some,result]
      rfl

-- spec: gen.std.tuple-impl gen.compile
theorem possible (qs : List Query) (src : Source B) :
    (∃ os, (program mode ordinary qs).check src = .ok os) ↔
      (∀ k, Listed k → ∃ b c, src k = some b ∧ ordinary.valid (k,b) c) ∧
      (∀ q ∈ qs, Listed q.key ∧ Meets q) := by
  have allPairs {A D : Type} (rel : A → D → Prop) (as : List A) :
      (∃ ds, Each rel as ds) ↔ ∀ a ∈ as, ∃ d, rel a d := by
    induction as with
    | nil => exact iff_of_true ⟨[],.nil⟩ (by simp)
    | cons a as ih =>
      rw [List.forall_mem_cons,← ih]
      constructor
      · rintro ⟨ds,h⟩
        cases h with | cons p ps => exact ⟨⟨_,p⟩,_,ps⟩
      · rintro ⟨⟨d,p⟩,ds,ps⟩
        exact ⟨d :: ds,.cons p ps⟩
  have usesOk (l : Library (Template I X Y R))
      (check : Each (Checked ordinary src) catalog l) :
      (∃ os, Each (fun q => LibraryLink.Valid mode q l) qs os) ↔
        ∀ q ∈ qs, Listed q.key ∧ Meets q := by
    rw [allPairs]
    refine forall_congr' fun q => forall_congr' fun _ => ?_
    simp only [← linked]
    exact conditional mode q l ordinary src ((Stage.accepts ..).mpr check)
  constructor
  · rintro ⟨os,ok⟩
    obtain ⟨l,hs,links⟩ := (accepted ..).mp ok
    refine ⟨fun k hk => ?_,(usesOk l hs).mp ⟨os,links⟩⟩
    obtain ⟨d,_,b,hb,hd⟩ := (allPairs _ _).mp ⟨l,hs⟩ k ((listed k).mpr hk)
    exact ⟨b,d.2,hb,hd⟩
  · rintro ⟨bodies,needs⟩
    have good : ∀ k ∈ catalog, ∃ d, Checked ordinary src k d := by
      intro k hk
      obtain ⟨b,c,hb,hc⟩ := bodies k ((listed k).mp hk)
      exact ⟨(k,c),rfl,b,hb,hc⟩
    obtain ⟨l,hs⟩ := (allPairs _ _).mpr good
    obtain ⟨os,links⟩ := (usesOk l hs).mpr needs
    exact ⟨os,(accepted ..).mpr ⟨l,hs,links⟩⟩

end Reference.Validity.LibraryProgram
