import Reference.Validity.TupleCatalog

/-! All declaration bodies come from std and pass the same ordinary
checking stage. A program cannot request a new declaration or supply
the missing body of an existing one. -/
namespace Reference.Validity.LibraryBuild
open TupleCatalog

variable {B C E : Type} (ordinary : Stage (Key × B) C E)

-- spec: gen.std.tuple-impl
abbrev Source (B : Type) := Key → Option B

-- spec: gen.std.tuple-impl
abbrev Library (C : Type) := List (Key × C)

variable (src : Source B)

-- spec: gen.std.tuple-impl
def one (k : Key) : Except (Option E) (Key × C) :=
  match src k with
  | none => .error none
  | some b => Prod.mk k <$> (ordinary.check (k,b)).mapError some

-- spec: gen.std.tuple-impl
def Checked (k : Key) (entry : Key × C) :=
  entry.1 = k ∧ ∃ b, src k = some b ∧ ordinary.valid (k,b) entry.2

-- spec: gen.std.tuple-impl
theorem checked (k : Key) (entry : Key × C) :
    one ordinary src k = .ok entry ↔ Checked ordinary src k entry := by
  cases entry with | mk a c =>
    unfold one Checked
    cases src k with
    | none => simp
    | some b =>
      simp only [← Stage.accepts]
      cases h : ordinary.check (k,b) <;> simp [Functor.map,Except.mapError,Except.map,h,eq_comm]

-- spec: gen.std.tuple-impl
def compile := catalog.mapM (one ordinary src)

-- spec: gen.std.tuple-impl
theorem compiled (lib : Library C) :
    compile ordinary src = .ok lib ↔ Each (Checked ordinary src) catalog lib :=
  traverse _ _ _ (fun k _ => checked ordinary src k) lib

-- spec: gen.std.tuple-impl
def stage : Stage (Source B) (Library C) Unit :=
  Stage.ofDecision (compile ordinary) (fun s => Each (Checked ordinary s) catalog)
    (compiled ordinary)

-- spec: gen.std.tuple-impl
theorem keys {ks : List Key} {lib : Library C} (h : Each (Checked ordinary src) ks lib) :
    lib.map Prod.fst = ks := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a.1,ih]

-- spec: gen.std.tuple-impl
theorem every {ks : List Key} {lib : Library C} (h : Each (Checked ordinary src) ks lib)
    (k : Key) (c : C) :
    (k,c) ∈ lib ↔ k ∈ ks ∧ ∃ b, src k = some b ∧ ordinary.valid (k,b) c := by
  induction h with
  | nil => simp
  | @cons x y xs ys step _ ih =>
    rcases y with ⟨a,d⟩
    obtain ⟨rfl,b,eq,ok⟩ := step
    simp only [List.mem_cons,Prod.mk.injEq,ih,or_and_right]
    apply or_congr_left
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,b,eq,ok⟩
    · rintro ⟨rfl,b',eq',ok'⟩
      cases Option.some.inj (eq.symm.trans eq')
      exact ⟨rfl,ordinary.unique ok' ok⟩

variable {ordinary src}

-- spec: gen.std.tuple-impl
theorem inventory {lib : Library C} (ok : (stage (B := B) (E := E) ordinary).check src = .ok lib) :
    (lib.map Prod.fst).Nodup ∧ ∀ k, (∃ c, (k,c) ∈ lib) ↔ Listed k := by
  have eq := keys _ _ ((Stage.accepts ..).mp ok)
  refine ⟨eq.symm ▸ distinct,fun k => ?_⟩
  rw [← listed,← eq,List.mem_map]
  constructor
  · rintro ⟨c,h⟩; exact ⟨(k,c),h,rfl⟩
  · rintro ⟨⟨a,c⟩,h,rfl⟩; exact ⟨c,h⟩

-- spec: gen.std.tuple-impl
theorem unused (ordinary : Stage (Key × B) C E) (src : Source B) (k : Key) (member : Listed k)
    (bad : ∀ b, src k = some b → ∀ c, ¬ ordinary.valid (k,b) c) :
    (stage ordinary).check src = .error () := by
  cases h : (stage ordinary).check src with
  | error => rfl
  | ok lib =>
    obtain ⟨c,inLib⟩ := ((inventory h).2 k).mpr member
    obtain ⟨_,b,provided,valid⟩ := (every _ _ ((Stage.accepts ..).mp h) k c).mp inLib
    exact False.elim (bad b provided c valid)

end Reference.Validity.LibraryBuild
