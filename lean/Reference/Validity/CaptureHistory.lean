import Reference.Validity.CaptureAnchor

/-! Project a live closure onto the identities read by its types and
facts. Outer updates may replace the source of an owned copy. A
shared loan excludes outer writes to its home. Inside, only writable
slots can change. These conditions are the stability part of ordinary
place access, not sufficient authority to make a write. -/
namespace Reference.Validity.CaptureHistory
open CaptureAnchor VersionPath VersionRead
open CaptureResolution (Binding)

-- spec: fn.capture.about fn.capture.fact
abbrev View := Place → Place × Nat

-- spec: fn.capture.about fn.capture.fact
def initial (bs : List Binding) (v : Versions) : View := fun p =>
  let owner := (bs[p.home]?.bind stable).getD p.home
  let origin : Place := ⟨owner,p.path⟩
  (origin,v origin)

-- spec: fn.capture.about fn.capture.fact
def Mutable : Binding → Prop
  | .mutable _ | .value .write _ | .byType .write _ => True
  | _ => False

-- spec: fn.capture.about fn.capture.fact
inductive Step (bs : List Binding) : View → View → Prop where
  | call : Step bs s s
  | outside (w : Place) : Binding.value .read w.home ∉ bs → Step bs s s
  | inside (w : Place) : bs[w.home]? = some b → Mutable b →
      (∀ p, ¬Overlap w p → t p = s p) → Step bs s t

-- spec: fn.capture.about fn.capture.fact
def Retains (bs : List Binding) (v : Versions) (s : View) :=
  ∀ i b h, bs[i]? = some b → Names b h →
    ∀ path, s ⟨i,path⟩ = (⟨h,path⟩,v ⟨h,path⟩)

-- spec: fn.capture.about fn.capture.fact
theorem initialized (bs : List Binding) (v : Versions) : Retains bs v (initial bs v) := by
  intro i b h m n path
  simp only [initial,m,Option.bind_some,(stable_iff ..).mpr n,Option.getD_some]

-- spec: fn.capture.about fn.capture.fact
theorem preserved (path : Steps (Step bs) s t) (held : Retains bs v s) : Retains bs v t := by
  induction path with
  | refl => exact held
  | next step _ ih =>
    apply ih
    cases step with
    | call | outside => exact held
    | inside w pos writable frame =>
      intro i b h m n part
      have sep : ¬Overlap w ⟨i,part⟩ := by
        intro eq
        have home : w.home = i := eq.1
        rw [home,m] at pos
        cases pos
        cases n <;> cases writable
      rw [frame _ sep,held i b h m n]

-- spec: fn.capture.about fn.capture.fact
theorem transport {before after : List Binding} (ok : Rebased before x y)
    (held : Retains (before ++ after) v s) :
    subst s y = read v x := by
  unfold VersionRead.read
  rw [ok.2,compose,agree]
  intro p m
  obtain ⟨b,pos,n,path⟩ := anchor ok.1 p m
  have hit : (before ++ after)[(dest before p).home]? = some b := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp pos
    rw [List.getElem?_append_left lt,pos]
  change s (dest before p) = _
  have eq := held _ b _ hit n (dest before p).path
  rw [path] at eq; exact eq

-- spec: fn.capture.about fn.capture.fact
theorem every_call (before after : List Binding) (v : Versions) (ok : Rebased before x y)
    (path : Steps (Step (before ++ after)) (initial (before ++ after) v) t) :
    subst t y = read v x := transport ok (preserved path (initialized _ _))

end Reference.Validity.CaptureHistory
