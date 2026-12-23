import Stake
namespace Heap
open Native Proof Proverb.Charter

theorem hasNoClash (x : Option Cell) : record x ≠ .clash := recordValid x

theorem recordUnique {x y : Option Cell} (h : record x = record y) : x = y := by
  rcases x with _ | ⟨_ | ⟨_ | _,_⟩⟩ <;>
    rcases y with _ | ⟨_ | ⟨_ | _,_⟩⟩ <;> simp [record] at * <;> assumption

/-- A full cell together with any nonempty frame at the same address
    produces a clash. This lemma is entirely library-side. -/
theorem exclusive (c : Cell) (a : Stake) (ok : Stake.merge (record (some c)) a ≠ .clash) :
    a = .none := by
  rcases c with _ | ⟨_ | _,_⟩ <;> cases a <;> first | rfl | exact absurd rfl ok

theorem focus {m : Memory} {p : Ptr} {a : Stake} {f : Shares}
    (ok : Fits corp m (join (one p a) f)) :
    Stake.merge a (f p) = record (m.get p) := by
  simpa [one] using balance.mp ok p

theorem lookup {m : Memory} {p : Ptr} {c : Cell} {f : Shares}
    (ok : Fits corp m (join (one p (record (some c))) f)) :
    m.get p = some c ∧ f p = .none := by
  have h := focus ok
  have no := exclusive c (f p) (h ▸ hasNoClash (m.get p))
  rw [no] at h
  have e : Stake.merge (record (some c)) .none = record (some c) := unit _
  exact ⟨recordUnique (h.symm.trans e),no⟩

/-- Only p can change. The caller must balance against the same f at p. -/
theorem patch {m : Memory} {p : Ptr} {f : Shares} {a b : Stake} {c : Option Cell}
    (ok : Fits corp m (join (one p a) f)) (eq : Stake.merge b (f p) = record c) :
    Fits corp (m.put p c) (join (one p b) f) := by
  apply balance.mpr
  intro j
  by_cases e : j = p
  · subst j; simpa [one,Memory.put] using eq
  · simpa [one,e,Memory.put] using balance.mp ok j

/-- Shared proof rule for overwriting one exclusive cell, including freeing it. -/
theorem change (p : Ptr) (c : Cell) (d : Option Cell) (op : Op) (ret : Reply op)
    (step : ∀ m : Memory, m.get p = some c → exec m op = some (ret,m.put p d)) :
    Triple corp (one p (record (some c))) op
      (fun x t => x = ret ∧ t = one p (record d)) := by
  intro m f ok
  obtain ⟨hit,free⟩ := lookup ok
  refine ⟨ret,_,_,step m hit,patch ok ?_,rfl,rfl⟩
  rw [free]; exact unit _

theorem alloc : Triple corp empty .alloc
    (fun a t => t = Uninit a) := by
  intro m f ok
  let p := Ptr.mk m.next
  have e : one p .none = empty := by
    funext j; change one p .none j = .none; simp [one]
  rw [← e] at ok
  have no : f p = .none := by
    have hit := focus ok
    rw [m.fresh p (Nat.le_refl _)] at hit
    exact hit
  refine ⟨p,_,Uninit p,rfl,patch ok ?_,rfl⟩
  rw [no]; rfl

theorem init (p : Ptr) (k : Mode) (v : Word) :
    Triple corp (Uninit p) (.init p k v)
      (fun _ t => t = one p (record (some (.value k v)))) := by
  intro m f ok
  obtain ⟨hit,free⟩ := lookup (c := .vacant) ok
  refine ⟨(),m.put p (some (.value k v)),_,?_,patch ok ?_,rfl⟩
  · simp [exec,hit]
  · rw [free]; exact unit _

theorem load (p : Ptr) (k : Mode) (v : Word) :
    Triple corp (one p (record (some (.value k v)))) (.load p k)
      (fun x t => x = v ∧ t = one p (record (some (.value k v)))) := by
  intro m f ok
  have hit := (lookup ok).1
  exact ⟨v,m,_,by simp [exec,hit],ok,rfl,rfl⟩

theorem readHalf (p : Ptr) (v : Word) :
    Triple corp (Half p v) (.load p .plain)
      (fun x t => x = v ∧ t = Half p v) := by
  intro m f ok
  have h := focus ok
  have hit : m.get p = some (.value .plain v) := by
    apply recordUnique
    rw [← h]
    have no := hasNoClash (m.get p)
    rw [← h] at no
    have notHalf : record (m.get p) ≠ .half v := by
      rcases m.get p with _ | ⟨_ | ⟨_ | _,_⟩⟩ <;> simp [record]
    rw [← h] at notHalf
    cases e : f p <;> simp [e,Stake.merge,record] at no notHalf ⊢
    exact no
  exact ⟨v,m,_,by simp [exec,hit],ok,rfl,rfl⟩

theorem store (p : Ptr) (k : Mode) (old new : Word) :
    Triple corp (one p (record (some (.value k old)))) (.store p k new)
      (fun x t => x = () ∧ t = one p (record (some (.value k new)))) :=
  change p (.value k old) (some (.value k new)) (.store p k new) () (by intro m h; simp [exec,h])

theorem take (p : Ptr) (k : Mode) (v : Word) :
    Triple corp (one p (record (some (.value k v)))) (.take p k)
      (fun x t => x = v ∧ t = Uninit p) :=
  change p (.value k v) (some .vacant) (.take p k) v (by intro m h; simp [exec,h])

theorem free (p : Ptr) : Triple corp (Uninit p) (.free p)
    (fun x t => x = () ∧ t = empty) := by
  have e : one p (record none) = empty := by
    funext j; change one p .none j = .none; simp [one]
  rw [← e]
  exact change p .vacant none (.free p) () (by intro m h; simp [exec,h])

/-- CAS is specified against an exclusive atomic owner in this first API. -/
theorem cas (p : Ptr) (old expected desired : Word) :
    Triple corp (Counter p old) (.cas p expected desired)
      (fun x t => x = old ∧ t = Counter p (if old = expected then desired else old)) := by
  intro m f ok
  obtain ⟨hit,free⟩ := lookup (c := .value .atomic old) ok
  by_cases e : old = expected
  · refine ⟨old,m.put p (some (.value .atomic desired)),_,by simp [exec,hit,e],
      patch ok ?_,rfl,rfl⟩
    rw [free]; simp only [e,↓reduceIte]; rfl
  · exact ⟨old,m,_,by simp [exec,hit,e],ok,rfl,by simp [e]⟩

/-- A competing increment may have happened. Only one's own credit is
    stable across steps. No proof of a particular old value is promised. -/
theorem fetchAdd (p : Ptr) (credit d : Word) :
    Triple corp (Ticket p credit) (.fetchAdd p d)
      (fun _ t => t = Ticket p (credit + d)) := by
  intro m f ok
  have h := focus ok
  have other : ∃ x, f p = .ticket x := by
    have no := hasNoClash (m.get p)
    have notTicket : record (m.get p) ≠ .ticket credit := by
      rcases m.get p with _ | ⟨_ | ⟨_ | _,_⟩⟩ <;> simp [record]
    rw [← h] at no notTicket
    cases e : f p <;> simp [e,Stake.merge] at no notTicket ⊢
  obtain ⟨x,hx⟩ := other
  rw [hx] at h
  have hit : m.get p = some (.value .atomic (credit + x)) := recordUnique h.symm
  refine ⟨credit+x, m.put p (some (.value .atomic (credit+x+d))),_,
    by simp [exec,hit],patch ok ?_,rfl⟩
  rw [hx]
  simp [Stake.merge,record,UInt32.add_assoc,UInt32.add_comm d x]

end Heap
