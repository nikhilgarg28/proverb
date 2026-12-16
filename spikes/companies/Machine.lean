import Companies

namespace Companies
open Proverb Lifetime Lifetime.Right

/-- A move changes which place owns the payload, including its liabilities. -/
structure Payload where
  data : Nat
  owns : Assets

def holdings : Option Payload → Assets
  | none => fun _ => 0
  | some p => p.owns

def move : Option Payload → Option Payload → Option (Option Payload × Option Payload)
  | some v, none => some (none, some v)
  | _, _ => none

theorem movePreserves {a b a' b' : Option Payload}
    (h : move a b = some (a',b')) :
    holdings a + holdings b = holdings a' + holdings b' ∧ move a' none = none := by
  cases a <;> cases b <;> simp [move] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨funext fun _ => Nat.add_comm ..,rfl⟩

/-- Replace an initialized scalar using the actual interpreter's take
    followed by init. The external permissions are exactly the same. -/
theorem replaceCell (st : MState) (ps : Perms) (b : Nat) (v : Int)
    (ok : Agree st.heap ps) (owns : ps b = some .pointsTo) :
    ∃ old tmp after,
      callTrusted "take" [.ptr b] st = .ok (old,tmp) ∧
      Agree tmp.heap (ps.set b (some .uninit)) ∧
      callTrusted "init" [.ptr b,.int v] tmp = .ok (.unit,after) ∧
      Agree after.heap ps ∧
      (∀ j, j ≠ b → after.heap[j]? = st.heap[j]?) ∧
      callTrusted "read" [.ptr b] after = .ok (.int v,after) := by
  obtain ⟨w,hw,_⟩ := ok b .pointsTo owns
  have nonempty : w.isEmpty = false := by
    have h := (ok b .pointsTo owns)
    obtain ⟨w',hw',h'⟩ := h
    rw [hw] at hw'
    cases hw'
    cases e : w.isEmpty
    · rfl
    · cases h'.mp e
  have lt := agree_bound ok owns
  let tmp := {st with heap := st.heap.set! b (some .empty)}
  have a : Agree tmp.heap (ps.set b (some .uninit)) :=
    agree_set ok b lt (some .empty) (some .uninit) (by intro k hk; cases hk; exact ⟨.empty,rfl,by simp [Val.isEmpty]⟩)
  have t : b < tmp.heap.size := by simp [tmp, Array.set!,lt]
  have hit : tmp.heap[b]? = some (some .empty) := by simp [tmp,Array.set!,lt]
  let after := {tmp with heap := tmp.heap.set! b (some (.int v))}
  have hit' : after.heap[b]? = some (some (.int v)) := by simp [after,Array.set!,t]
  have same : (ps.set b (some .uninit)).set b (some .pointsTo) = ps := by
    funext j
    by_cases e : j = b <;> simp [Perms.set,e,owns]
  have a' : Agree after.heap ps := by
    have hh : Agree after.heap ((ps.set b (some .uninit)).set b (some .pointsTo)) :=
      agree_set a b t (some (.int v)) (some .pointsTo) (by intro k hk; cases hk; exact ⟨.int v,rfl,by simp [Val.isEmpty]⟩)
    rwa [same] at hh
  refine ⟨w,tmp,after,?_,a,?_,a',?_,?_⟩
  · simp [callTrusted,hw,nonempty]; rfl
  · simp [callTrusted,hit]; rfl
  · intro j ne
    simp [after,tmp,Array.set!,Ne.symm ne]
  · simp [callTrusted,hit',Val.isEmpty]; rfl

/-- Use the transition certificate at a particular complete balance sheet.
    The output inventory is uniquely determined by conservation. -/
theorem applyExchange {T : Type} {R : Stakes T → Assets → Prop} {p q f : Stakes T}
    {s t x y : Assets} (h : Exchange R p x q y)
    (before : R (p + f) s) (accounted : s + x = t + y) : R (q + f) t := by
  obtain ⟨u,r,_,e⟩ := h _ _ before
  have eq : u = t := funext fun i => Nat.add_right_cancel (congrFun (e.symm.trans accounted) i)
  exact eq ▸ r

/-- The lifetime holds the permission for i or the caller holds it,
    never both. st and ps are Proverb's actual one-cell machine model.
    one Live unit, one fixed identity and an arbitrary unrelated heap. -/
def State (i : Cell) (r : Cell → Nat) (st : MState) (ps : Perms)
    (p : Stakes Right) (held external : Nat) :=
  At i (balanced 1) p (single i held) ∧
  Fits r st ps (single i held + single i external)

theorem advance {i : Cell} {r : Cell → Nat} {st : MState} {ps : Perms}
    {p q f : Stakes Right} {s t x y : Nat}
    (cert : Exchange (At i (balanced 1)) p (single i x) q (single i y))
    (start : State i r st ps (p + f) s x)
    (sum : s + x = t + y) : State i r st ps (q + f) t y := by
  have eq : single i s + single i x = single i t + single i y := by
    funext j
    by_cases e : j = i <;> simp [single,e,sum]
  exact ⟨applyExchange cert start.1 eq,eq ▸ start.2⟩

def opened := issue mustReturn + issue claim
def returned := issue ended + issue claimed + issue readView

theorem recover (i : Cell) (r : Cell → Nat) (st : MState) (ps : Perms)
    (owns : Fits r st ps (single i 1)) (newValue : Int) :
    ∃ old tmp after,
      State i r st ps opened 0 1 ∧
      callTrusted "take" [.ptr (r i)] st = .ok (old,tmp) ∧
      callTrusted "init" [.ptr (r i),.int newValue] tmp = .ok (.unit,after) ∧
      State i r after ps returned 0 1 ∧
      (∀ j, j ≠ r i → after.heap[j]? = st.heap[j]?) ∧
      callTrusted "read" [.ptr (r i)] after = .ok (.int newValue,after) := by
  have start : State i r st ps (initial 1) 1 0 := by
    refine ⟨lend i 1,?_⟩
    have e : single i 1 + single i 0 = single i 1 := by funext j; simp [single]
    rw [e]; exact owns
  have edit : State i r st ps opened 0 1 :=
    advance (f := issue claim) (openEdit i 1) start rfl
  -- Permission to perform the machine transition comes from the checkout.
  have hp := (edit.2.2.2 i).2 (by simp [single])
  obtain ⟨old,tmp,after,tk,_,ins,agree,away,read⟩ :=
    replaceCell st ps (r i) newValue edit.2.2.1 hp
  have changed : State i r after ps opened 0 1 :=
    ⟨edit.1,edit.2.1,agree,edit.2.2.2⟩
  have closed : State i r after ps (initial 1) 1 0 :=
    advance (f := issue claim) (closeEdit i 1) changed rfl
  have swap (p q t : Stakes Right) : p + q + t = q + (p + t) := by
    funext j; simp; omega
  unfold initial at closed
  rw [swap] at closed
  have frozenState := advance (t := 1) (freeze i 1) closed rfl
  have reorder (p q t : Stakes Right) : p + (q + t) = q + (t + p) := by
    funext j; simp; omega
  rw [reorder] at frozenState
  have retired := advance (t := 1) (retire i 1 (by decide)) frozenState rfl
  have assoc (p q t : Stakes Right) : p + (q + t) = p + q + t := by
    funext j; simp [Nat.add_assoc]
  rw [assoc] at retired
  have released := advance (t := 0) (redeem i 1) retired rfl
  exact ⟨old,tmp,after,edit,tk,ins,released,away,read⟩

end Companies
