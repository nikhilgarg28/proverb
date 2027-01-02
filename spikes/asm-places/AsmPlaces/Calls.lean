import AsmPlaces.Borrow
/-!
# Real calls, returns and tail jumps

Each function is checked alone, against its own signature and the signatures of
the functions it calls. `calls_sound` puts the pieces together: the linked
program never faults, returns land where they should, and recursion, mutual
recursion and tail calls need nothing extra.

A caller learns what a callee left alone from the callee's `gives`, so here
"unchanged" has to be written there.
-/
namespace Asm

variable {A : Arch}

/-- The functions of a program. `inside f s0 l s` are the facts at label `l` of
`f`, when `f` was entered from `s0`. -/
structure Fns (A : Arch) where
  isFn : Label → Prop
  needs : Label → A.S → Prop
  gives : Label → A.S → A.S → Prop
  inside : Label → A.S → Label → A.S → Prop
  /-- The return address, as the state holds it on entry. -/
  ra : A.S → Nat

variable (F : Fns A) (at_ : Label → Nat) (dom : Label → Prop)

/-- Going to a label is staying in the function, or a tail call: the other
function's promise must be enough for this one's. -/
def Goto (f : Label) (s0 : A.S) (l : Label) (s : A.S) : Prop :=
  dom l ∧ (F.inside f s0 l s ∨
    F.isFn l ∧ F.needs l s ∧ F.ra s = F.ra s0 ∧ ∀ s', F.gives l s s' → F.gives f s0 s')

/-- The checker's view of one function. Nothing here looks at another body. -/
def wpf (f : Label) (s0 : A.S) : Prog A → A.S → Prop
  | [], _ | .exit :: _, _ => False
  | .op o :: r, s => ∃ s', A.exec o s = some s' ∧ wpf f s0 r s'
  | .label l :: _, s => Goto F dom f s0 l s
  | .jcc c l :: r, s =>
      (A.holds c s = true → Goto F dom f s0 l s) ∧ (A.holds c s = false → wpf f s0 r s)
  | .jmp l :: _, s => Goto F dom f s0 l s
  | .jind e :: _, s => ∃ l, A.target e s = at_ l ∧ Goto F dom f s0 l s
  | .call g k :: _, s => ∃ s', A.push (at_ k) s = some s' ∧ dom g ∧ F.isFn g ∧ F.needs g s' ∧
      dom k ∧ F.ra s' = at_ k ∧ ∀ s2, F.gives g s' s2 → F.inside f s0 k s2
  | .ret :: _, s => ∃ s', A.pop s = some (F.ra s0, s') ∧ F.gives f s0 s'

variable (Q : A.S → Prop) (halt : Label)

/-- When it is safe to arrive at a label, for the whole program. A function may
start when its `needs` hold and its return address is a label where anything it
gives is safe. -/
inductive Safe : Label → A.S → Prop
  | halt {s} : Q s → Safe halt s
  | entry {f s k} : F.isFn f → F.needs f s → dom k → F.ra s = at_ k →
      (∀ s', F.gives f s s' → Safe k s') → Safe f s
  | inside {f s0 k l s} : F.isFn f → dom k → F.ra s0 = at_ k →
      (∀ s', F.gives f s0 s' → Safe k s') → F.inside f s0 l s → Safe l s

/-- Every function of the program is checked. -/
structure FnsOk (p : Prog A) : Prop where
  entry : ∀ a b f, p = a ++ .label f :: b → F.isFn f → ∀ s, F.needs f s →
    wpf F (Asm.at_ p) (defined p) f s b s
  inside : ∀ a b l, p = a ++ .label l :: b → ∀ f s0 s, F.isFn f → F.inside f s0 l s →
    wpf F (Asm.at_ p) (defined p) f s0 b s
  calls : callsOk p

variable {F at_ dom Q halt}

theorem safe_of_goto {f k : Label} {s0 : A.S} (hf : F.isFn f) (hk : dom k) (hr : F.ra s0 = at_ k)
    (ret : ∀ s', F.gives f s0 s' → Safe F at_ dom Q halt k s') {l s} (h : Goto F dom f s0 l s) :
    dom l ∧ Safe F at_ dom Q halt l s := by
  obtain ⟨hd, h | ⟨h1, h2, h3, h4⟩⟩ := h
  · exact ⟨hd, .inside hf hk hr ret h⟩
  · exact ⟨hd, .entry h1 h2 hk (h3.trans hr) fun s' hs => ret s' (h4 s' hs)⟩

theorem wp_of_wpf {f k : Label} {s0 : A.S} (hf : F.isFn f) (hk : dom k) (hr : F.ra s0 = at_ k)
    (ret : ∀ s', F.gives f s0 s' → Safe F at_ dom Q halt k s') {b : Prog A} {s : A.S}
    (h : wpf F at_ dom f s0 b s) : wp at_ dom (Safe F at_ dom Q halt) Q b s := by
  have go := fun {l s} => safe_of_goto (Q := Q) (halt := halt) hf hk hr ret (l := l) (s := s)
  induction b generalizing s with
  | nil => exact h.elim
  | cons x xs ih =>
    cases x with
    | op o => obtain ⟨s', hx, hw⟩ := h; exact ⟨s', hx, ih hw⟩
    | label l => exact (go h).2
    | jcc c l => exact ⟨fun hc => go (h.1 hc), fun hc => ih (h.2 hc)⟩
    | jmp l => exact go h
    | jind e => obtain ⟨l, ht, hg⟩ := h; exact ⟨l, (go hg).1, ht, (go hg).2⟩
    | call g r =>
      obtain ⟨s', hx, hd, hg, hn, hdr, hra, hret⟩ := h
      exact ⟨s', hx, hd, .entry hg hn hdr hra fun s2 h2 => .inside hf hk hr ret (hret s2 h2)⟩
    | ret => obtain ⟨s', hx, hg⟩ := h; exact ⟨k, s', by rw [hx, hr], hk, ret s' hg⟩
    | exit => exact h.elim

/-- Call any function of a checked program with its `needs`: it never faults,
and if it returns, it returns to the caller with what it `gives`. The caller is
outside, at the label `halt` that ends the program. -/
theorem calls_sound {body : Prog A} (h : FnsOk F (body ++ [.label halt]))
    (once : ¬ defined body halt) (fresh : ∀ f s0 s, ¬ F.inside f s0 halt s) (notFn : ¬ F.isFn halt)
    {f : Label} (hf : F.isFn f) (hd : defined (body ++ [.label halt]) f) {s : A.S}
    (hn : F.needs f s) (hr : F.ra s = Asm.at_ (body ++ [.label halt]) halt) (n : Nat) :
    Good (F.gives f s) (steps (link (body ++ [.label halt])) n
      (.run (Asm.at_ (body ++ [.label halt]) f) s)) := by
  have hh : defined (body ++ [.label halt]) halt := defined_mid body [] halt
  have main : ∀ a b, body = a ++ b → labelsOk (Asm.at_ (body ++ [.label halt]))
      (defined (body ++ [.label halt])) (Safe F (Asm.at_ (body ++ [.label halt]))
        (defined (body ++ [.label halt])) (F.gives f s) halt) (F.gives f s) (b ++ [.label halt]) := by
    intro a b
    induction b generalizing a with
    | nil =>
      intro _
      refine ⟨fun t ht => ?_, trivial⟩
      cases ht with
      | halt hq => exact hq
      | entry h1 => exact absurd h1 notFn
      | inside _ _ _ _ h6 => exact absurd h6 (fresh _ _ _)
    | cons x xs ih =>
      intro e
      have ih' := ih (a ++ [x]) (by simp [e])
      cases x with
      | label l =>
        have e' : body ++ [.label halt] = a ++ .label l :: (xs ++ [.label halt]) := by simp [e]
        refine ⟨fun t ht => ?_, ih'⟩
        cases ht with
        | halt hq => exact absurd (e ▸ defined_mid a xs halt) once
        | entry h1 h2 h3 h4 h5 => exact wp_of_wpf h1 h3 h4 h5 (h.entry a _ l e' h1 t h2)
        | inside h1 h3 h4 h5 h6 => exact wp_of_wpf h1 h3 h4 h5 (h.inside a _ l e' _ _ t h1 h6)
      | op _ | jcc _ _ | jmp _ | jind _ | call _ _ | ret | exit => exact ih'
  exact good_of_inv (main [] body rfl) h.calls n _
    (inv_label (main [] body rfl) hd (.entry hf hn hh hr fun s' hs => .halt hs))

/-! ## Finding the pieces of a concrete program -/

/-- Each label with the code after it. -/
def after : Prog A → List (Label × Prog A)
  | [] => []
  | .label l :: r => (l, r) :: after r
  | _ :: r => after r

theorem mem_after {a b : Prog A} {l : Label} : (l, b) ∈ after (a ++ .label l :: b) := by
  induction a with
  | nil => simp [after]
  | cons x xs ih => cases x <;> simp [after, ih]

/-- Each call's return label, with the address the machine will push. -/
def returns : Nat → Prog A → List (Label × Nat)
  | _, [] => []
  | n, .label _ :: r => returns n r
  | n, .call _ k :: r => (k, n + 1) :: returns (n + 1) r
  | n, _ :: r => returns (n + 1) r

theorem callsOk_of {p : Prog A} (h : ∀ x ∈ returns 0 p, Asm.at_ p x.1 = x.2) : callsOk p := by
  intro a b l k e
  have : ∀ (a : Prog A) n, (k, n + size a + 1) ∈ returns n (a ++ .call l k :: b) := by
    intro a
    induction a with
    | nil => intro n; simp [returns, size]
    | cons x xs ih =>
      intro n
      cases x <;> simp only [List.cons_append, returns, size] <;>
        first
        | exact ih n
        | (have := ih (n+1); rw [show n + (size xs + 1) + 1 = n + 1 + size xs + 1 by omega]; exact this)
        | (have := ih (n+1); rw [show n + (size xs + 1) + 1 = n + 1 + size xs + 1 by omega]
           exact List.mem_cons_of_mem _ this)
  have h1 := h _ (e ▸ this a 0)
  simpa using h1

end Asm
