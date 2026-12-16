/-
The Corp rules: one global rule for every step, its adequacy, and the
modular lemmas that let each Corp prove only facts about itself.

  * `Family`   : the Stake type of every Corp, fixed first. A Corp is
                 indexed by its tag; tags are Corp identities.
  * `Corp`     : `bal` = when the issued Stakes account exactly for the
                 Corp's blocks. It also sees the Corp's VAULT: Stakes of any
                 Corps (itself included) that it holds on deposit.
  * `World`    : memory, a finite list of holders (threads and vaults), and
                 what each holds in every Corp.
  * `GStep`    : the one rule. A step by holder h, holding x, is justified
                 if for EVERY world where h holds x and all books balance,
                 the step does not fault and all books balance afterwards.
  * adequacy   : runs of justified steps never fault and keep every
                 Corp's books balanced, for any number of Corps.
  * `Triple`   : what a Corp proves about one of its own operations.
                 `triple_gstep`: a Corp-local triple is a justified step.
  * `VTriple`  : the same with deposits into / withdrawals from the
                 Corp's vault, of Stakes of ANY Corps (`vtriple_gstep`).

Circularity. A Corp's vault may hold Stakes of any Corp, including its
own, and two Corps may hold each other's. Nothing here needs step-indexing,
because what is stored is Stake VALUES of types fixed in advance, and each
Corp's `bal` is a fixed predicate on those values. Iris needs step-indexing
to store ASSERTIONS (iProp) in ghost state; Proverb does not store
assertions: a closure's spec is its static contract.
-/
import Storage.Charter
import Storage.Machine

namespace Storage
open Charter

structure Family where
  S : Nat → Type
  ch : (t : Nat) → Charter (S t)

instance (F : Family) (t : Nat) : Charter (F.S t) := F.ch t

/-- What one holder holds, in every Corp. -/
abbrev Holding (F : Family) := (t : Nat) → F.S t

instance holdingCharter (F : Family) : Charter (Holding F) where
  join x y := fun t => join (x t) (y t)
  valid x := ∀ t, valid (x t)
  empty := fun _ => empty
  comm x y := funext fun t => comm (x t) (y t)
  assoc x y z := funext fun t => assoc (x t) (y t) (z t)
  unit x := funext fun t => unit (x t)
  valid_part _ _ h t := valid_part _ _ (h t)
  valid_empty _ := valid_empty

def Holding.set {F : Family} (x : Holding F) (c : Nat) (v : F.S c) : Holding F :=
  fun d => if h : c = d then h ▸ v else x d

@[simp] theorem Holding.set_same {F : Family} (x : Holding F) (c : Nat) (v : F.S c) :
    x.set c v c = v := by simp [Holding.set]

theorem Holding.set_ne {F : Family} (x : Holding F) (c d : Nat) (v : F.S c) (h : c ≠ d) :
    x.set c v d = x d := by simp [Holding.set, h]

inductive Holder where
  | thread (n : Nat)
  | vault (t : Nat)
  deriving DecidableEq

/-- The blocks a Corp may read: its own live blocks. -/
def view (m : Mem) (t : Nat) : Nat → Option Block := fun i =>
  match m.live i with
  | some b => if b.tag = t then some b else none
  | none => none

structure Corp (F : Family) (t : Nat) where
  bal : (Nat → Option Block) → F.S t → Holding F → Prop

structure World (F : Family) where
  mem : Mem
  hs  : List Holder
  own : Holder → Holding F

variable {F : Family}

def World.total (w : World F) (t : Nat) : F.S t := big w.hs (fun h => w.own h t)

def World.wf (w : World F) : Prop :=
  w.mem.wf ∧ w.hs.Nodup ∧ ∀ h, h ∉ w.hs → w.own h = empty

def AllBal (C : (t : Nat) → Corp F t) (w : World F) : Prop :=
  ∀ t, (C t).bal (view w.mem t) (w.total t) (w.own (.vault t))

def Inv (C : (t : Nat) → Corp F t) (w : World F) : Prop := w.wf ∧ AllBal C w

abbrev Update (F : Family) := Reply → (Holder → Holding F) → (Holder → Holding F)

/-- The one rule. `req`: holders that must exist (a vault being used). -/
def GStep (C : (t : Nat) → Corp F t) (h : Holder) (req : List Holder) (x : Holding F)
    (op : Op) (U : Update F) : Prop :=
  ∀ w : World F, Inv C w → h ∈ w.hs → (∀ g ∈ req, g ∈ w.hs) → w.own h = x →
    ¬ Faults w.mem op ∧
    ∀ r m', Step w.mem op r m' → Inv C { w with mem := m', own := U r w.own }

/-- A step changes only its own holder and vaults (never another thread's
    holding); vault contents are guarded by their Corp's `bal`. -/
def Frame (h : Holder) (U : Update F) : Prop :=
  ∀ r o g, g ≠ h → (∀ t, g ≠ .vault t) → U r o g = o g

/-! ### Adequacy -/

inductive Run (C : (t : Nat) → Corp F t) : World F → World F → Prop
  | refl w : Run C w w
  | step w w' (h : Holder) (req : List Holder) (op : Op) (U : Update F) (r : Reply) (m' : Mem) :
      Run C w w' → GStep C h req (w'.own h) op U → Frame h U → h ∈ w'.hs → (∀ g ∈ req, g ∈ w'.hs) →
      Step w'.mem op r m' → Run C w { w' with mem := m', own := U r w'.own }
  | spawn w w' (h : Holder) : Run C w w' → h ∉ w'.hs → Run C w { w' with hs := h :: w'.hs }

theorem spawn_inv {C : (t : Nat) → Corp F t} {w : World F} {h : Holder}
    (hw : Inv C w) (hn : h ∉ w.hs) : Inv C { w with hs := h :: w.hs } := by
  obtain ⟨⟨hm, hnd, hout⟩, hb⟩ := hw
  refine ⟨⟨hm, List.nodup_cons.mpr ⟨hn, hnd⟩, fun g hg => hout g (fun x => hg (by simp [x]))⟩, ?_⟩
  intro t
  have e : World.total { w with hs := h :: w.hs } t = w.total t := by
    simp only [World.total, big_cons, hout h hn]
    exact unit_left _
  rw [e]; exact hb t

/-- Adequacy: from a world where every book balances, every run of
    justified steps keeps every book balanced (for every Corp at once). -/
theorem adequacy {C : (t : Nat) → Corp F t} {w0 w : World F}
    (h0 : Inv C w0) (run : Run C w0 w) : Inv C w := by
  induction run with
  | refl => exact h0
  | step w' h req op U r m' _ g _ hin hreq s ih =>
    exact (g w' ih hin hreq rfl).2 r m' s
  | spawn w' h _ hn ih => exact spawn_inv ih hn

/-- No justified step ever faults. -/
theorem no_fault {C : (t : Nat) → Corp F t} {w0 w : World F} (h0 : Inv C w0) (run : Run C w0 w)
    {h : Holder} {req : List Holder} {op : Op} {U : Update F}
    (g : GStep C h req (w.own h) op U) (hin : h ∈ w.hs) (hreq : ∀ x ∈ req, x ∈ w.hs) :
    ¬ Faults w.mem op :=
  (g w (adequacy h0 run) hin hreq rfl).1

/-- What a thread holds changes only by its own steps. -/
theorem others_unchanged {C : (t : Nat) → Corp F t} {w w' : World F}
    {h : Holder} {req : List Holder} {op : Op} {U : Update F} {r : Reply} {m' : Mem}
    (fr : Frame h U) (n : Nat) (hn : Holder.thread n ≠ h)
    (e : w' = { w with mem := m', own := U r w.own }) : w'.own (.thread n) = w.own (.thread n) := by
  subst e; exact fr r w.own _ hn (by intro t; simp)

/-! ### Corp-local proofs -/

/-- A step changes no block of any other Corp. -/
def OnlyTouches (m m' : Mem) (c : Nat) : Prop := ∀ d, d ≠ c → view m' d = view m d

/-- What a Corp proves about one of its operations: for every well-formed
    memory, every outside holding `f` and every vault content `vt` its books
    accept, the step does not fault, touches only its blocks, `post` holds,
    and the books balance with the new Stake and the SAME `f`. -/
def Triple (C : (t : Nat) → Corp F t) (c : Nat) (x : F.S c) (op : Op)
    (post : Reply → Prop) (nx : Reply → F.S c) : Prop :=
  ∀ (m : Mem) (f : F.S c) (vt : Holding F), m.wf → (C c).bal (view m c) (join x f) vt →
    ¬ Faults m op ∧
    ∀ r m', Step m op r m' → OnlyTouches m m' c ∧ post r ∧ (C c).bal (view m' c) (join (nx r) f) vt

def setOwn (o : Holder → Holding F) (h : Holder) (v : Holding F) : Holder → Holding F :=
  fun g => if g = h then v else o g

theorem total_set (hs : List Holder) (o : Holder → Holding F) (h : Holder) (v : Holding F)
    (hin : h ∈ hs) (nd : hs.Nodup) (t : Nat) :
    big hs (fun g => setOwn o h v g t) = join (v t) (big (hs.erase h) (fun g => o g t)) := by
  simp only [setOwn]
  have := big_update hs (fun g => o g t) h (v t) hin nd
  rw [← this]
  apply big_congr; intro g _
  by_cases e : g = h <;> simp [e]

theorem total_split (w : World F) (h : Holder) (hin : h ∈ w.hs) (nd : w.hs.Nodup) (t : Nat) :
    w.total t = join (w.own h t) (big (w.hs.erase h) (fun g => w.own g t)) :=
  big_erase _ _ h hin nd

/-- A Corp-local triple, run by a thread, is a justified step. -/
theorem triple_gstep (C : (t : Nat) → Corp F t) (c : Nat) (n : Nat) (x : Holding F) (op : Op)
    (post : Reply → Prop) (nx : Reply → F.S c)
    (T : Triple C c (x c) op post nx) :
    GStep C (.thread n) [] x op (fun r o => setOwn o (.thread n) ((o (.thread n)).set c (nx r))) := by
  intro w ⟨⟨hm, hnd, hout⟩, hb⟩ hin _ hx
  have bc := hb c
  rw [total_split w _ hin hnd, hx] at bc
  obtain ⟨nf, ok⟩ := T w.mem _ _ hm bc
  refine ⟨nf, fun r m' s => ?_⟩
  obtain ⟨only, _, bal'⟩ := ok r m' s
  refine ⟨⟨s.wf hm, hnd, fun g hg => ?_⟩, fun d => ?_⟩
  · have : g ≠ .thread n := fun e => hg (e ▸ hin)
    simp [setOwn, this, hout g hg]
  · have vt : setOwn w.own (.thread n) ((w.own (.thread n)).set c (nx r)) (.vault d) = w.own (.vault d) := by
      simp [setOwn]
    dsimp only
    simp only [World.total]
    rw [vt, total_set w.hs w.own (.thread n) _ hin hnd d]
    by_cases e : c = d
    · subst e
      simp only [Holding.set_same]
      exact bal'
    · rw [Holding.set_ne _ _ _ _ e, only d (Ne.symm e)]
      have := hb d
      rw [total_split w _ hin hnd] at this
      exact this

/-! ### Vaults: a Corp holding Stakes of any Corps

`VTriple`: thread `n` holding `x` (in every Corp) runs `op` on Corp `c`'s
blocks and at the same time moves Stakes between itself and `c`'s vault.
`nx`/`nv` give its new holding and the vault's new content, from the reply
and the vault's OLD content (which the thread learns only through `bal`).
Other Corps see Stakes only change hands (`moved`); Corp c proves its own
books balance (for every rest of the world). -/
def VTriple (C : (t : Nat) → Corp F t) (c : Nat) (x : Holding F) (op : Op)
    (post : Reply → Holding F → Prop) (nx nv : Reply → Holding F → Holding F) : Prop :=
  ∀ (m : Mem) (rest : F.S c) (vc : Holding F), m.wf →
    (C c).bal (view m c) (join (join (x c) (vc c)) rest) vc →
    ¬ Faults m op ∧
    ∀ r m', Step m op r m' → OnlyTouches m m' c ∧ post r vc ∧
      (∀ d, d ≠ c → join (x d) (vc d) = join (nx r vc d) (nv r vc d)) ∧
      (C c).bal (view m' c) (join (join (nx r vc c) (nv r vc c)) rest) (nv r vc)

def vupdate (n c : Nat) (nx nv : Reply → Holding F → Holding F) : Update F :=
  fun r o g => if g = .thread n then nx r (o (.vault c))
               else if g = .vault c then nv r (o (.vault c)) else o g

theorem total_two (w : World F) (a b : Holder) (ha : a ∈ w.hs) (hb : b ∈ w.hs) (ne : a ≠ b)
    (nd : w.hs.Nodup) (t : Nat) :
    w.total t = join (join (w.own a t) (w.own b t)) (big ((w.hs.erase a).erase b) (fun g => w.own g t)) := by
  rw [total_split w a ha nd, big_erase (w.hs.erase a) _ b ((List.mem_erase_of_ne (Ne.symm ne)).mpr hb)
    (nd.erase a), assoc]

theorem vtriple_gstep (C : (t : Nat) → Corp F t) (c n : Nat) (x : Holding F) (op : Op)
    (post : Reply → Holding F → Prop)
    (nx nv : Reply → Holding F → Holding F) (T : VTriple C c x op post nx nv) :
    GStep C (.thread n) [.vault c] x op (vupdate n c nx nv) := by
  intro w ⟨⟨hm, hnd, hout⟩, hb⟩ hin hreq hx
  have hv : Holder.vault c ∈ w.hs := hreq _ (by simp)
  have ne : Holder.thread n ≠ .vault c := by simp
  have bc := hb c
  rw [total_two w _ _ hin hv ne hnd, hx] at bc
  obtain ⟨nf, ok⟩ := T w.mem _ _ hm bc
  refine ⟨nf, fun r m' s => ?_⟩
  obtain ⟨only, _, moved, bal'⟩ := ok r m' s
  -- the new world's totals
  have rest_eq : ∀ t, big ((w.hs.erase (.thread n)).erase (.vault c))
      (fun g => vupdate n c nx nv r w.own g t) =
      big ((w.hs.erase (.thread n)).erase (.vault c)) (fun g => w.own g t) := by
    intro t; apply big_congr; intro g hg
    have g1 : g ≠ .vault c := fun e => by
      subst e; exact List.Nodup.not_mem_erase (hnd.erase _) hg
    have g2 : g ≠ .thread n := fun e => by
      subst e; exact List.Nodup.not_mem_erase hnd (List.mem_of_mem_erase hg)
    simp [vupdate, g1, g2]
  have tot : ∀ t, World.total { w with mem := m', own := vupdate n c nx nv r w.own } t =
      join (join (nx r (w.own (.vault c)) t) (nv r (w.own (.vault c)) t))
        (big ((w.hs.erase (.thread n)).erase (.vault c)) (fun g => w.own g t)) := by
    intro t
    have := total_two { w with mem := m', own := vupdate n c nx nv r w.own } _ _ hin hv ne hnd t
    simp only [] at this
    rw [this, rest_eq]
    simp [vupdate]
  refine ⟨⟨s.wf hm, hnd, fun g hg => ?_⟩, fun d => ?_⟩
  · have g1 : g ≠ .thread n := fun e => hg (e ▸ hin)
    have g2 : g ≠ .vault c := fun e => hg (e ▸ hv)
    simp [vupdate, g1, g2, hout g hg]
  · simp only []
    rw [tot d]
    by_cases e : c = d
    · subst e
      have : vupdate n c nx nv r w.own (.vault c) = nv r (w.own (.vault c)) := by simp [vupdate]
      rw [this]; exact bal'
    · have mv := moved d (Ne.symm e)
      rw [← mv, ← hx, ← total_two w _ _ hin hv ne hnd d, only d (Ne.symm e)]
      have : vupdate n c nx nv r w.own (.vault d) = w.own (.vault d) := by
        simp [vupdate]; intro h; exact absurd h.symm e
      rw [this]; exact hb d

/-- A plain triple is a vault triple that leaves the vault alone. -/
theorem triple_vtriple (C : (t : Nat) → Corp F t) (c : Nat) (x : Holding F) (op : Op)
    (post : Reply → Prop) (nx : Reply → F.S c) (T : Triple C c (x c) op post nx) :
    VTriple C c x op (fun r _ => post r) (fun r _ => x.set c (nx r)) (fun _ vc => vc) := by
  intro m rest vc hm hbal
  rw [assoc] at hbal
  obtain ⟨nf, ok⟩ := T m _ vc hm hbal
  refine ⟨nf, fun r m' s => ?_⟩
  obtain ⟨o, p, b⟩ := ok r m' s
  refine ⟨o, p, fun d hd => by simp only []; rw [Holding.set_ne _ _ _ _ (Ne.symm hd)], ?_⟩
  simp only [Holding.set_same]
  rw [assoc]; exact b

end Storage
