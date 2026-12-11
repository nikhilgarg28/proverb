/-!
# Construction and destructuring of trait values are type safe

A tiny calculus with one trait (`Show`), trait value types `any body`
(`Any<|S: Show| body>` with one type binder, written `bvar` in the body),
a constructor `pack body c e` (the tuple-struct constructor `Any(e)` with
witness `c` written out), and a destructure `unpack i e b`
(`let Any::<T>(x) = e; b`, binding the new type `sk i` and the variable `x`).

The interpreter passes types: a trait value at run time carries its actual
hidden type, which plays the part of the dictionary.

Theorem `sound`: a well-typed expression evaluates, in any environment that
matches its typing context, to a value of its type. The case for the
destructure is the content of the RFC's scope rule (`gen.any.scope`): the
new type is fresh (`gen.any.destructure.fresh`), and the result type must
not mention it. `escape_rejected` shows that a program leaking the hidden
value is not typable.
-/

namespace AnyLean.Exist

inductive Ty where
  | nat
  | bool
  | ptr (t : Ty)
  | bvar
  | sk (i : Nat)
  | any (body : Ty)
  deriving DecidableEq, Repr

namespace Ty

/-- Replace the binder of an `any` body. It does not descend into a nested
`any`, whose `bvar` is its own. -/
def «open» : Ty → Ty → Ty
  | .bvar, c => c
  | .ptr t, c => .ptr (t.open c)
  | t, _ => t

def substSk (ρ : Nat → Option Ty) : Ty → Ty
  | .sk i => match ρ i with
    | some c => c
    | none => .sk i
  | .ptr t => .ptr (t.substSk ρ)
  | .any b => .any (b.substSk ρ)
  | t => t

/-- Every destructured type mentioned is in `Δ`. -/
def skIn (Δ : List Nat) : Ty → Prop
  | .sk i => i ∈ Δ
  | .ptr t => t.skIn Δ
  | .any b => b.skIn Δ
  | _ => True

def hasSk (i : Nat) : Ty → Prop
  | .sk j => i = j
  | .ptr t => t.hasSk i
  | .any b => b.hasSk i
  | _ => False

def noSk : Ty → Prop
  | .sk _ => False
  | .ptr t => t.noSk
  | .any b => b.noSk
  | _ => True

/-- No binder outside an `any`. -/
def noBvar : Ty → Prop
  | .bvar => False
  | .ptr t => t.noBvar
  | _ => True

def Closed (t : Ty) : Prop := t.noSk ∧ t.noBvar

end Ty

open Ty

/-- Implementations of `Show` for runtime types: `nat`, `bool`, and a
pointer to a type that has one. A trait value has none (`gen.any.no-impl`). -/
inductive Impl : Ty → Prop
  | nat : Impl .nat
  | bool : Impl .bool
  | ptr : Impl t → Impl (.ptr t)

/-- What the checker knows implements `Show` in a context whose destructured
types are `Δ`, all bounded by `Show`. -/
inductive ImplS (Δ : List Nat) : Ty → Prop
  | nat : ImplS Δ .nat
  | bool : ImplS Δ .bool
  | ptr : ImplS Δ t → ImplS Δ (.ptr t)
  | sk : i ∈ Δ → ImplS Δ (.sk i)

inductive Val where
  | num (n : Nat)
  | bool (b : Bool)
  | ptr (v : Val)
  | pack (c : Ty) (v : Val)
  deriving Repr

inductive HasTy : Val → Ty → Prop
  | num : HasTy (.num n) .nat
  | bool : HasTy (.bool b) .bool
  | ptr : HasTy v t → HasTy (.ptr v) (.ptr t)
  | pack : Closed c → Impl c → HasTy v (body.open c) → HasTy (.pack c v) (.any body)

def showV : Val → Option Nat
  | .num n => some n
  | .bool b => some (if b then 1 else 0)
  | .ptr v => showV v
  | .pack _ _ => none

inductive Expr where
  | var (x : Nat)
  | num (n : Nat)
  | bool (b : Bool)
  | box (e : Expr)
  | unbox (e : Expr)
  | shw (e : Expr)
  | pack (body : Ty) (c : Ty) (e : Expr)
  | unpack (i : Nat) (e : Expr) (b : Expr)

def upd (ρ : Nat → Option Ty) (i : Nat) (c : Ty) : Nat → Option Ty :=
  fun j => if j = i then some c else ρ j

def eval (ρ : Nat → Option Ty) (env : List Val) : Expr → Option Val
  | .var x => env[x]?
  | .num n => some (.num n)
  | .bool b => some (.bool b)
  | .box e => (eval ρ env e).map .ptr
  | .unbox e => match eval ρ env e with
    | some (.ptr v) => some v
    | _ => none
  | .shw e => match eval ρ env e with
    | some v => (showV v).map .num
    | none => none
  | .pack _ c e => (eval ρ env e).map (.pack (c.substSk ρ))
  | .unpack i e b => match eval ρ env e with
    | some (.pack c v) => eval (upd ρ i c) (v :: env) b
    | _ => none

inductive Typed : List Nat → List Ty → Expr → Ty → Prop
  | var : Γ[x]? = some t → Typed Δ Γ (.var x) t
  | num : Typed Δ Γ (.num n) .nat
  | bool : Typed Δ Γ (.bool b) .bool
  | box : Typed Δ Γ e t → Typed Δ Γ (.box e) (.ptr t)
  | unbox : Typed Δ Γ e (.ptr t) → Typed Δ Γ (.unbox e) t
  | shw : Typed Δ Γ e t → ImplS Δ t → Typed Δ Γ (.shw e) .nat
  | pack : (Ty.any body).skIn Δ → c.skIn Δ → c.noBvar → ImplS Δ c →
      Typed Δ Γ e (body.open c) → Typed Δ Γ (.pack body c e) (.any body)
  | unpack : Typed Δ Γ e (.any body) → i ∉ Δ →
      Typed (i :: Δ) (body.open (.sk i) :: Γ) b t → ¬ t.hasSk i →
      Typed Δ Γ (.unpack i e b) t

abbrev WfCtx (Δ : List Nat) (Γ : List Ty) : Prop :=
  ∀ (x : Nat) (t : Ty), Γ[x]? = some t → t.skIn Δ ∧ t.noBvar

structure EnvOK (ρ : Nat → Option Ty) (Δ : List Nat) (Γ : List Ty) (env : List Val) : Prop where
  vars : ∀ (x : Nat) (t : Ty), Γ[x]? = some t → ∃ v, env[x]? = some v ∧ HasTy v (t.substSk ρ)
  sks : ∀ (i : Nat), i ∈ Δ → ∃ c, ρ i = some c ∧ Closed c ∧ Impl c
  rclosed : ∀ (i : Nat) (c : Ty), ρ i = some c → c.noBvar

/-! ## Lemmas about types -/

theorem open_of_noBvar {c : Ty} (h : c.noBvar) (x : Ty) : c.open x = c := by
  induction c with
  | ptr t ih => simp [Ty.open, ih h]
  | bvar => exact absurd h (by simp [Ty.noBvar])
  | _ => rfl

theorem open_subst (ρ : Nat → Option Ty) (hρ : ∀ i c, ρ i = some c → c.noBvar)
    (b c : Ty) : (b.open c).substSk ρ = (b.substSk ρ).open (c.substSk ρ) := by
  induction b with
  | ptr t ih => simp [Ty.open, Ty.substSk, ih]
  | sk j =>
    simp only [Ty.open, Ty.substSk]
    cases h : ρ j with
    | none => rfl
    | some c' => simp [open_of_noBvar (hρ j c' h)]
  | _ => rfl

theorem not_hasSk_of_skIn {Δ : List Nat} {i : Nat} (hi : i ∉ Δ) :
    ∀ {t : Ty}, t.skIn Δ → ¬ t.hasSk i := by
  intro t
  induction t with
  | sk j => intro h hs; simp [Ty.hasSk] at hs; subst hs; exact hi h
  | ptr t ih => exact ih
  | any b ih => exact ih
  | _ => intro _ hs; exact hs

theorem subst_upd_irrel (ρ : Nat → Option Ty) (i : Nat) (c : Ty) :
    ∀ {t : Ty}, ¬ t.hasSk i → t.substSk (upd ρ i c) = t.substSk ρ := by
  intro t
  induction t with
  | sk j =>
    intro h
    have hne : j ≠ i := fun e => h (by simp [Ty.hasSk, e])
    simp [Ty.substSk, upd, hne]
  | ptr t ih => intro h; simp [Ty.substSk, ih h]
  | any b ih => intro h; simp [Ty.substSk, ih h]
  | _ => intro _; rfl

theorem skIn_cons {Δ : List Nat} (i : Nat) : ∀ {t : Ty}, t.skIn Δ → t.skIn (i :: Δ) := by
  intro t
  induction t with
  | sk j => intro h; exact List.mem_cons_of_mem i h
  | ptr t ih => exact ih
  | any b ih => exact ih
  | _ => intro _; trivial

theorem skIn_drop {Δ : List Nat} {i : Nat} :
    ∀ {t : Ty}, t.skIn (i :: Δ) → ¬ t.hasSk i → t.skIn Δ := by
  intro t
  induction t with
  | sk j =>
    intro h hn
    simp [Ty.skIn] at h
    rcases h with h | h
    · exact absurd (by simp [Ty.hasSk, h]) hn
    · exact h
  | ptr t ih => exact ih
  | any b ih => exact ih
  | _ => intro _ _; trivial

theorem open_skIn {Δ : List Nat} {c : Ty} (hc : c.skIn Δ) :
    ∀ {b : Ty}, b.skIn Δ → (b.open c).skIn Δ := by
  intro b
  induction b with
  | bvar => intro _; exact hc
  | ptr t ih => exact ih
  | _ => intro h; exact h

theorem open_noBvar {c : Ty} (hc : c.noBvar) : ∀ (b : Ty), (b.open c).noBvar := by
  intro b
  induction b with
  | bvar => exact hc
  | ptr t ih => exact ih
  | _ => trivial

theorem noSk_subst {Δ : List Nat} {ρ : Nat → Option Ty}
    (hρ : ∀ i, i ∈ Δ → ∃ c, ρ i = some c ∧ Closed c ∧ Impl c) :
    ∀ {t : Ty}, t.skIn Δ → (t.substSk ρ).noSk := by
  intro t
  induction t with
  | sk j =>
    intro h
    obtain ⟨c, hc, hcl, _⟩ := hρ j h
    simp [Ty.substSk, hc]; exact hcl.1
  | ptr t ih => exact ih
  | any b ih => exact ih
  | _ => intro _; trivial

theorem noBvar_subst {ρ : Nat → Option Ty} (hρ : ∀ i c, ρ i = some c → c.noBvar) :
    ∀ {t : Ty}, t.noBvar → (t.substSk ρ).noBvar := by
  intro t
  induction t with
  | sk j =>
    intro _
    simp only [Ty.substSk]
    cases h : ρ j with
    | none => trivial
    | some c => exact hρ j c h
  | ptr t ih => exact ih
  | _ => intro h; exact h

theorem closed_subst {Δ : List Nat} {ρ : Nat → Option Ty}
    (hρ : ∀ i, i ∈ Δ → ∃ c, ρ i = some c ∧ Closed c ∧ Impl c)
    (hρ' : ∀ i c, ρ i = some c → c.noBvar)
    {t : Ty} (h : t.skIn Δ) (hb : t.noBvar) : Closed (t.substSk ρ) :=
  ⟨noSk_subst hρ h, noBvar_subst hρ' hb⟩

theorem impl_subst {Δ : List Nat} {ρ : Nat → Option Ty}
    (hρ : ∀ i, i ∈ Δ → ∃ c, ρ i = some c ∧ Closed c ∧ Impl c) :
    ∀ {t : Ty}, ImplS Δ t → Impl (t.substSk ρ) := by
  intro t h
  induction h with
  | nat => exact .nat
  | bool => exact .bool
  | ptr _ ih => exact .ptr ih
  | sk hi =>
    rename_i i
    obtain ⟨c, hc, _, himpl⟩ := hρ i hi
    simp [Ty.substSk, hc]; exact himpl

theorem show_some {t : Ty} (hi : Impl t) : ∀ (v : Val), HasTy v t → ∃ n, showV v = some n := by
  induction hi with
  | nat => intro v hv; cases hv; exact ⟨_, rfl⟩
  | bool => intro v hv; cases hv; exact ⟨_, rfl⟩
  | ptr _ ih =>
    intro v hv
    cases hv with
    | ptr hw =>
      obtain ⟨n, hn⟩ := ih _ hw
      exact ⟨n, by simp [showV, hn]⟩

/-! ## Typing yields well-formed types -/

theorem typed_wf : ∀ {Δ Γ e t}, Typed Δ Γ e t → WfCtx Δ Γ → t.skIn Δ ∧ t.noBvar := by
  intro Δ Γ e t h
  induction h with
  | var hx => intro hw; exact hw _ _ hx
  | num => intro _; exact ⟨trivial, trivial⟩
  | bool => intro _; exact ⟨trivial, trivial⟩
  | box _ ih => intro hw; exact ih hw
  | unbox _ ih => intro hw; exact ih hw
  | shw _ _ _ => intro _; exact ⟨trivial, trivial⟩
  | pack hb _ _ _ _ _ => intro _; exact ⟨hb, trivial⟩
  | unpack he hi hb hn ihe ihb =>
    rename_i Δ Γ e body i b t
    intro hw
    have hbody := (ihe hw).1
    have hw' : WfCtx (i :: Δ) (body.open (.sk i) :: Γ) := by
      intro x t' hx
      cases x with
      | zero =>
        simp at hx; subst hx
        exact ⟨open_skIn (by simp [Ty.skIn]) (skIn_cons i hbody), open_noBvar (c := .sk i) (by simp [Ty.noBvar]) _⟩
      | succ x =>
        simp at hx
        obtain ⟨h1, h2⟩ := hw _ _ hx
        exact ⟨skIn_cons i h1, h2⟩
    obtain ⟨h1, h2⟩ := ihb hw'
    exact ⟨skIn_drop h1 hn, h2⟩

/-! ## Soundness -/

theorem sound : ∀ {Δ Γ e t}, Typed Δ Γ e t → ∀ (ρ : Nat → Option Ty) (env : List Val),
    WfCtx Δ Γ → EnvOK ρ Δ Γ env → ∃ v, eval ρ env e = some v ∧ HasTy v (t.substSk ρ) := by
  intro Δ Γ e t h
  induction h with
  | var hx =>
    intro ρ env _ hok
    obtain ⟨v, hv, ht⟩ := hok.vars _ _ hx
    exact ⟨v, by simp [eval, hv], ht⟩
  | num => intro ρ env _ _; exact ⟨_, rfl, .num⟩
  | bool => intro ρ env _ _; exact ⟨_, rfl, .bool⟩
  | box _ ih =>
    intro ρ env hw hok
    obtain ⟨v, hv, ht⟩ := ih ρ env hw hok
    exact ⟨.ptr v, by simp [eval, hv], .ptr ht⟩
  | unbox _ ih =>
    intro ρ env hw hok
    obtain ⟨v, hv, ht⟩ := ih ρ env hw hok
    cases ht with
    | ptr hw' => exact ⟨_, by simp [eval, hv], hw'⟩
  | shw _ hi ih =>
    intro ρ env hw hok
    obtain ⟨v, hv, ht⟩ := ih ρ env hw hok
    obtain ⟨n, hn⟩ := show_some (impl_subst hok.sks hi) _ ht
    exact ⟨.num n, by simp [eval, hv, hn], .num⟩
  | pack hb hc hcb hci _ ih =>
    rename_i body Δ c Γ e _
    intro ρ env hw hok
    obtain ⟨v, hv, ht⟩ := ih ρ env hw hok
    rw [open_subst ρ hok.rclosed] at ht
    refine ⟨.pack (c.substSk ρ) v, by simp [eval, hv], ?_⟩
    exact .pack (closed_subst hok.sks hok.rclosed hc hcb) (impl_subst hok.sks hci) ht
  | unpack he hi hb hn ihe ihb =>
    rename_i Δ Γ e body i b t
    intro ρ env hw hok
    obtain ⟨v, hv, ht⟩ := ihe ρ env hw hok
    have hbody : body.skIn Δ := (typed_wf he hw).1
    have hbn : ¬ body.hasSk i := not_hasSk_of_skIn hi hbody
    simp only [Ty.substSk] at ht
    cases ht with
    | pack hcl himpl hw' =>
      rename_i c w
      let ρ' := upd ρ i c
      have hρ' : ∀ j c', ρ' j = some c' → c'.noBvar := by
        intro j c' h
        simp only [ρ', upd] at h
        split at h
        · cases h; exact hcl.2
        · exact hok.rclosed j c' h
      have hwf : WfCtx (i :: Δ) (body.open (.sk i) :: Γ) := by
        intro x t' hx
        cases x with
        | zero =>
          simp at hx; subst hx
          exact ⟨open_skIn (by simp [Ty.skIn]) (skIn_cons i hbody), open_noBvar (c := .sk i) (by simp [Ty.noBvar]) _⟩
        | succ x =>
          simp at hx
          obtain ⟨h1, h2⟩ := hw _ _ hx
          exact ⟨skIn_cons i h1, h2⟩
      have hok' : EnvOK ρ' (i :: Δ) (body.open (.sk i) :: Γ) (w :: env) := by
        refine ⟨?_, ?_, hρ'⟩
        · intro x t' hx
          cases x with
          | zero =>
            simp at hx; subst hx
            refine ⟨w, rfl, ?_⟩
            rw [open_subst ρ' hρ', subst_upd_irrel ρ i c hbn]
            simpa [Ty.substSk, ρ', upd] using hw'
          | succ x =>
            simp at hx
            obtain ⟨v', hv', ht'⟩ := hok.vars _ _ hx
            have hn' : ¬ t'.hasSk i := not_hasSk_of_skIn hi (hw _ _ hx).1
            refine ⟨v', by simpa using hv', ?_⟩
            rw [subst_upd_irrel ρ i c hn']; exact ht'
        · intro j hj
          simp at hj
          rcases hj with rfl | hj
          · exact ⟨c, by simp [ρ', upd], hcl, himpl⟩
          · have hne : j ≠ i := fun e => hi (e ▸ hj)
            obtain ⟨c', hc', h2⟩ := hok.sks j hj
            exact ⟨c', by simp [ρ', upd, hne, hc'], h2⟩
      obtain ⟨r, hr, htr⟩ := ihb ρ' (w :: env) hwf hok'
      refine ⟨r, by simp [eval, hv, hr, ρ'], ?_⟩
      rw [subst_upd_irrel ρ i c hn] at htr
      exact htr

theorem substSk_none : ∀ (t : Ty), t.substSk (fun _ => none) = t := by
  intro t
  induction t with
  | ptr t ih => simp [Ty.substSk, ih]
  | any b ih => simp [Ty.substSk, ih]
  | _ => rfl

/-- A closed, well-typed program runs to a value of its type. -/
theorem closed_program_runs {e : Expr} {t : Ty} (h : Typed [] [] e t) :
    ∃ v, eval (fun _ => none) [] e = some v ∧ HasTy v t := by
  have := sound h (fun _ => none) [] (by intro x t hx; simp at hx)
    ⟨by intro x t hx; simp at hx, by intro i hi; simp at hi, by intro i c hc; simp at hc⟩
  rwa [substSk_none] at this

/-! ## Examples -/

/-- `Any<|S: Show| Box<S>>` holding a `Box<nat>`; opening it and calling `show`. -/
def anyShow : Ty := .any (.ptr .bvar)

def prog : Expr :=
  .unpack 0 (.pack (.ptr .bvar) .nat (.box (.num 7))) (.shw (.unbox (.var 0)))

example : Typed [] [] prog .nat := by
  refine .unpack (body := .ptr .bvar) ?_ (by simp) ?_ (by simp [Ty.hasSk])
  · exact .pack (by simp [Ty.skIn]) trivial trivial .nat (.box .num)
  · exact .shw (.unbox (.var rfl)) (.sk (by simp))

example : eval (fun _ => none) [] prog = some (.num 7) := rfl

/-- Leaking the opened value: `let Any::<T>(x) = d; x` has a type that
mentions `T`, so it is not typable at any type (`gen.any.scope`). -/
theorem escape_rejected (t : Ty) :
    ¬ Typed [] [] (.unpack 0 (.pack (.ptr .bvar) .nat (.box (.num 7))) (.var 0)) t := by
  intro h
  cases h with
  | unpack he _ hb hn =>
    cases he
    cases hb with
    | var hx =>
      simp [Ty.open] at hx
      subst hx
      exact hn (by simp [Ty.hasSk])

end AnyLean.Exist
