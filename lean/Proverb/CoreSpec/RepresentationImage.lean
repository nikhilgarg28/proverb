import Proverb.CoreSpec.ProtectedMove

/-!
A move of two decomposable records. The representation proof must apply
to every image admitted by the machine, including images with different
padding. The layout guard covers uninhabited branches and array elements
even when no value of the element occurs in the actual image.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

/-- Layout of a pointer does not depend on what it points to. An enum
payload counts as a struct in its own right. -/
def components (P : Program) (t : Ty) : Option (List Ty) := do
  match t with
  | .array elem _ => return [elem]
  | .tuple elements _ => return elements
  | .named name .. =>
    if let some variants := variantsOf P t then
      let d ← P.enums.find? (·.name == name)
      return d.tag.toList ++ variants.map (fun v => .tuple v.2 [])
    return (← fieldsOf P t).map Prod.snd
  | .int .. | .bool | .char | .float .. | .ptr .. | .logical (.ty _) _ => return []
  | .never | .const .. | .any .. | .slice .. | .str | .fnPtr .. | .externFn ..
  | .logical .. | .param .. | .assoc .. => none

/-- A finite derivation bounds the depth. Refuse symbolic or incomplete
layouts here, and do not use a fallback size. -/
def fitsAt (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel+1, t =>
    match Storage.bytesOf P t, components P t with
    | .ok (n,_), some children => decide (n ≤ P.maxSize) && children.all (fitsAt P fuel)
    | _, _ => false

theorem fitsAt_iff (P : Program) (fuel : Nat) (t : Ty) :
    fitsAt P (fuel+1) t = true ↔
    ∃ n a children, Storage.bytesOf P t = .ok (n,a) ∧ n ≤ P.maxSize ∧
      components P t = some children ∧ ∀ u ∈ children, fitsAt P fuel u = true := by
  cases e : Storage.bytesOf P t with
  | error msg => simp [fitsAt, e]
  | ok pair =>
    obtain ⟨n,a⟩ := pair
    cases g : components P t <;> simp [fitsAt, e, g, List.all_eq_true]

theorem zero_array_needs_element (P : Program) (fuel : Nat) (t : Ty)
    (ok : fitsAt P (fuel+1) (.array t (.lit 0)) = true) : fitsAt P fuel t = true := by
  obtain ⟨_,_,cs,_,_,eq,sub⟩ := (fitsAt_iff _ _ _).mp ok
  have : [t] = cs := Option.some.inj eq
  exact sub t (by rw [← this]; simp)

variable {S : Setting} {P : Program} {D : Type}

/-- Bind each endpoint to the same compiler translation, caller and
target. Ghost data comes from the value, never from an arbitrary cell. -/
structure Endpoint (P : Program) (S : Setting) (D : Type) (lower : Ty → S.Vs.Ty)
    (caller : Option String) where
  ty : Ty
  val : S.Vs.V
  fits : ∃ fuel, fitsAt P fuel ty = true
  layout : Storage.bytesOf P ty = .ok (S.Vs.size (lower ty), S.Vs.align (lower ty))
  repr : Realizes P S D ty val
  plan : List (Nat × Ty)
  checked : record P caller ty = some plan

variable {lower : Ty → S.Vs.Ty} {caller : Option String}
    {x y z : Endpoint P S D lower caller}

def Endpoint.admits (x : Endpoint P S D lower caller) (bs : List AByte) : Prop :=
  S.Vs.decode (lower x.ty) bs (S.Vs.ghost x.val) = some x.val

structure Transport (x y : Endpoint P S D lower caller) : Prop where
  typed : S.Vs.hasTy x.val (lower x.ty)
  extent : S.Vs.size (lower x.ty) = S.Vs.size (lower y.ty)
  accepts : ∀ bs, x.admits bs → y.admits bs
  parts : issued x.repr.read x.plan = issued y.repr.read y.plan

theorem Transport.trans (h : Transport x y) (k : Transport y z) : Transport x z :=
  ⟨h.typed, h.extent.trans k.extent, fun bs ok => k.accepts bs (h.accepts bs ok), h.parts.trans k.parts⟩

/-- Target typing follows from realization. A common encoded byte list
alone would be insufficient for the converse direction. -/
theorem Transport.read (h : Transport x y) : y.admits (S.Vs.encode x.val) :=
  h.accepts _ (S.Vs.roundtrip _ _ h.typed)

theorem Transport.target (h : Transport x y) : S.Vs.hasTy y.val (lower y.ty) :=
  S.Vs.decode_ty _ _ _ _ h.read

theorem Transport.unique (h : Transport x y) (k : Transport x z)
    (ty : y.ty = z.ty) (recordEq : S.Vs.ghost y.val = S.Vs.ghost z.val) : y.val = z.val := by
  have read := h.read
  unfold Endpoint.admits at read
  rw [ty,recordEq] at read
  exact Option.some.inj (read.symm.trans k.read)

/-- Frame preservation is derived from the *issued* field comparison,
without an extra premise equating the whole-record holdings. -/
theorem Transport.consume (h : Transport x y) (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost x.val)) frame⟩) :
    S.Vs.hasTy y.val (lower y.ty) ∧
    Inv S ⟨mem, join (S.gst (S.Vs.ghost y.val)) frame⟩ ∧
    (allFields x.repr.read 0 x.repr.fields).flatMap Occurrence.duties =
      (allFields y.repr.read 0 y.repr.fields).flatMap Occurrence.duties :=
  ⟨h.target, move x.repr y.repr x.checked y.checked h.parts mem frame inv⟩

/-- Internal form of a by-value request. A direct target uses equality.
A structural call uses same_parts. Neither requires a choice operator. -/
def Request (x : Endpoint P S D lower caller) (t : Ty) (post : S.Vs.V → Prop) : Prop :=
  ∃ y : Endpoint P S D lower caller, y.ty = t ∧ Transport x y ∧ post y.val ∧
    ∀ z, post z → y.val = z

theorem request_exact (h : Transport x y) : Request x y.ty (fun v => v = y.val) :=
  ⟨y, rfl, h, rfl, fun _ e => e.symm⟩

/-- Eliminate the existential only to a proposition. The logical value
is unique. The runtime can retain every byte of the actual input. -/
theorem Request.consume {t : Ty} {post : S.Vs.V → Prop} (req : Request x t post)
    (mem : Mem S.Vs) (frame : Holding S.F) (bs : List AByte) (actual : x.admits bs)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost x.val)) frame⟩) :
    ∃ v, post v ∧ S.Vs.hasTy v (lower t) ∧
      S.Vs.decode (lower t) bs (S.Vs.ghost v) = some v ∧
      Inv S ⟨mem, join (S.gst (S.Vs.ghost v)) frame⟩ ∧ ∀ z, post z → v = z := by
  obtain ⟨y,rfl,h,spec,unique⟩ := req
  exact ⟨y.val,spec,h.target,h.accepts bs actual,(h.consume mem frame inv).2.1,unique⟩

end Proverb.CoreSpec.Kernel.Protection
