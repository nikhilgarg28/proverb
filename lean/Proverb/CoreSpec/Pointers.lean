import Proverb.CoreSpec.Kernel

/-!
# Pointers in the model's logic

`Ptr T` is a core type (`core.syntax.types`): a non-null pointer, `Copy` and
plain. The core has no form that reads or writes through one; memory is
reached by trusted calls whose contracts name memory permissions
(`mem.trusted`), which `std` declares. What the core needs from the logic is
only a pointer's snapshot.

The snapshot of `Ptr T` is `Ptr T`, an opaque family, with `Ptr.addr`, its
address (`mem.model`: `Addr` is opaque). Both come from one opaque pair, so
nothing about them is known beyond their types: two pointers' snapshots are
equal only when a proof says so. The cell identity of `mem.cell.identity`
is not modelled yet; it joins the memory permissions when `std::mem` is
checked here.
-/
namespace Proverb.CoreSpec.Kernel.Pointers
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- `Addr`: opaque. -/
def addrDefinition : ProofKernel.Definition :=
  { name := "Addr", type := .sort 1, value := .constant "Nat" [], opaqueBody := true }

/-- `Σ' (P : Type → Type), (T : Type) → P T → Addr`, opaque: the pointer
family and its address. -/
def modelDefinition : ProofKernel.Definition :=
  let family : KTerm := .pi (.sort 1) (.sort 1)
  let addrOf : KTerm := .pi (.sort 1) (.pi (.app (.bound 1) (.bound 0)) (.constant "Addr" []))
  { name := "Ptr.model"
    type := .app (.app (.constant "PSigma" [2, 2]) family) (.lam family addrOf)
    value := .app (.app (.app (.app (.constant "PSigma.mk" [2, 2]) family) (.lam family addrOf))
      (.lam (.sort 1) (.constant "Addr" []))) (.lam (.sort 1) (.lam (.constant "Addr" []) (.bound 0)))
    opaqueBody := true }

def ptrDefinition : ProofKernel.Definition :=
  let family : KTerm := .pi (.sort 1) (.sort 1)
  let addrOf : KTerm := .pi (.sort 1) (.pi (.app (.bound 1) (.bound 0)) (.constant "Addr" []))
  { name := "Ptr", type := family
    value := .app (.app (.app (.constant "PSigma.fst" [2, 2]) family) (.lam family addrOf))
      (.constant "Ptr.model" []) }

def ptrAddrDefinition : ProofKernel.Definition :=
  let family : KTerm := .pi (.sort 1) (.sort 1)
  let addrOf : KTerm := .pi (.sort 1) (.pi (.app (.bound 1) (.bound 0)) (.constant "Addr" []))
  { name := "Ptr.addr"
    type := .pi (.sort 1) (.pi (.app (.constant "Ptr" []) (.bound 0)) (.constant "Addr" []))
    value := .app (.app (.app (.constant "PSigma.snd" [2, 2]) family) (.lam family addrOf))
      (.constant "Ptr.model" []) }

/-- A program with the pointer family. -/
def withPointers (P : Program) : Program :=
  { P with
    definitions := [addrDefinition, modelDefinition, ptrDefinition, ptrAddrDefinition] ++
      P.definitions }

end Proverb.CoreSpec.Kernel.Pointers
