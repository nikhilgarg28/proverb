import Proverb.CoreSpec.Kernel

/-!
# Pointers in the model's logic

`Ptr T` is a core type (`core.syntax.types`): a non-null pointer, `Copy` and
plain. The core has no form that reads or writes through one; memory is
reached by trusted calls whose contracts name memory permissions
(`mem.trusted`), which `std` declares. What the core needs from the logic is
only a pointer's snapshot.

The logic has one type of pointers, `Ptr`: the snapshot of a `Ptr T` is of
that type for every `T` (`core.check.snapshot.ptr`). The source types check
the target, which is no part of the value. `Ptr` is opaque, and so is
`Ptr.addr`, a pointer's address (`mem.model`: `Addr` is opaque). Both come
from one opaque pair, so nothing about them is known beyond their types: two
pointers' snapshots are equal only when a proof says so. The cell identity of
`mem.cell.identity` is not modelled yet; it joins the memory permissions when
`std::mem` is checked here.
-/
namespace Proverb.CoreSpec.Kernel.Pointers
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- `Addr`: opaque. -/
def addrDefinition : ProofKernel.Definition :=
  { name := "Addr", type := .sort 1, value := .constant "Nat" [], opaqueBody := true }

/-- `Σ' (P : Type), P → Addr`, opaque: the type of pointers and the address
of one. -/
def modelDefinition : ProofKernel.Definition :=
  let addrOf : KTerm := .lam (.sort 1) (.pi (.bound 0) (.constant "Addr" []))
  { name := "Ptr.model"
    type := .app (.app (.constant "PSigma" [2, 1]) (.sort 1)) addrOf
    value := .app (.app (.app (.app (.constant "PSigma.mk" [2, 1]) (.sort 1)) addrOf)
      (.constant "Addr" [])) (.lam (.constant "Addr" []) (.bound 0))
    opaqueBody := true }

def ptrDefinition : ProofKernel.Definition :=
  let addrOf : KTerm := .lam (.sort 1) (.pi (.bound 0) (.constant "Addr" []))
  { name := "Ptr", type := .sort 1
    value := .app (.app (.app (.constant "PSigma.fst" [2, 1]) (.sort 1)) addrOf)
      (.constant "Ptr.model" []) }

def ptrAddrDefinition : ProofKernel.Definition :=
  let addrOf : KTerm := .lam (.sort 1) (.pi (.bound 0) (.constant "Addr" []))
  { name := "Ptr.addr"
    type := .pi (.constant "Ptr" []) (.constant "Addr" [])
    value := .app (.app (.app (.constant "PSigma.snd" [2, 1]) (.sort 1)) addrOf)
      (.constant "Ptr.model" []) }

/-- One unknown machine address per allocation. It has no inverse:
different allocations can reuse an address (mem.addr). -/
def baseDefinition : ProofKernel.Definition :=
  let nat : KTerm := .constant "Nat" []
  { name := "Ptr.base", type := .pi nat nat, value := .lam nat (.bound 0), opaqueBody := true }

/-- `Ptr.virtual : Ptr → u64`, opaque. It is no part of the pointer family: a
program with the library defines it from the library's address function
(`mem.addr`), and a program of the core alone declares this one. -/
def virtualDefinition : ProofKernel.Definition :=
  let parts : List KTerm := [.constant "Nat" [], .constant (fitsName 64 false) []]
  let u64 := kapps (.constant "PSigma" [1, 0]) parts
  { name := "Ptr.virtual"
    type := .pi (.constant "Ptr" []) u64
    value := .lam (.constant "Ptr" [])
      (kapps (.constant "PSigma.mk" [1, 0]) (parts ++ [.nat "0", numeralLe 0 (2 ^ 64 - 1)]))
    opaqueBody := true }

/-- What a way of a struct's field is built from (`core.place.offset`):
`Offset.field max shape layout` adds a field to a shape, and `Offset.of shape k`
is the offset of field `k`. Opaque: nothing evaluates an offset. -/
def offsetDefinitions : List ProofKernel.Definition :=
  let nat : KTerm := .constant "Nat" []
  let layout (max : KTerm) : KTerm := .app (.constant "Layout" []) max
  [{ name := "Offset.field"
     type := .pi nat (.pi nat (.pi (layout (.bound 1)) nat))
     value := .lam nat (.lam nat (.lam (layout (.bound 1)) (.nat "0")))
     opaqueBody := true },
   { name := "Offset.of"
     type := .pi nat (.pi nat nat)
     value := .lam nat (.lam nat (.nat "0"))
     opaqueBody := true }]

/-- A program with the pointer family. -/
def withPointers (P : Program) : Program :=
  { P with
    definitions := [addrDefinition, modelDefinition, ptrDefinition, ptrAddrDefinition, baseDefinition] ++ offsetDefinitions ++
      P.definitions }

end Proverb.CoreSpec.Kernel.Pointers
