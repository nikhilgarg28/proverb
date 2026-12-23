import Proverb.CoreSpec.Kernel

/-!
# Pointers in the model's logic

`Ptr T` is a core type (`core.syntax.types`): a non-null pointer, `Copy` and
plain. The core has no form that reads or writes through one; memory is
reached by trusted calls whose contracts name memory permissions
(`mem.trusted`), which `std` declares. What the core needs from the logic is
only a pointer's snapshot.

The snapshot of `Ptr T` is `Ptr T`, an opaque family, with `Ptr.addr`, its
address (`mem.model`: `Addr` is opaque), and `Ptr.unknown`, some value of
each, which stands for a pointer the logic says nothing of (`static.mut.block`).
All three come from one opaque tuple, so nothing about them is known beyond
their types: two pointers' snapshots are equal only when a proof says so. The
cell identity of `mem.cell.identity` is not modelled yet; it joins the memory
permissions when `std::mem` is checked here.
-/
namespace Proverb.CoreSpec.Kernel.Pointers
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- `Σ' (x : A), B`, where `B` may name `x` as bound 0. -/
structure Pair where
  levels : List Nat
  A : KTerm
  B : KTerm

namespace Pair

def at_ (p : Pair) (head : String) : KTerm :=
  .app (.app (.constant head p.levels) p.A) (.lam p.A p.B)

def type (p : Pair) : KTerm := p.at_ "PSigma"
def intro (p : Pair) (x y : KTerm) : KTerm := .app (.app (p.at_ "PSigma.mk") x) y
def fst (p : Pair) (t : KTerm) : KTerm := .app (p.at_ "PSigma.fst") t
def snd (p : Pair) (t : KTerm) : KTerm := .app (p.at_ "PSigma.snd") t

end Pair

def addr : KTerm := .constant "Addr" []

/-- `Σ' (A : Type), A` -/
def addrPair : Pair := { levels := [2, 1], A := .sort 1, B := .bound 0 }

/-- A type of which nothing is known but that it has a value, opaque. -/
def addrModelDefinition : ProofKernel.Definition :=
  { name := "Addr.model", type := addrPair.type
    value := addrPair.intro (.constant "Nat" []) (.nat "0"), opaqueBody := true }

/-- `Addr` -/
def addrDefinition : ProofKernel.Definition :=
  { name := "Addr", type := .sort 1, value := addrPair.fst (.constant "Addr.model" []) }

/-- `(T : Type) → P T → Addr` -/
def addrOf (P : KTerm → KTerm) : KTerm := .pi (.sort 1) (.pi (P (.bound 0)) addr)

/-- `(T : Type) → P T` -/
def someOf (P : KTerm → KTerm) : KTerm := .pi (.sort 1) (P (.bound 0))

/-- The pointer family's address and values: `Σ' (_ : (T : Type) → P T → Addr),
(T : Type) → P T`, for `P` as it stands under the binder of `T`. -/
def partsPair (P : Nat → KTerm → KTerm) : Pair :=
  { levels := [2, 2], A := addrOf (P 1), B := someOf (P 2) }

/-- `Σ' (P : Type → Type)`, and its parts. -/
def modelPair : Pair :=
  { levels := [2, 2], A := .pi (.sort 1) (.sort 1), B := (partsPair fun n T => .app (.bound n) T).type }

/-- The pointer family with its address and values, opaque. -/
def modelDefinition : ProofKernel.Definition :=
  { name := "Ptr.model", type := modelPair.type
    value := modelPair.intro (.lam (.sort 1) addr) <|
      (partsPair fun _ _ => addr).intro (.lam (.sort 1) (.lam addr (.bound 0)))
        (.lam (.sort 1) (addrPair.snd (.constant "Addr.model" [])))
    opaqueBody := true }

/-- `Ptr T` -/
def ptr (T : KTerm) : KTerm := .app (.constant "Ptr" []) T

def ptrDefinition : ProofKernel.Definition :=
  { name := "Ptr", type := .pi (.sort 1) (.sort 1), value := modelPair.fst (.constant "Ptr.model" []) }

/-- The parts of `Ptr`. -/
def parts : KTerm := modelPair.snd (.constant "Ptr.model" [])

def ptrAddrDefinition : ProofKernel.Definition :=
  { name := "Ptr.addr", type := addrOf ptr, value := (partsPair fun _ => ptr).fst parts }

def ptrUnknownDefinition : ProofKernel.Definition :=
  { name := "Ptr.unknown", type := someOf ptr, value := (partsPair fun _ => ptr).snd parts }

/-- A program with the pointer family. -/
def withPointers (P : Program) : Program :=
  { P with
    definitions := [addrModelDefinition, addrDefinition, modelDefinition, ptrDefinition,
      ptrAddrDefinition, ptrUnknownDefinition] ++ P.definitions }

end Proverb.CoreSpec.Kernel.Pointers
