import Proverb.CoreSpec.Kernel

/-!
# Pointers in the model's logic

`Ptr T` is a core type (`core.syntax.types`): a non-null pointer, `Copy` and
plain. The core has no form that reads or writes through one; memory is
reached by trusted calls whose contracts name memory permissions
(`mem.trusted`), which `std` declares. What the core needs from the logic is
only a pointer's snapshot.

The snapshot of `Ptr T` exposes both an opaque placement (`Ptr.addr`,
`mem.model`) and an opaque cell identity (`Ptr.cell`, `mem.cell.identity`).
Copying a pointer preserves both observations. A proof of equal addresses
alone never gives equality of cell identities or authority to read.
-/
namespace Proverb.CoreSpec.Kernel.Pointers
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- Like the private key of Asset, these are logical library types.
The checker compares the source declarations and keeps their keys
opaque. Neither key is a numeric description of a runtime pointer. -/
def observationType (name : String) : ProofKernel.Inductive :=
  { name, params := 0, type := .sort 1
    ctors := [{ name := name ++ ".mk"
                type := .pi (.constant "Nat" []) (.constant name []) }] }

private def family : KTerm := .pi (.sort 1) (.sort 1)
private def addr : KTerm := .constant "Addr" []
private def cell : KTerm := .constant "CellId" []

/-- The two observations are independent. There is no map from an
address to a cell and no constructor of a pointer in the logic. -/
private def observations (op : String) : KTerm :=
  .app (.app (.constant op [1, 1]) addr) (.lam addr cell)

private def view : KTerm :=
  .pi (.sort 1) (.pi (.app (.bound 1) (.bound 0)) (observations "PSigma"))

private def modelPair (op : String) : KTerm :=
  .app (.app (.constant op [2, 2]) family) (.lam family view)

/-- One opaque package provides the pointer family and its observations.
The witness only demonstrates that this interface is inhabited. -/
def modelDefinition : ProofKernel.Definition :=
  let pair := observations "PSigma"
  { name := "Ptr.model"
    type := modelPair "PSigma"
    value := .app (.app (modelPair "PSigma.mk") (.lam (.sort 1) pair))
      (.lam (.sort 1) (.lam pair (.bound 0)))
    opaqueBody := true }

def ptrDefinition : ProofKernel.Definition :=
  { name := "Ptr", type := family
    value := .app (modelPair "PSigma.fst") (.constant "Ptr.model" []) }

private def projection (name op : String) (result : KTerm) : ProofKernel.Definition :=
  let ptr : KTerm := .app (.constant "Ptr" []) (.bound 0)
  let get : KTerm := .app (modelPair "PSigma.snd") (.constant "Ptr.model" [])
  { name, type := .pi (.sort 1) (.pi ptr result)
    value := .lam (.sort 1) (.lam ptr
      (.app (observations op) (.app (.app get (.bound 1)) (.bound 0)))) }

def ptrAddrDefinition := projection "Ptr.addr" "PSigma.fst" addr
def ptrCellDefinition := projection "Ptr.cell" "PSigma.snd" cell

/-- A program with the pointer family. -/
def withPointers (P : Program) : Program :=
  { P with
    inductives := observationType "Addr" :: observationType "CellId" :: P.inductives
    reserved := "Addr" :: "CellId" :: P.reserved
    definitions := [modelDefinition, ptrDefinition,
      ptrAddrDefinition, ptrCellDefinition] ++ P.definitions }

end Proverb.CoreSpec.Kernel.Pointers
