import AsmPlaces.AddN
import AsmPlaces.AddMul
/-! Prints the linked code of the two proved routines, for `check_bytes.py`. -/
open Asm

def name {α} [Repr α] (r : α) : String := (((toString (repr r)).splitOn ".").getLast!)

def signed (v : W64) : String := toString v.toInt

namespace Asm.X86.AddN
def adr (a : Addr Reg) : String :=
  (if a.disp = 0 then "" else signed a.disp) ++ s!"(%{name a.base}" ++
    (match a.index with | some (i, k) => s!",%{name i},{k.toNat}" | none => "") ++ ")"
def src : Src Reg → String
  | .reg r => s!"%{name r}" | .imm v => s!"${signed v}" | .mem a => adr a
def low (r : Reg) : String := "%e" ++ (name r).drop 1
def op : Op Reg (Fin 16) → String
  | .mov d s => s!"movq {src s}, %{name d}"
  | .store a s => s!"movq %{name s}, {adr a}"
  | .lea d a => s!"leaq {adr a}, %{name d}"
  | .xor32 d s => s!"xorl {low s}, {low d}"
  | .adc d s => s!"adcq {src s}, %{name d}"
  | .inc d => s!"incq %{name d}"
  | .neg d => s!"negq %{name d}"
  | _ => "?"
def mi {env : Env} : MI (A env) → String
  | .op o => op o | .jcc .ne t => s!"jne .L{t}" | .exit => "ret" | _ => "?"
end Asm.X86.AddN

namespace Asm.RiscV.AddMul
def op : Op → String
  | .li d v => s!"li {name d}, {signed v}"
  | .mv d a => s!"mv {name d}, {name a}"
  | .addi d a v => s!"addi {name d}, {name a}, {signed v}"
  | .add d a b => s!"add {name d}, {name a}, {name b}"
  | .mul d a b => s!"mul {name d}, {name a}, {name b}"
  | .mulhu d a b => s!"mulhu {name d}, {name a}, {name b}"
  | .sltu d a b => s!"sltu {name d}, {name a}, {name b}"
  | .ld d a o => s!"ld {name d}, {signed o}({name a})"
  | .sd v a o => s!"sd {name v}, {signed o}({name a})"
  | _ => "?"
def mi {env : Env} : MI (arch env) → String
  | .op o => op o | .jcc (.bne a .zero) t => s!"bnez {name a}, .L{t}" | .exit => "ret" | _ => "?"
end Asm.RiscV.AddMul

def out (l : List String) : IO Unit := do
  for (s, i) in l.zipIdx do IO.println s!".L{i}: {s}"

def main : IO Unit := do
  IO.println "# x86-64"
  out ((link (X86.AddN.body ⟨fun _ => true, fun _ => true, fun _ => true⟩)).map X86.AddN.mi)
  IO.println "# riscv64"
  out ((link (RiscV.AddMul.body ⟨fun _ => true, fun _ => true⟩)).map RiscV.AddMul.mi)
