import AsmPlaces.AddN
/-! Replays what a real processor did (`cpu_cases.c`) on the Lean model. -/
open Asm Asm.X86 Asm.X86.AddN

def env : Env := ⟨fun _ => true, fun _ => true, fun _ => true⟩

def pick : String → Option (Op Reg (Fin 16))
  | "add" => some (.add .rax (.reg .rcx)) | "adc" => some (.adc .rax (.reg .rcx))
  | "sub" => some (.sub .rax (.reg .rcx)) | "cmp" => some (.cmp .rax (.reg .rcx))
  | "xor" => some (.xor .rax (.reg .rcx)) | "xor32" => some (.xor32 .rax .rcx)
  | "inc" => some (.inc .rax) | "dec" => some (.dec .rax) | "neg" => some (.neg .rax)
  | "mul" => some (.mul (.reg .rcx)) | "mulx" => some (.mulx .rdx .rax (.reg .rcx))
  | "adcx" => some (.adcx .rax (.reg .rcx)) | "adox" => some (.adox .rax (.reg .rcx))
  | "mov" => some (.mov .rax (.reg .rcx)) | "lea" => some (.lea .rax ⟨.rax, some (.rcx, 8), 24⟩)
  | _ => none

/-- `none` if the line cannot be read, otherwise whether the model agrees. The
line does not carry the zero and sign flags on entry, so an instruction the
model says keeps them is caught only where they change. -/
def agrees (line : String) : Option Bool := do
  let [n, a, b, d, cf, of, a', d', cf', zf', sf', of', flags] := line.splitOn " " | none
  let w (x : String) : Option W64 := x.toNat?.map (BitVec.ofNat 64)
  let v ← w a; let c ← w b; let e ← w d
  let s : S := { gpr := fun r => if r = .rax then v else if r = .rcx then c else if r = .rdx then e else 0
                 vec := fun _ => 0, cf := cf = "1", zf := false, sf := false, of := of = "1", mem := fun _ => 0 }
  let t ← exec env (← pick n) s
  let keepsZS := n ∈ ["mulx", "adcx", "adox", "mov", "lea"]
  let bit (c : Char) (m : Bool) (r : String) :=
    !flags.contains c || ((c = 'z' || c = 's') && keepsZS) || m = (r = "1")
  return t.gpr .rax = (← w a') && t.gpr .rdx = (← w d') && t.gpr .rcx = c &&
    bit 'c' t.cf cf' && bit 'z' t.zf zf' && bit 's' t.sf sf' && bit 'o' t.of of'

def main (args : List String) : IO UInt32 := do
  let lines ← IO.FS.lines args.head!
  let mut bad := 0
  for l in lines do
    if agrees l ≠ some true then
      if bad < 10 then IO.println s!"DIFFERENT: {l}"
      bad := bad + 1
  IO.println s!"{lines.size} runs, {bad} different"
  return if bad = 0 then 0 else 1
