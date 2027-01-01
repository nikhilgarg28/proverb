import Proverb.Machine.ByteCuts

/-! Compare the arithmetic of `align_to` with every possible aligned
subrange. Exercise both outcomes of the byte check independently of
the address, including on an empty slice. -/

open Proverb.Machine.ByteCuts

def main : IO Unit := do
  let mut nchecked := 0
  for (sizeA, sizeB, align) in [(1, 2, 2), (1, 4, 4), (1, 8, 8), (1, 16, 16), (2, 4, 4),
      (3, 4, 4), (6, 8, 8), (3, 6, 2), (4, 3, 1), (8, 4, 4), (0, 8, 8)] do
    for offset in [:16] do
      let addr := 32 + offset
      for n in [:50] do
        let r := cut addr sizeA sizeB align n
        let mut best := 0
        for i in [:n] do
          if (addr + i * sizeA) % align = 0 then
            for k in [:n - i + 1] do
              let width := k * sizeA
              if width % sizeB = 0 then best := max best (width / sizeB)
        unless r.count == best && r.before + r.span + r.after == n && r.span * sizeA == r.count * sizeB do
          throw (IO.userError s!"incorrect cut {addr}/{n}/{sizeA}/{sizeB}/{align}: {repr r} vs {best}")
        let bs := List.replicate (n * sizeA) (Proverb.Machine.AByte.data 7)
        let expected := if sizeA != 0 && addr % align == 0 && bs.length % sizeB = 0 then some (bs.length / sizeB) else none
        unless tryRun addr bs sizeA sizeB align (fun _ => true) == expected &&
            tryRun addr bs sizeA sizeB align (fun _ => false) == none &&
            tryRun addr bs sizeA 0 align (fun _ => true) == none do
          throw (IO.userError s!"incorrect test {addr}/{n}/{sizeA}/{sizeB}/{align}")
        nchecked := nchecked + 1
  IO.println s!"{nchecked} cuts, {nchecked * 3} checks"
