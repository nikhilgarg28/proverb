/-
The checker of fiber frames on small functions: some that it accepts, and
variants that each break one condition.

Slots: `n` is 0, `a` is 1, `b` is 2, and the link is 9.
-/
import Proverb.FiberFrame
open Proverb.FiberFrame

private def tbl (rows : List (List Nat)) : Nat → List Nat := fun pc => rows.getD pc []

private def n : Slot := 0
private def a : Slot := 1
private def b : Slot := 2
/-- The link: 8 bytes at the start of the frame. -/
private def k : Slot := 9

/-- Certificates list the other slots; the link is live throughout. -/
private def live (rows : List (List Nat)) : Nat → List Nat := fun pc => k :: tbl rows pc

private def sizes : Slot → Nat := fun s => if s = a then 4 else if s = b then 2 else if s = k then 8 else 1

/-- A loop with two waits. The buffer `a` is lent across the first wait and
`b` across the second; `n` is live across both. -/
private def twoWaits : Fn where
  size := sizes
  link := k
  params := [0]
  code := [
    .store n 0 [0],     --  0
    .scope a,         --  1
    .lend a,          --  2
    .call 1 100 [],   --  3  first wait
    .load 2 a 0,      --  4
    .scope a,         --  5  `a` ends
    .scope b,         --  6
    .store b 0 [2],     --  7
    .lend b,          --  8
    .call 3 101 [],   --  9  second wait
    .load 4 b 0,      -- 10
    .scope b,         -- 11  `b` ends
    .load 5 n 0,      -- 12
    .br 5 1 14,       -- 13
    .ret 5 ]          -- 14

private def twoWaitsCert : Cert where
  liveR := tbl [[0], [], [], [], [], [2], [2], [2], [], [], [], [], [], [5], [5]]
  liveS := live [[], [n], [n, a], [n, a], [n, a], [n], [n], [n, b], [n, b], [n, b],
                [n, b], [n], [n], [n], []]
  lent := tbl [[], [], [], [a], [a], [a], [], [], [], [b], [b], [b], [], [], []]

/-- `a` and `b` share bytes 9 and 10, and the extent at each call covers
only what is live across it: 13 bytes at the first wait, 11 at the second. -/
private def shared : Layout where
  off := fun s => if s = k then 0 else if s = n then 8 else 9
  extent := fun pc => if pc = 3 then 13 else 11

example : check twoWaits shared twoWaitsCert = true := by decide

-- The theorem applies to it.
example (ρ : RState) (σ σ' : LState) (labs : List Label)
    (hρ : ρ.pc = 0) (hσ : σ.pc = 0) (hρl : ρ.lent = []) (hσl : σ.lent = [])
    (hp : ∀ r ∈ twoWaits.params, ρ.regs r = σ.regs r)
    (hk : ∀ i, i < 8 → ρ.slots k i = σ.mem i)
    (run : LRun twoWaits shared σ labs σ') : ∃ ρ', RRun twoWaits ρ labs ρ' :=
  sound (C := twoWaitsCert) (check_sound (by decide)) ρ σ σ' labs hρ hσ hρl hσl hp hk run

-- L2 at a store: `b` on top of `n`, which is live when `b` is written.
example : check twoWaits { shared with off := fun s => if s = k then 0 else if s = a then 9 else 8 }
    twoWaitsCert = false := by decide

-- L2 at a call: `a` on top of `n`. Nothing in this function writes `a`, but
-- the callee of the first wait may.
example : check twoWaits { shared with off := fun s => if s = k then 0 else if s = b then 9 else 8 }
    twoWaitsCert = false := by decide

/-- As `twoWaits`, but `b` is not read after the second wait. -/
private def unread : Fn :=
  { twoWaits with code := twoWaits.code.set 10 (.const 4 0) }

private def unreadCert : Cert :=
  { twoWaitsCert with
    liveS := live [[], [n], [n, a], [n, a], [n, a], [n], [n], [n, b], [n, b], [n, b],
                  [n], [n], [n], [n], []] }

example : check unread shared unreadCert = true := by decide

-- L3: a lent slot lies below the extent even when this function does not
-- read it afterwards.
example : check unread { shared with extent := fun pc => if pc = 3 then 13 else 10 }
    unreadCert = false := by decide

-- L1: a lent slot is live at the call. This certificate leaves `b` out.
example : check unread shared
    { unreadCert with
      liveS := live [[], [n], [n, a], [n, a], [n, a], [n], [n], [n], [n], [n],
                    [n], [n], [n], [n], []] } = false := by decide

-- A certificate that says a lent slot is not lent.
example : check twoWaits shared
    { twoWaitsCert with lent := tbl [] } = false := by decide

/-- `a` never ends, so it may still be lent at the second wait. -/
private def noEnd : Fn :=
  { twoWaits with code := twoWaits.code.set 5 (.const 9 0) }

private def noEndCert : Cert :=
  { twoWaitsCert with
    liveS := live [[], [n], [n, a], [n, a], [n, a], [n, a], [n, a], [n, a, b], [n, a, b],
                  [n, a, b], [n, a, b], [n, a], [n, a], [n, a], []]
    lent := tbl [[], [a], [], [a], [a], [a], [a], [a], [a], [a, b], [a, b], [a, b], [a],
                 [a], [a]] }

-- C15: a slot whose address was taken is live at every later call in its
-- scope, so `a` and `b` cannot share bytes.
example : check noEnd shared noEndCert = false := by decide

-- With `b` after `a` it passes, at the cost of two bytes.
example : check noEnd
    { off := fun s => if s = k then 0 else if s = n then 8 else if s = a then 9 else 13,
      extent := fun _ => 15 }
    noEndCert = true := by decide

/-- B1: register 2 is read after the second wait. -/
private def acrossCall : Fn :=
  { twoWaits with code := twoWaits.code.set 12 (.add 5 2 2) }

example : check acrossCall shared
    { twoWaitsCert with
      liveR := tbl [[0], [], [], [], [], [2], [2], [2], [2], [2], [2], [2], [2], [5], [5]] }
    = false := by decide

-- The same certificate without the claim fails where register 2 is read.
example : check acrossCall shared twoWaitsCert = false := by decide

/-- Two one-byte slots, each live across one call and neither across both,
but both live between the calls. -/
private def between : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [
    .store 0 0 [0],     -- 0
    .call 1 100 [],   -- 1  slot 0 is live across this call
    .load 2 0 0,      -- 2
    .store 1 0 [2],     -- 3  slot 1 is written while slot 0 is live
    .load 3 0 0,      -- 4
    .call 4 101 [],   -- 5  slot 1 is live across this call
    .load 5 1 0,      -- 6
    .ret 5 ]          -- 7

private def betweenCert : Cert where
  liveR := tbl [[0], [], [], [2], [], [], [], [5]]
  liveS := live [[], [0], [0], [0], [0, 1], [1], [1], []]
  lent := tbl []

-- No call has both slots live across it, yet they may not share a byte:
-- the store at 3 would destroy slot 0 before the load at 4.
example : check between { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 } betweenCert = false := by
  decide

example : check between { off := fun s => if s = k then 0 else 8 + s, extent := fun _ => 10 } betweenCert = true := by
  decide

-- L3: slot 1 is live across the second call and lies past its extent.
example : check between { off := fun s => if s = k then 0 else 8 + s, extent := fun _ => 9 } betweenCert = false := by
  decide

-- A slot read before it is written or given a scope.
example : check { size := fun s => if s = k then 8 else 1, link := k, params := [], code := [.load 0 0 0, .ret 0] }
    { off := fun _ => 0, extent := fun _ => 0 }
    { liveR := tbl [[], [0]], liveS := live [[0], []], lent := tbl [] } = false := by decide

-- The link lies at the start, and no variable that is written shares a byte
-- with it: `n` at byte 0 would send the return to an address of its own.
example : check twoWaits { shared with off := fun s => if s = k then 0 else if s = n then 0 else 9 }
    twoWaitsCert = false := by decide

example : check twoWaits { shared with off := fun s => if s = k then 1 else if s = n then 0 else 9 }
    twoWaitsCert = false := by decide

/-- `key` is read for the last time at 3 and `tag` is written at 4. The call
at 5 can't wait, but it writes `key`. `tag` is read after the wait at 7. -/
private def wiped : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [
    .store 0 0 [0],   -- 0  `key`
    .lend 0,          -- 1
    .call 1 100 [],   -- 2
    .load 2 0 0,      -- 3
    .store 1 0 [2],   -- 4  `tag`
    .plain 3 101 [],  -- 5  wipes `key`
    .scope 0,         -- 6
    .call 4 102 [],   -- 7
    .load 5 1 0,      -- 8
    .ret 5 ]          -- 9

private def wipedCert : Cert where
  liveR := tbl [[0], [], [], [], [2], [], [], [], [], [5]]
  liveS := live [[], [0], [0], [0], [0], [0, 1], [1], [1], [1], []]
  lent := tbl [[], [], [0], [0], [0], [0], [0], [], [], []]

example : check wiped { off := fun s => if s = k then 0 else 8 + s, extent := fun _ => 10 }
    wipedCert = true := by decide

-- On the same byte the wipe would destroy `tag`, with whatever certificate:
-- this one is honest, and the next leaves `key` out where it is dead but lent.
example : check wiped { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    wipedCert = false := by decide

example : check wiped { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    { wipedCert with liveS := live [[], [0], [0], [0], [], [1], [1], [1], [1], []] }
    = false := by decide

/-- A register keeps its value across a call that can't wait. -/
private def kept (wait : Bool) : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [if wait then .call 1 100 [] else .plain 1 100 [], .add 2 0 1, .ret 2]

private def keptCert : Cert where
  liveR := tbl [[0], [0, 1], [2]]
  liveS := live []
  lent := tbl []

private def onlyLink : Layout := { off := fun _ => 0, extent := fun _ => 8 }

example : check (kept false) onlyLink keptCert = true := by decide
example : check (kept true) onlyLink keptCert = false := by decide

/-- A value of four bytes, written at once or only half. -/
private def word (as : List Reg) : Fn where
  size := fun s => if s = k then 8 else 4
  link := k
  params := [0, 1, 2, 3]
  code := [.store 0 0 as, .call 4 100 [], .load 5 0 3, .ret 5]

private def wordCert : Cert where
  liveR := tbl [[0, 1, 2, 3], [], [], [5]]
  liveS := live [[], [0], [0], []]
  lent := tbl []

private def wordAt : Layout := { off := fun s => if s = k then 0 else 8, extent := fun _ => 12 }

example : check (word [0, 1, 2, 3]) wordAt wordCert = true := by decide
example : check (word [0, 1]) wordAt wordCert = false := by decide

-- A store past the end of its slot.
example : check (word [0, 1, 2, 3, 3]) wordAt wordCert = false := by decide

/-- `y` is stored on the bytes of `x`, whose address is out. -/
private def through : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [.store 0 0 [0], .lend 0, .store 1 0 [0], .load 2 1 0, .call 3 100 [], .ret 3]

-- L1: the callee reads `x`, so `x` is live at the call.
example : check through { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    { liveR := tbl [[0], [0], [0], [], [], [3]],
      liveS := live [[], [], [], [1], [], []],
      lent := tbl [[], [], [0], [0], [0], [0]] } = false := by decide

/-- Two slots are lent to the same call, and nothing reads them afterwards. -/
private def argAndResult : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [.store 0 0 [0], .lend 0, .scope 1, .lend 1, .call 1 100 [], .ret 1]

private def argAndResultCert : Cert where
  liveR := tbl [[0], [], [], [], [], [1]]
  liveS := live [[], [0], [0], [0, 1], [0, 1], []]
  lent := tbl [[], [], [0], [0], [0, 1], [0, 1]]

example : check argAndResult { off := fun s => if s = k then 0 else 8 + s, extent := fun _ => 10 }
    argAndResultCert = true := by decide

-- L4: on one byte the callee would write its result over its argument.
example : check argAndResult { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    argAndResultCert = false := by decide

/-- `buf` is lent to a call that waits, and is read when its loan is over. -/
private def filled : Fn where
  size := fun s => if s = k then 8 else 1
  link := k
  params := [0]
  code := [
    .scope 0,         -- 0  `buf`
    .lend 0,          -- 1
    .call 1 100 [],   -- 2  fills it
    .unlend 0,        -- 3
    .const 2 7,       -- 4
    .store 1 0 [2],   -- 5  `other`
    .load 3 0 0,      -- 6  reads `buf`
    .load 4 1 0,      -- 7
    .add 5 3 4,       -- 8
    .ret 5 ]          -- 9

private def filledCert (b : List Nat) : Cert where
  liveR := tbl [[], [], [], [], [], [2], [], [3], [3, 4], [5]]
  liveS := live [[], [0], [0], b, b, b, 1 :: b, [1], [], []]
  lent := tbl [[], [], [0], [0], [], [], [], [], [], []]

example : check filled { off := fun s => if s = k then 0 else 8 + s, extent := fun _ => 9 }
    (filledCert [0]) = true := by decide

-- The contents outlive the loan, so `other` can't have the byte.
example : check filled { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    (filledCert [0]) = false := by decide

-- Nor may the certificate say that they don't.
example : check filled { off := fun s => if s = k then 0 else 8, extent := fun _ => 9 }
    (filledCert []) = false := by decide
