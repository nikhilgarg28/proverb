/-
The record layout checker on small functions: one the checker accepts, and
variants of it that each break one condition.

Slots: `n` is 0, `a` is 1, `b` is 2.
-/
import Proverb.SplitStack
open Proverb.SplitStack

private def tbl (rows : List (List Nat)) : Nat → List Nat := fun pc => rows.getD pc []

private def n : Slot := 0
private def a : Slot := 1
private def b : Slot := 2

private def sizes : Slot → Nat := fun s => if s = a then 4 else if s = b then 2 else 1

/-- A loop with two waits. The buffer `a` is lent across the first wait and
`b` across the second; `n` is live across both. -/
private def twoWaits : Fn where
  size := sizes
  params := [0]
  code := [
    .store n 0 0,     --  0
    .scope a,         --  1
    .lend a,          --  2
    .call 1 100 [],   --  3  first wait
    .load 2 a 0,      --  4
    .scope a,         --  5  `a` ends
    .scope b,         --  6
    .store b 0 2,     --  7
    .lend b,          --  8
    .call 3 101 [],   --  9  second wait
    .load 4 b 0,      -- 10
    .scope b,         -- 11  `b` ends
    .load 5 n 0,      -- 12
    .br 5 1 14,       -- 13
    .ret 5 ]          -- 14

private def twoWaitsCert : Cert where
  liveR := tbl [[0], [], [], [], [], [2], [2], [2], [], [], [], [], [], [5], [5]]
  liveS := tbl [[], [n], [n, a], [n, a], [n, a], [n], [n], [n, b], [n, b], [n, b],
                [n, b], [n], [n], [n], []]
  lent := tbl [[], [], [], [a], [a], [a], [], [], [], [b], [b], [b], [], [], []]

/-- `a` and `b` share cells 1 and 2, and the extent at each call covers
only what is live across it: 5 cells at the first wait, 3 at the second. -/
private def shared : Layout where
  off := fun s => if s = n then 0 else 1
  extent := fun pc => if pc = 3 then 5 else 3

example : check twoWaits shared twoWaitsCert = true := by decide

-- The theorem applies to it.
example (ρ : RState) (σ σ' : LState) (labs : List Label)
    (hρ : ρ.pc = 0) (hσ : σ.pc = 0) (hρl : ρ.lent = []) (hσl : σ.lent = [])
    (hp : ∀ r ∈ twoWaits.params, ρ.regs r = σ.regs r)
    (run : LRun twoWaits shared σ labs σ') : ∃ ρ', RRun twoWaits ρ labs ρ' :=
  sound (C := twoWaitsCert) (check_sound (by decide)) ρ σ σ' labs hρ hσ hρl hσl hp run

-- L2 at a store: `b` on top of `n`, which is live when `b` is written.
example : check twoWaits { shared with off := fun s => if s = a then 1 else 0 }
    twoWaitsCert = false := by decide

-- L2 at a call: `a` on top of `n`. Nothing in this function writes `a`, but
-- the callee of the first wait may.
example : check twoWaits { shared with off := fun s => if s = b then 1 else 0 }
    twoWaitsCert = false := by decide

/-- As `twoWaits`, but `b` is not read after the second wait. -/
private def unread : Fn :=
  { twoWaits with code := twoWaits.code.set 10 (.const 4 0) }

private def unreadCert : Cert :=
  { twoWaitsCert with
    liveS := tbl [[], [n], [n, a], [n, a], [n, a], [n], [n], [n, b], [n, b], [n, b],
                  [n], [n], [n], [n], []] }

example : check unread shared unreadCert = true := by decide

-- L3: a lent slot lies below the extent even when this function does not
-- read it afterwards.
example : check unread { shared with extent := fun pc => if pc = 3 then 5 else 2 }
    unreadCert = false := by decide

-- L1: a lent slot is live at the call. This certificate leaves `b` out.
example : check unread shared
    { unreadCert with
      liveS := tbl [[], [n], [n, a], [n, a], [n, a], [n], [n], [n], [n], [n],
                    [n], [n], [n], [n], []] } = false := by decide

-- A certificate that says a lent slot is not lent.
example : check twoWaits shared
    { twoWaitsCert with lent := tbl [] } = false := by decide

/-- `a` never ends, so it may still be lent at the second wait. -/
private def noEnd : Fn :=
  { twoWaits with code := twoWaits.code.set 5 (.const 9 0) }

private def noEndCert : Cert :=
  { twoWaitsCert with
    liveS := tbl [[], [n], [n, a], [n, a], [n, a], [n, a], [n, a], [n, a, b], [n, a, b],
                  [n, a, b], [n, a, b], [n, a], [n, a], [n, a], []]
    lent := tbl [[], [a], [], [a], [a], [a], [a], [a], [a], [a, b], [a, b], [a, b], [a],
                 [a], [a]] }

-- C15: a slot whose address was taken is live at every later call in its
-- scope, so `a` and `b` cannot share cells.
example : check noEnd shared noEndCert = false := by decide

-- With `b` after `a` it passes, at the cost of two cells.
example : check noEnd
    { off := fun s => if s = n then 0 else if s = a then 1 else 5, extent := fun _ => 7 }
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

/-- Two one-cell slots, each live across one call and neither across both,
but both live between the calls. -/
private def between : Fn where
  size := fun _ => 1
  params := [0]
  code := [
    .store 0 0 0,     -- 0
    .call 1 100 [],   -- 1  slot 0 is live across this call
    .load 2 0 0,      -- 2
    .store 1 0 2,     -- 3  slot 1 is written while slot 0 is live
    .load 3 0 0,      -- 4
    .call 4 101 [],   -- 5  slot 1 is live across this call
    .load 5 1 0,      -- 6
    .ret 5 ]          -- 7

private def betweenCert : Cert where
  liveR := tbl [[0], [], [], [2], [], [], [], [5]]
  liveS := tbl [[], [0], [0], [0], [0, 1], [1], [1], []]
  lent := tbl []

-- No call has both slots live across it, yet they may not share a cell:
-- the store at 3 would destroy slot 0 before the load at 4.
example : check between { off := fun _ => 0, extent := fun _ => 1 } betweenCert = false := by
  decide

example : check between { off := fun s => s, extent := fun _ => 2 } betweenCert = true := by
  decide

-- L3: slot 1 is live across the second call and lies past its extent.
example : check between { off := fun s => s, extent := fun _ => 1 } betweenCert = false := by
  decide

-- A slot read before it is written or given a scope.
example : check { size := fun _ => 1, params := [], code := [.load 0 0 0, .ret 0] }
    { off := fun _ => 0, extent := fun _ => 0 }
    { liveR := tbl [[], [0]], liveS := tbl [[0], []], lent := tbl [] } = false := by decide
