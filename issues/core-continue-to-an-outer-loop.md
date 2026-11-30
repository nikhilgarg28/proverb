# A `continue` to an outer loop from inside an inner loop is not checked

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the pull request that changed the loop rule in `lean/Proverb/Check.lean` and both core checkers
- **Rules:** `core.check.loop`

## What is wrong

The model accepts this program, and so do both of the compiler's core checkers, which follow it:

```
t = mint()                 // a linear ticket
loop A {
    loop B {
        redeem(move t)     // consumes the ticket
        continue A
    }
}
```

The second time round `A`, `t` is moved-out and is redeemed again. The same body without the inner loop is the litmus program "loop consumes a linear value each time round", which is rejected.

## Why

In `lean/Proverb/Check.lean`, the rule for `loop` checks the body with the list of states that reached a `continue` set to empty, and when the loop is done restores the list it was given: `conts := a.conts`. A `continue A` met while checking `B` is put on `B`'s list and discarded with it, so `A` never compares that state with its entry state. A `break` to an outer loop is kept, because that list is filtered by label and not replaced.

## What a correction looks like

When a loop is done, keep the states on its list whose label is not its own, in front of the list it was given. The change is one line in the model and the same line in `reference::check` and `check`. It needs a litmus program for it (the one above, rejected), which fails today.

## Where it was found

Reading the loop rule while rewriting the compiler's core checker. Confirmed by running both checkers on the program: `cargo xtask check-core` prints `accept` twice. No litmus program and no random program has a `continue` to an outer loop, so nothing noticed.

## Log

### 2026-11-30, the core checker rewrite

Found and recorded. Not corrected in that pull request: the rewrite's test is that it decides what the model decides, and a change to what the model decides is a change of its own.

### 2026-11-30, corrected

With the owner's go-ahead. When a loop is done, the states that reached a `continue` of another label are kept, in the model, in `reference::check` and in `check`. Two litmus programs were added to the model: the program above, rejected, and a counting loop that continues to the outer loop from the inner one, accepted, which returns 3 when run. 52 of 52 litmus programs behave as specified; 20,000 random programs, no disagreement between the three checkers. With the correction taken back out of the compiler's checker, the rejected program is the one disagreement.
