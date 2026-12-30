# Asm code

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0121
- **Blocks:** nothing
- **Rules:** `syntax.asm`, `asm.code`, `asm.arch`, `asm.reg`, `asm.reg.read`, `asm.reg.facts`,
  `asm.instr.params`, `asm.instr.needs`, `asm.operand.memory`, `asm.mem.address`, `asm.mem.right`,
  `asm.input`, `asm.block.facts`, `asm.jump`, `asm.label`, `asm.label.facts`, `asm.label.table`,
  `asm.label.align`, `asm.exact`, `asm.instr`

## Question

How does a program say exactly which instructions run, and still prove what it does? [RFC
0121](../design/rfcs/0121-asm-code.md), accepted on 2026-12-25, adds asm blocks. In the discussion
of 2026-12-22 to 2026-12-25 the owner chose these:

- instructions are emitted exactly as written, and as many as possible are offered;
- an instruction is a function that `foundation` marks as one, and asm code calls nothing else;
- asm code is only ever the inside of a block. There are no functions of asm code. What several
  places use is an ordinary function around a block;
- `asm` is a keyword and needs no permission;
- each register has a type of its own, an ordinary union of `Unset` and `Set`, with methods
  that read it as a signed number, a pointer and so on;
- in asm code a register is a place with its bare name, `rax`. Instructions and register types are
  imported as any other item (choice A2);
- `cfg` selects the code for an architecture. `asm x86_64` names it for the reader, and is an error
  in a build for another;
- in all code, `if cfg!(..)` leaves out the branch that is not selected, and `cfg!` is an error in a
  signature or a contract (choice A12);
- the registers and flags that an instruction fixes are not written at a call;
- a register that has not been written cannot be read;
- where an instruction uses only a part of a number, the code says so, unless a proof shows that
  nothing is lost (choice A1);
- a pointer in a register gives no right to memory;
- a memory address is written with methods, `rdi.index(rcx, 8).at(16).mem(&xs[i])` (choice A11).
  With operators, `mem(rdi + rcx * 8 + 16, &xs[i])`, `+` would have a second meaning, since the
  CPU's sum wraps round;
- a contract of any function may speak of an address (choice A7). It asks for an aligned buffer with
  an ordinary logic fn, `aligned(xs.ptr(), 32)`;
- a block's inputs stand in brackets before it, `asm x86_64 [rax = x, rdi = xs.ptr()] { .. }`, and
  are ordinary expressions. Between the braces only instructions run that the program writes. So a
  store with `=` is an error there;
- control flow in asm code is labels and jumps alone, `jne('next);`, with no `if` and no loops. A
  label may have a `needs`, and what no path to it changes stays known without it. Tables of labels
  are part of this RFC;
- the first version leaves out MMX and x87, scalable vectors, stack switches, system calls and CPU
  modes (choice A8);
- ordinary code has labels on loops and on plain blocks, for `break` and `continue` without
  arguments (choice A9). A guaranteed tail call is for a later RFC, with
  [call-qualifiers](call-qualifiers.md);
- only `foundation::arch` declares instructions for now, and all that asm code is made of is in
  `foundation`, so that `std` can use it (choice A5). An instruction's text could hide a jump or a
  change of the stack. The cost is waiting for `foundation`: with the 300 most used instructions,
  29% of the scanned x86-64 functions still lack one. Any package could declare them once the
  compiler checks that the text is one harmless instruction.

No choice is open. Three defaults follow from what the owner has said, or are easy to change later,
and hold unless the owner objects.

## Defaults

| # | Default | Why | Later |
|---|---|---|---|
| A6 | A load stays inside what it was lent, even where reading past the end cannot crash | A pointer gives no right to memory. By their names, 148 of 247 x86-64 string functions of glibc may read past the end, and those need another form | The first thing to add, as a load of its own form |
| A8 | Atomics are left out too, for an RFC with threads | Proverb's memory model has one thread. An atomic instruction needs a model of several, a type for shared places and a way to state what the shared value means | Then they are more instructions in `foundation::arch` |
| A13 | A label asks for `Set` where a path to it writes a register, `needs(@(matches!(rax, Set(_))))` | It is the rule for every other fact, and one for registers alone would be an exception | Can be added for all facts at once, or for `Set` alone |

A10 of earlier versions, about proofs of products, is gone: a register copied with `mov` is now
known to hold the same value.

## Log

### 2026-12-24

Raised with the draft of RFC 0121. The first review, by three independent reviewers, corrected the
reason given for A6, added A9 and A10, and made arithmetic on a pointer give a number (A7). The
second, by three others, led to labels on blocks (A9), to facts about addresses in ordinary
contracts and at the ends of memory (A7), and to higher search limits. The third, by one more,
looked at those changes and kept addresses out of logic fns.

The fourth, by three more, tried random programs on a CPU, attacked the rules for addresses and
argued against each recommendation. It led to addresses as numbers that go with a name (A7), to an
explicit read where one drops bytes (A1, whose recommendation changed), and to A11. The numbers for
A1 and the reason for A3 are corrected.

The fifth, by three more, repeated the random programs and found four serious problems at the edges:
an address in the type of a result, a tuple of places, the length of a right to memory, and
two rules that disagreed on a register that an instruction both reads and writes. All are fixed.

The sixth, by one more, found that the rules for registers, joins and loops hold, and four serious
problems in the facts about addresses. Two of them proved `False` without any asm code. The facts
are now about whole variables and borrows only, and a part's address is worked out from them. That
replaced three rules.

The seventh, by one more, found one serious problem in that rule: two slices that an accessor lends
as a tuple have no fixed distance. Each part of a tuple that is lent now has an address of its own.

The eighth, by one more, looked only at that fix and found nothing serious. Its two clarifications
are in.

The owner decided A1 as (a), and asked why registers are not Proverb's own unions. They fit better
than a type that follows the last write, and four rules went away. The owner agreed to that form, to
reads as methods, and to labels and jump tables in this RFC. A12 and A13 are new, and A8 is shorter.

The ninth, by two more, looked at the rules in that form. One wrote nine routines in it. The other
attacked them, and proved `False` from a place in memory that counted as aligned. That, eight more
gaps that the attack and the routines showed, among them pointers that may be absent and memory
without a value, and what a part may use from the start of its block, are fixed.

The owner agreed to registers by their bare names, asked for `rax.set(x)` in place of `rax =
Set(x)`, and preferred `cfg` to a chain of `asm` blocks that name their architectures. A12 is now
what that needs. The name of the architecture came back afterwards, `asm x86_64 { .. }`, on blocks
and functions: "That makes it easier to see inline what ASM is targeting", with an error where it
does not fit the build.

The tenth, by two more, attacked the rules and went through every example. It found that a kept
binding had no meaning at a part, that an argument of a jump through a table was checked too early,
that an erased function could loop through parts, and that a write at an unknown index left old
facts about partly written stack data. Three accepted examples lacked a fact or a line, and four
refused ones had a second error. All are fixed.

The owner then agreed to both changes of `cfg!` (A12): an `if cfg!(..)` leaves out the branch that
is not selected, in all code, and no signature or contract contains `cfg!`. On the question when a
CPU feature is tested, the chapter now says that a program tests it where it is written, that the
answer is kept, and that asm code cannot make the test.

The eleventh, by one more, attacked the fixes and the two changes of `cfg!`. It proved `False` from
a register read as a `char` that is none, found that a jump ended the borrows of the code around the
block, that an early return under `cfg!` would have made the code after it an error, and that two
accepted examples lacked the fact that a `bool` counts as at most 1. An unrelated kept binding
refused jumps, and the end of a part was unclear in a block without a value. All are fixed, with the
examples that failed for another reason than the one given.

The twelfth, by one more, looked only at those fixes. The rules for registers, parts and memory
held. The rule for code after an early return under `cfg!` did not: a function declared there was
called without having been checked. It is gone. Only the branch itself is left out, and all other
code is checked as usual.

The thirteenth, by one more, looked only at that simpler rule. It found no program that runs or
relies on unchecked code. The last branch of a chain without a last `else` gave a value only in
builds that did not select it, and that is fixed. So are smaller gaps: which later `cfg!`s count,
`!cfg!(..)`, constants, a guarantee with `if cfg!(..)`, a `while` in asm code, and the warning about
unused names.

The owner then asked whether jumps with arguments are of use outside asm code, and agreed to the
answer: they are functions there. Ordinary code gets labels on plain blocks too, which decides A9 as
(a), and tail calls are for a later RFC.

The owner decided A2 as (b): instructions and register types are imported. The rule that looked up
their names in the architecture's module is gone.

The owner asked why an `asm fn` is always expanded in place: "Shouldn't that be configurable
behavior of sort? Maybe we bring up inline as a keyword in ASM already and figure out if we want to
bring it out to other functions later or not." So `inline` before a call is part of this RFC, for
asm code. The owner agreed that a call without the word is a call instruction.

The fourteenth review, by one more, looked at the imports and at the rules for calls. It found that
the place of `ret` had no consistent reading, and that the frame of a called function could step
over the end of the stack unnoticed. Both are fixed, with a trap of LLVM for the build, two examples
that lacked an import, and texts that still said that no call exists. These repairs were checked by
their author only.

The owner decided A11 as (a), and A7 as yes with a better form: "maybe a helper like aligned or
something of that sort, which does not require people to do modular, arithmetic, etc. Maybe we can
hide ADDR behind that as well somehow." The first answer was a form, `aligned!(xs, 32)`. The owner
then asked: "could we make aligned a regular stdlib function that depends on ADDR internally and
does modular arithmetic, and we can make proof passing reasonably ergonomic for that". A logic fn
takes a value, and a pointer is a value that has the address. So it is `aligned(xs.ptr(), 32)`, with
`xs.is_aligned(32)` as the test at run time. `addr!(xs)` was the same number as `xs.ptr().addr()`
and is gone.

What A7 costs has not changed. The compiler passes a pointer for a parameter `x` where a signature
has `x.ptr()`, also where a copy would be faster. And proofs rely on what every backend does with
places: aligned, never at address 0 (today an empty slice is), and not within 4096 bytes of either
end of memory, so that a loop may step past the end of a buffer. It narrows the decision "no
pointer-integer casts": asm code can read a pointer's address as a number, and a number becomes a
pointer again only by `rax.ptr(snap!(p))`, which names a pointer that the program already has in its
proofs.

The owner then asked whether asm code should refuse "any sort of instruction inside an ASM block
that is not already written in ASM. So maybe x plus y should not be allowed. Similarly, if and loops
may not be allowed as long as they require us to do some work that is not written in ASM." Operators
were errors already. Four things still made the compiler add an instruction: a `set` between two
instructions, a store with `=`, `else`, and the way back of a loop that does not end in its test,
which a `while` always has. All four became errors.

The owner then wondered whether "the initialization should be moved into the syntax of ASM itself.
Maybe right next to the ASM block, we have some sort of brackets". It is there now, as `[rax = x]`,
and `rax.set(x)` is gone. An input may be any ordinary expression, since it is computed before the
block starts. The address of a block's own stack data is no input, because that data does not exist
yet: `lea(&mut rdi, s)` puts it into a register. The owner agreed to the brackets, and asked about
the errors for control flow: "Isn't if adding one jump regardless? Same for loop - its adding a jump
at the end? And if so why is else not okay". It is no different: such a jump is always the same one,
and changes no register and no flag. So `else`, `while` and loops without a written way back are as
in ordinary code again, and only the store with `=` stays an error. A `while` now has its test after
each round instead of at its top, so a round runs one jump and not two. 1,000 rounds of a small loop
took 332 ns instead of 430.

The owner then doubted control structures as a whole: "I'm still not honestly sold if we should have
control structures like if and loops and so on. What is the downside if, let's say, we forced user
to write jump statements on their own?" The downside had been proofs: a label knew only what it
stated and what held since the start of the block. A new rule removes most of it. A label keeps what
was known at the last point that every path to it passes, about things that none of these paths
changes. The owner agreed: "I really like this - no control flows just straight line sequence of asm
fns or labels. I also like this label syntax where it's regular label with needs vs having label
itself taking proofs etc. And yes we should make proof discovery easier if it's guaranteed to not
change in any branch." So `if`, loops, `#[out_of_line]`, parts with parameters and the combined jump
through a table are gone, with the defaults A3 and A4. The new rule has no proof in the Lean model
yet, and no compiler has run it.

On what the first version leaves out (A8) the owner said: "Okay to skip everything else - tell me
about atomic?" and then agreed to leave atomics to an RFC with threads. What that has to settle is
on [threads](threads.md).

The fifteenth review, by one more reviewer, looked at everything since the last push: `aligned`,
inputs in brackets, and labels and jumps alone. It found that what a label keeps from its branch
point is sound, also for loops that are entered in the middle, but that the text around it let false
facts through in five places. A call of an `asm fn` with a body did not count as a change, the code
after a label could be read as knowing that a jump was taken, a block could assign a logical
variable unseen, stack data declared under an `if cfg!` came back into scope, and it was open
whether a selected `if cfg!` may be skipped. All are fixed, each with an example. The compiler no
longer adds landing instructions after the labels of a table: the program writes them. Two examples
had a wrong verdict.

The sixteenth review, by another reviewer, read those fixes. It found the rule for labels sound
again and four sentences around it too loose: stack data that a path wrote and then spoiled, a base
register that an address writes back, a permission that has to be used up and is used up on one path
only, and code after an `if cfg!` that returns. They are fixed, with four more examples.

The seventeenth review, by a third reviewer, read the rules for labels and these last fixes and
found nothing serious.

Asked whether only `std` declares instructions at first (A5), the owner said: "Yes except let's move
all intrinsics to foundation not std? So all asm stuff is in foundation which means std can also use
it". So the module is `foundation::arch`, with no second path through `std`. `aligned` is for
ordinary code too, so it is in `foundation::mem`, and `std::mem` re-exports it as it does the other
basics.

### 2026-12-25

The owner accepted RFC 0121, with the three defaults above as they stand. The label rule still needs
its proof in the Lean model, which comes first in the build. RFC 0097 and RFC 0111, which it uses,
were not accepted yet.

The owner then asked how single instructions would be inline if a plain call of an `asm fn` is a
real call, and why a flag for that is needed beside the hints. That led to the question: "Why do we
even need ASM [functions]? What if we said that we only have ASM blocks in the language and they can
only contain calls to functions with compiler [marked] intrinsic or something of the, or maybe
instruction or something like that, and that's it. There's nothing else." An instruction has no body
that could be called or put in place, so all of these questions were about functions of asm code.

Two tests in C said what blocks alone cost. Vectors of 32 bytes pass from block to block without a
move. A chain of eight additions modulo the P-256 prime takes 23 ns as one block and as eight
inlined functions, and 96 ns where the functions are really called, since the numbers then go
through memory. Shipped code mostly gives its helpers registers of their own choice, so large shared
helpers are what is lost. The owner asked what a call costs and how shipped code makes it, and then
agreed: "Yes please do".

So `asm fn`, its calls, `inline` in asm code and `x30` in signatures are gone, and with them the
rules `asm.fn`, `asm.fn.needs`, `asm.fn.call` and `asm.fn.expand`. What instructions need of them is
in `asm.instr.params` and `asm.instr.needs`. Blocks take and give vectors of 32 and 64 bytes. The
acceptance of 2026-12-25 was for the form before this change.

The eighteenth review, by one more reviewer, read the rules in this form. It found no false fact and
no program that misbehaves, and two places where the text contradicted an example: an array of 16
bytes may be an input now, and it was open what a store of bytes that are no value of the place's
type does. Such a store is an error. Smaller gaps are closed too: the size of a vector input has to
be plain from its type, and what a closure captures is no operand.

The nineteenth review read only these repairs. It found nothing serious in the rules: one row of the
instruction table let `vpaddq` take registers that its form cannot name, and the text on what a
closure captures could be read two ways. Both are closed, with two more examples.

The RFC no longer raises the limits of `linear` to 96 facts and unknowns and 4096 rows. The thread on
proof search ran the 102 programs written for this RFC on today's compiler, and none reaches the
limits of RFC 0122.

### 2026-12-25, RFC 0130

The owner decided that RFC 0097 is merged as proposed and only the labels of asm code are built.
What they need moves out of RFC 0097 into [RFC 0130](../design/rfcs/0130-asm-labels.md): the token,
names for the entries of a label's `needs`, and a warning for an unused label. The owner had agreed
to that direction for all labels before, not to this text. RFC 0130 waits for the owner.

A reviewer who had not seen the text read RFC 0130 on paper. It found that a conditional jump could be
read as moving a permission and keeping it, that the code around a block could be read as still
having a permission that a label took, and that the text forbade a jump back to use an entry's name.
All are repaired, with two more examples.

The owner accepted RFC 0130 on 2026-12-25, with that text. Its rules are in chapter 121, and the
examples `label-unused` and `label-without-its-jump` are accepted ones now.

2026-12-26: `if cfg!(..)` leaves out the branch that is not selected, in all code, and `cfg!` is an
error in a signature (`cfg.helpers`, `cfg.placement`). Built apart from asm code, where the
statements of the selected branch stand in place of the `if`; that part comes with the asm chain.
The program of `cfg-helpers.reject.json` is accepted now, as RFC 0121 says, and has moved into
`cfg-helpers.accept.json`. `cfg-if-in-a-constant.reject.json` is not checked, since
RFC 0138 reverses it.
