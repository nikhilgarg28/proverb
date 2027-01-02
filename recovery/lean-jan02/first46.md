## Instructions for Codex: the borrow plan is good, start with calls, and show me six traces before aliases

The five rules are the right ones to start with, and keeping `linear obligations`, `while` and `partial loop arrival` out is right too. Please make these changes to the plan.

### 1. Use the loan list that the shared state already has
`Flow` shares `holds` with the Core state, and `Cleanup` already has `release`. Extend those, and don't add a second table keyed by name. A Core `Hold` has the held name, the place and the mode. The parent of a reborrow is the root of its place, so it needs no field of its own. Where a loan ends follows from the block or call it is in, so derive that too. If something really doesn't fit, say what in the PR before adding a field.

### 2. Two parts, in this order
- **Part A, calls.** `values.modes.meaning`, `values.exclusive`, `values.exclusive.fields`, `values.exclusive.extent`, `values.open.borrowed`, for locals, fields and borrowed parameters. This includes assigning through a `&mut` parameter and moving out of it with a refill. Start now, as a draft PR from main once #1091 is merged, or stacked on it until then.
- **Part B, aliases.** The `values.alias.*` rules you list, with the four `core.check.*` rules. **Wait for my answer on the traces below before you build this part.**

Indexed places, accessors, tuple aliases and lifetimes are then the second half of milestone 5, with a short plan of their own. They stay in the milestone: it isn't finished without indexed `&mut` calls.

### 3. Six traces, before part B
For each, write the shared state after every statement: locals, holds and facts. Rust-style types or a table, no proofs, about ten lines each.
1. a shared alias, with a read of the owner while it lasts
2. a `&mut` alias with a reborrow of one of its fields
3. two disjoint fields passed to one call
4. a `&mut` alias that is live across an `if`, and one that ends inside a loop body with `break` and `continue`
5. a `&mut` parameter with a field moved out, refilled on one path, and an early `return` on the other
6. `swap(&mut xs[i], &mut xs[j])`. The code for it comes later, but the choice is needed now, because it decides what a source fact about a borrowed place looks like. Start from this: each obligation gets a name, a source fact uses that name where the bounds proof goes, and Core's fact is the same one with the proof filled in.

### 4. Things the plan doesn't mention yet
- **Logical reads count.** `values.alias.exclusive` also forbids `prove!(n.x === n.x)` while a `&mut` alias of `n.x` lasts, but a snapshot taken before is fine (`logic_use`, `logic_old`).
- **Facts across a borrow.** After `f(&x)`, every fact about `x` holds. After `f(&mut n.x)`, facts about `n.x` are gone except for what `gives` says, and facts about `n.y` stay (`facts_shared`, `facts_mut`, `facts_sib`).
- **`mut`.** `&mut n.x` needs `n` to be declared `mut`, and nothing below a `&` can be borrowed by `&mut` (`immut`, `re_shared_mut`). Name the rule for each. If you can't find one, report it as a spec gap and don't invent one.
- **When a `&mut` argument's access begins.** `val(&mut n.x, n.x)` is accepted, but `mix(&mut n.x, &n.x)` isn't, and moving `g` in `gv(&mut g, g)` isn't either. `values.exclusive.extent` says when an access ends. I didn't find the sentence that says when it begins relative to the other arguments. Look for it, and if it's missing, post a proposed wording here for Nikhil. Until then, this is a named gap.
- **Exits.** Releases and drops share one order at the end of a block: go backwards through the bindings, and release a loan before its owner is dropped. Use one list for both.
- **Joins.** Branches that leave different holds in force must be refused by a rule and not end as a gap. With lexical extents it should never come up in source, so say in one line why, or show a program.

### 5. Tests
The 46 programs below are a first set: 24 are accepted by the compiler and 22 refused (binary built at 29e9cc3810). Treat its verdicts as something to compare with, not as the truth. Where the model differs, tell me which sentence of the spec decides. Then:
- the litmus files in `values-alias`, `values-exclusive`, `values-modes` and `values-hold` that stay inside part A or B get a verdict, and you list the others with their reason
- the generator gets borrow families: calls with two arguments from one owner, reborrows, moves and refills through `&mut`, and early exits. Plant at least three bugs and show that it finds them: two overlapping `&mut` allowed, a release left out on `break`, and a fact kept after a `&mut` call
- your two sibling-overwrite families go in as you describe

### 6. Reports
One report after part A and one after part B, in the form you used for milestone 4. The compiler fixes go on beside this, and the P0907 one still comes first.

<details><summary>The 46 programs</summary>

Each starts with these declarations:

```proverb
struct G { n: u32 }
impl Drop for G { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }
struct P { a: G, b: G }
struct Q { p: P, k: u32 }
struct N { x: u32, y: u32 }
fn eat(g: G) {} fn mk(n: u32) -> G { G { n: n } }
fn set(x: &mut u32, v: u32) { x = v; }
fn two(x: &mut u32, y: &mut u32) {} fn rd(x: &u32, y: &u32) {} fn mix(x: &mut u32, y: &u32) {}
fn val(x: &mut u32, v: u32) {} fn lav(v: u32, x: &mut u32) {}
fn gv(x: &mut G, g: G) {}
```

```proverb
// alias_early: P0309
fn f(c: bool, p: P) { let mut p = p; loop { let r = &mut p; eat(r.a); if c { break; } r.a = mk(1); break; } }
// alias_in_arm: accept
fn f(c: bool, n: N) -> N { let mut n = n; if c { let r = &mut n.x; r = 1; } else { n.x = 2; } n }
// alias_join: accept
fn f(c: bool, n: N) { let mut n = n; let r = &mut n.x; if c { r = 1; } else { r = 2; } r = 3; }
// alias_loop: accept
fn f(c: bool, p: P) { let mut p = p; loop { let r = &mut p; eat(r.a); r.a = mk(1); if c { break; } else { continue; } } }
// alias_ok: accept
fn f(n: N) -> N { let mut n = n; { let r = &mut n.x; r = 3; } n }
// alias_open: accept
fn f(p: P) { let mut p = p; eat(p.a); let r = &mut p.b; r = mk(1); }
// alias_opened: P0304
fn f(p: P) { let mut p = p; eat(p.a); let r = &mut p; }
// alias_ret: P0307
fn f(n: N) -> N { let mut n = n; let r = &mut n.x; r = 3; n }
// alias_ret_val: accept
fn f(n: N) -> u32 { let mut n = n; let r = &mut n.x; r }
// alias_sib: accept
fn f(n: N) -> u32 { let mut n = n; let r = &mut n.x; r = 3; n.y }
// alias_use: P0307
fn f(n: N) -> u32 { let mut n = n; let r = &mut n.x; r = 3; n.x }
// alias_whole_mv: accept
fn f(g: G) { let mut g = g; let r = &mut g; eat(r); r = mk(2); }
// alias_whole_no: P0309
fn f(g: G) { let mut g = g; let r = &mut g; eat(r); }
// assign_owner: P0307
fn f(p: P, q: P) { let mut p = p; let r = &mut p.a; p = q; }
// block_value: accept
fn f(n: N) -> u32 { let mut n = n; let v = { let r = &mut n.x; r = 1; r }; n.x }
// chain_logic: accept
fn f(n: N) { let mut n = n; let r = &n; let s = &r.x; prove!(s === n.x); }
// copyafter: accept
fn f(n: N) { let mut n = n; val(&mut n.x, n.x); }
// copybefore: accept
fn f(n: N) { let mut n = n; lav(n.x, &mut n.x); }
// facts_mut: P0312
fn f(n: N) { let mut n = n; n.x = 3; set(&mut n.x, 4); prove!(n.x === 3); }
// facts_shared: accept
fn sh(x: &u32) {} fn f(n: N) { let mut n = n; n.x = 3; sh(&n.x); prove!(n.x === 3); }
// facts_sib: accept
fn f(n: N) { let mut n = n; n.y = 3; set(&mut n.x, 4); prove!(n.y === 3); }
// immut: P0210
fn f(n: N) { let n = n; set(&mut n.x, 1); }
// inner_drop: P0307
fn f(p: P) { let mut p = p; let r = &p.a; eat(p.a); }
// join_mode: accept
fn f(c: bool, n: N) -> u32 { let mut n = n; if c { let r = &mut n.x; r = 1; } n.x }
// logic_old: accept
fn f(n: N) { let mut n = n; let o = snap!(n.x); let r = &mut n.x; r = 3; prove!(o === o); }
// logic_use: P0307
fn f(n: N) { let mut n = n; let r = &mut n.x; prove!(n.x === n.x); }
// mixsame: P0307
fn f(n: N) { let mut n = n; mix(&mut n.x, &n.x); }
// moveafter: P0310
fn f(g: G) { let mut g = g; gv(&mut g, g); }
// mutfields: accept
fn f(n: N) { let mut n = n; two(&mut n.x, &mut n.y); }
// mutsame: P0307
fn f(n: N) { let mut n = n; two(&mut n.x, &mut n.x); }
// nested: accept
fn id(x: &mut u32) -> u32 { x } fn f(n: N) { let mut n = n; val(&mut n.x, id(&mut n.x)); }
// open_exit: P0300
fn f(c: bool, p: P) { let mut p = p; let r = &mut p; if c { eat(r.a); } r.a = mk(1); }
// param_assign: accept
fn f(g: &mut G) { g = mk(1); }
// param_early: P0306
fn f(c: bool, p: &mut P) { eat(p.a); if c { return; } p.a = mk(1); }
// param_move: P0306
fn f(p: &mut P) { eat(p.a); }
// param_refill: accept
fn f(p: &mut P) { eat(p.a); p.a = mk(1); }
// re_shared_mut: P0210
fn f(n: &N) { let s = &mut n.x; }
// reborrow: accept
fn f(n: N) { let mut n = n; let r = &mut n; let s = &mut r.x; s = 1; r.y = 2; }
// reborrow_par: P0307
fn f(n: N) { let mut n = n; let r = &mut n; let s = &mut r.x; r.x = 2; }
// shared_assign: P0210
fn f(g: &G) { g = mk(1); }
// shared_mv: P0308
fn f(g: G) { let r = &g; eat(r); }
// shared_read: accept
fn f(n: N) -> u32 { let mut n = n; let r = &n.x; n.x }
// shared_write: P0307
fn f(n: N) { let mut n = n; let r = &n.x; n.x = 2; }
// sharedtwice: accept
fn f(n: N) { let n = n; rd(&n.x, &n.x); }
// swap_exit: accept
fn f(c: bool, p: P) -> P { let mut p = p; { let r = &mut p.a; if c { eat(r); r = mk(1); } else { r = mk(2); } } p }
// uninit: P0210
fn f() { let x: u32; set(&mut x, 1); }
```

</details>


---
_Generated by [Claude Code](https://claude.ai/code)_
