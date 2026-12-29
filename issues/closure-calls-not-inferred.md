# Correct calls with a closure argument that the compiler refuses

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `fn.capture.call`, `fn.pointer.closure`

## Task

Each of these programs is correct and is refused.

1. Written type arguments, with a borrowed capture, for a closure type that
   takes a reference. The error is P0211, "this callback cannot keep a borrowed
   capture of `k`". Without `<u32>` the call is accepted.

   ```proverb-loose
   fn at<T>(f: |&T| -> u32, t: &T) -> u32 { f(&t) }
   fn main() -> i32 { let k = 3u32; let n = 1u32; let _a = at<u32>([&k] |x| k, &n); 0i32 }
   ```

2. A type that only the result of one closure gives, and that another closure
   takes. The error is P0300.

   ```proverb-loose
   fn chain<K: Copy>(f: |u32| -> K, g: |K| -> u32) -> u32 { g(f(1u32)) }
   fn main() -> i32 { let _a = chain([] |x| x, [] |y| y); 0i32 }
   ```

3. A function where a closure is expected (`fn.pointer.closure`). The error is
   P0300.

   ```proverb-loose
   fn apply(f: |u32| -> u32) -> u32 { f(1u32) }
   fn double(n: u32) -> u32 { n.wrapping_add(n) }
   fn main() -> i32 { let _a = apply(double); 0i32 }
   ```

4. A closure parameter passed on to another function, where the closure's
   result is a type parameter with a bound. The error is P0200. Without
   `Copy` on both it is accepted, and `Copy` on only one of them is an error
   too.

   ```proverb-loose
   struct W { a: u32 }
   impl W { fn go<R: Copy>(self, _f: |&u32| -> R) -> u32 { self.a } }
   fn on<R: Copy>(w: W, f: |&u32| -> R) -> u32 { w.go(f) }
   fn main() -> i32 { let _a = on(W { a: 1u32 }, [] |x| *x); 0i32 }
   ```

   The type of such a closure parameter names its result as an associated
   type if the result has no bound, and as a type argument otherwise
   (`closure_parameter` in `syntax/src/expansion.rs`). The two don't fit
   each other, and the second leaves nothing to infer the result from. For
   this reason std leaves `?Send` off the results of closures that
   `min_by`, `try_fold` and the like pass on, so those have `Send`, though
   `types.class.send` asks for the mark on every type parameter of std.

**Done when** each program checks and runs, and std marks those results.

## Log

### 2026-12-23

Found while fixing the messages for a closure that does not fit its call.

### 2026-12-26

Item 4, found while marking std's type parameters with `?Send`.
