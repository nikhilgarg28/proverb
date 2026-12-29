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

**Done when** each program checks and runs.

## Log

### 2026-12-23

Found while fixing the messages for a closure that does not fit its call.
