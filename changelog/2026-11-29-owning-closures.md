# Owning closures

2026-11-29

- `move |x| body` is a closure that owns its captures, is a value, and
  implements a one-method interface. Before, every closure was second-class
  and none could be stored. (`fn.closure.move`)
