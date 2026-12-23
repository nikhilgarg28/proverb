/* What a C export of `resolve` would look like. Written by hand: an
   exported `extern fn` cannot take a slice today. */
#include "scopes.c"
bool scopes_resolve(const uint32_t *kinds, size_t kinds_len, const uint32_t *names, size_t names_len,
                    size_t i, uint32_t name, size_t *out) {
  pv_t61 ks = {.data = (uint32_t *)kinds, .len = kinds_len}, ns = {.data = (uint32_t *)names, .len = names_len};
  pv_t42 r = pv_f802(&ks, &ns, i, name);
  if (r.tag != 0) return false;
  *out = r.payload.v0.f0;
  return true;
}
