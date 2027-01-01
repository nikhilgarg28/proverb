/* What a C export of `resolve` would look like. Written by hand: an
   exported `extern fn` cannot take a slice today. */
#include "scopes.c"
#include "scopes_names.h"
bool scopes_resolve(const uint32_t *kinds, size_t kinds_len, const uint32_t *names, size_t names_len,
                    size_t i, uint32_t name, size_t *out) {
  SCOPES_SLICE ks = {.data = (uint32_t *)kinds, .len = kinds_len}, ns = {.data = (uint32_t *)names, .len = names_len};
  SCOPES_RESULT r = SCOPES_RESOLVE(&ks, &ns, i, name);
  if (r.tag != SCOPES_SOME) return false;
  *out = r.SCOPES_VALUE;
  return true;
}
