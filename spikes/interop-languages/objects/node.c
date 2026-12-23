#define NAPI_VERSION 8
#include <node_api.h>
#include "parser.h"
static void end(napi_env e, void *p, void *h) { parser_free(p); }
static napi_value mk(napi_env e, napi_callback_info i) { napi_value v; napi_create_external(e, parser_new(), end, NULL, &v); return v; }
static napi_value feed(napi_env e, napi_callback_info i) { size_t c = 2, n; napi_value a[2]; void *p, *d; napi_get_cb_info(e, i, &c, a, 0, 0); napi_get_value_external(e, a[0], &p); napi_get_buffer_info(e, a[1], &d, &n); parser_feed(p, d, n); return NULL; }
static napi_value stats(napi_env e, napi_callback_info i) { napi_value r, v; napi_create_array(e, &r); long s[] = {calls, overlaps, ended_elsewhere}; for (int k = 0; k < 3; k++) { napi_create_int64(e, s[k], &v); napi_set_element(e, r, k, v); } return r; }
static napi_value init(napi_env e, napi_value x) { napi_value f; 
#define F(n, g) napi_create_function(e, n, NAPI_AUTO_LENGTH, g, NULL, &f); napi_set_named_property(e, x, n, f)
F("mk", mk); F("feed", feed); F("stats", stats); return x; }
NAPI_MODULE_INIT() { return init(env, exports); }
