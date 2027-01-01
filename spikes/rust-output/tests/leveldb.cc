// Test doubles for the three headers shipped with the migration.
// The Rust harness runs each case in its own process.
#include "db/write_batch_c.h"
#include "db/log_writer_c.h"
#include "table/filter_policy_c.h"
#include <cassert>
#include <string>

struct log_sink { std::string bytes; };
struct batch_handler { int count; };
struct filter_policy {};
struct cxx_string { std::string bytes; };

extern "C" log_sink* test_sink() { static log_sink obj; return &obj; }
extern "C" batch_handler* test_handler() { static batch_handler obj; return &obj; }
extern "C" filter_policy* test_policy() { static filter_policy obj; return &obj; }

bool log_sink_append(log_sink* s, const uint8_t* p, size_t n) {
    s->bytes.append(reinterpret_cast<const char*>(p), n);
    return true;
}
bool log_sink_flush(log_sink* s) {
    assert(s->bytes.size() == 10 && s->bytes.substr(7) == "abc");
    assert(s->bytes[6] == 1 && s->bytes[0] == 3);
    return true;
}
uint32_t log_checksum(uint8_t kind, const uint8_t* p, size_t n) {
    assert(kind == 1 && p[0] == 'a' && n == 3);
    return 3;
}
void batch_handler_put(batch_handler* h, const uint8_t* p, size_t n,
                       const uint8_t* v, size_t m) {
    assert(h->count++ == 0 && n == 1 && *p == 'x' && m == 1 && *v == 'y');
}
void batch_handler_delete(batch_handler* h, const uint8_t* p, size_t n) {
    assert(h->count++ == 1 && n == 1 && *p == 'x');
}
cxx_string* cxx_string_new() { return new cxx_string; }
void cxx_string_free(cxx_string* s) {
    assert(s->bytes.size() == 10 && s->bytes.back() == 11);
    delete s;
}
size_t cxx_string_size(const cxx_string* s) { return s->bytes.size(); }
void cxx_string_append(cxx_string* s, const uint8_t* p, size_t n) {
    s->bytes.append(reinterpret_cast<const char*>(p), n);
}
void filter_policy_create(const filter_policy*, const uint8_t* p, size_t n,
                          const size_t* starts, size_t count, cxx_string* out) {
    assert(n == 3 && *p == 'k' && count == 2 && starts[0] == 0 && starts[1] == 3);
    out->bytes.push_back('f');
}
