#include "block_builder.h"

static void block_builder_append(Vec_u8 *to, slice_u8 *from);
static void block_builder_put_varint32(Vec_u8 *to, uint32_t v);
static uint64_t block_builder_shared(slice_u8 *last, slice_u8 *key);
static void block_builder_put_fixed32(Vec_u8 *to, uint32_t v);
static void block_builder_end_u8(Vec_u8 v);
static void block_builder_end_u32(Vec_u32 v);

static void block_builder_append(Vec_u8 *to, slice_u8 *from) {
    Result t = vec_extend_from_slice_u8(to, from);
    if (result_is_err(&t)) {
        pv_abort("explicit abort");
    }
}

static void block_builder_put_varint32(Vec_u8 *to, uint32_t v) {
    uint32_t rest = v;
    while (rest >= 128) {
        result_or_abort_u8(vec_push_u8(to, (uint8_t)(((uint8_t)rest) | 128)));
        rest = rest >> 7;
    }
    result_or_abort_u8(vec_push_u8(to, (uint8_t)rest));
}

Box_BlockBuilder block_builder_new_inner(uint64_t interval) {
    Vec_u32 restarts = vec_new_u32();
    result_or_abort_u32(vec_push_u32(&restarts, 0));
    Vec_u8 t = vec_new_u8();
    Vec_u32 t_2 = restarts;
    Vec_u8 t_3 = vec_new_u8();
    return result_or_abort_Box_BlockBuilder_BlockBuilder(boxed_box_new_BlockBuilder((BlockBuilder){.interval = interval, .counter = 0, .buffer = t, .restarts = t_2, .last_key = t_3}));
}

void block_builder_free_inner(Box_BlockBuilder b) {
    BlockBuilder t = boxed_box_into_inner_BlockBuilder(b);
    Vec_u8 buffer = t.buffer;
    Vec_u32 restarts = t.restarts;
    Vec_u8 last_key = t.last_key;
    block_builder_end_u8(buffer);
    block_builder_end_u32(restarts);
    block_builder_end_u8(last_key);
}

void block_builder_reset_inner(BlockBuilder *b) {
    vec_clear_u8(&b->buffer);
    vec_clear_u32(&b->restarts);
    result_or_abort_u32(vec_push_u32(&b->restarts, 0));
    b->counter = 0;
    vec_clear_u8(&b->last_key);
}

/* How much of `key` is the start of the key before it.
   Gives: n <= key.len() */
static uint64_t block_builder_shared(slice_u8 *last, slice_u8 *key) {
    uint64_t n = 0;
    while ((n < key->len) && (n < last->len) && (((uint8_t)last->data[n]) == key->data[n])) {
        n = n + 1;
    }
    return n;
}

void block_builder_add_inner(BlockBuilder *b, slice_u8 *key, slice_u8 *value) {
    if (b->counter >= b->interval) {
        result_or_abort_u32(vec_push_u32(&b->restarts, (uint32_t)(vec_len_u8(&b->buffer))));
        b->counter = 0;
        vec_clear_u8(&b->last_key);
    }
    slice_u8 t = vec_as_slice_u8(&b->last_key);
    uint64_t same = block_builder_shared(&t, key);
    block_builder_put_varint32(&b->buffer, (uint32_t)same);
    block_builder_put_varint32(&b->buffer, (uint32_t)(key->len - same));
    block_builder_put_varint32(&b->buffer, (uint32_t)value->len);
    slice_u8 t_2 = (slice_u8){ .data = same == 0 ? key->data : key->data + same, .len = (uint64_t)(key->len - same) };
    block_builder_append(&b->buffer, &t_2);
    block_builder_append(&b->buffer, value);
    vec_clear_u8(&b->last_key);
    block_builder_append(&b->last_key, key);
    b->counter = b->counter + 1;
}

/* How long the block would be if it were finished now. */
uint64_t block_builder_size_inner(BlockBuilder *b) {
    uint64_t t = vec_len_u8(&b->buffer);
    return (t + ((vec_len_u32(&b->restarts)) * 4)) + 4;
}

bool block_builder_is_empty_inner(BlockBuilder *b) {
    return (vec_len_u8(&b->buffer)) == 0;
}

static void block_builder_put_fixed32(Vec_u8 *to, uint32_t v) {
    result_or_abort_u8(vec_push_u8(to, (uint8_t)v));
    result_or_abort_u8(vec_push_u8(to, (uint8_t)(v >> 8)));
    result_or_abort_u8(vec_push_u8(to, (uint8_t)(v >> 16)));
    result_or_abort_u8(vec_push_u8(to, (uint8_t)(v >> 24)));
}

/* Ends the block with its restart points. Its bytes stay valid until the
   builder changes. */
slice_u8 block_builder_finish_inner(BlockBuilder *b) {
    uint64_t i = 0;
    while (i < (vec_len_u32(&b->restarts))) {
        uint32_t *t = vec_at_u32(&b->restarts, i);
        block_builder_put_fixed32(&b->buffer, *t);
        i = i + 1;
    }
    block_builder_put_fixed32(&b->buffer, (uint32_t)(vec_len_u32(&b->restarts)));
    return vec_as_slice_u8(&b->buffer);
}

/* Gives the memory of a vector back. */
static void block_builder_end_u8(Vec_u8 v) {
    Vec_u8 v_2 = v;
    vec_clear_u8(&v_2);
    vec_deinit_u8(v_2);
}

/* Gives the memory of a vector back. */
static void block_builder_end_u32(Vec_u32 v) {
    Vec_u32 v_2 = v;
    vec_clear_u32(&v_2);
    vec_deinit_u32(v_2);
}

