#pragma once
#include "../std.h"

Box_BlockBuilder block_builder_new_inner(uint64_t interval);
void block_builder_free_inner(Box_BlockBuilder b);
void block_builder_reset_inner(BlockBuilder *b);
void block_builder_add_inner(BlockBuilder *b, slice_u8 *key, slice_u8 *value);
uint64_t block_builder_size_inner(BlockBuilder *b);
bool block_builder_is_empty_inner(BlockBuilder *b);
slice_u8 block_builder_finish_inner(BlockBuilder *b);
