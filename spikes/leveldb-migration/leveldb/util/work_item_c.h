// The C++ that util/work_queue.prvb calls, defined in env_posix.cc.

#ifndef STORAGE_LEVELDB_UTIL_WORK_ITEM_C_H_
#define STORAGE_LEVELDB_UTIL_WORK_ITEM_C_H_

#ifdef __cplusplus
extern "C" {
#endif

struct work_item;  // A function and its argument, as given to Schedule()

void work_item_run(struct work_item* item);  // Calls it, then deletes the item

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_UTIL_WORK_ITEM_C_H_
