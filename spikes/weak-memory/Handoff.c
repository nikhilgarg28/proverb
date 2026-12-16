#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int flag;
int data;
void *writer(void *p) {
  data = 42;
  atomic_store_explicit(&flag, 1, memory_order_release);
  return 0;
}
void *reader(void *p) {
  if (atomic_load_explicit(&flag, memory_order_acquire)) assert(data == 42);
  return 0;
}
int main(void) {
  pthread_t a,b;
  pthread_create(&a,0,writer,0);
  pthread_create(&b,0,reader,0);
  pthread_join(a,0);
  pthread_join(b,0);
  return 0;
}
