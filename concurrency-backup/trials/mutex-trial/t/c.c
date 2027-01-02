#include <pthread.h>
#include <stdio.h>
#include <time.h>
static pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;static volatile unsigned long s;static unsigned long k;
static void*w(void*a){for(unsigned long i=0;i<k;i++){pthread_mutex_lock(&m);s++;pthread_mutex_unlock(&m);}return a;}
static double run(int n,unsigned long t){pthread_t p[8];struct timespec a,b;k=t;clock_gettime(CLOCK_MONOTONIC,&a);for(int i=0;i<n;i++)pthread_create(p+i,0,w,0);for(int i=0;i<n;i++)pthread_join(p[i],0);clock_gettime(CLOCK_MONOTONIC,&b);return b.tv_sec-a.tv_sec+(b.tv_nsec-a.tv_nsec)/1e9;}
int main(){for(int i=0;i<3;i++){double x=run(1,50000000);printf("c solo %.2f contended %.2f\n",x,run(4,2000000));}}
