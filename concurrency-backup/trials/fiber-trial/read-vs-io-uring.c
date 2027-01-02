#define _GNU_SOURCE
#include <linux/io_uring.h>
#include <sys/syscall.h>
#include <sys/mman.h>
#include <unistd.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdatomic.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int rfd; static unsigned *sqt,*sqm,*sqa,*cqh,*cqt,*cqm; static struct io_uring_sqe*sqes; static struct io_uring_cqe*cqes;
static void ring(unsigned flags){struct io_uring_params p;memset(&p,0,sizeof p);p.flags=flags;rfd=syscall(__NR_io_uring_setup,64,&p);if(rfd<0){perror("setup");exit(1);}
 size_t sz=p.sq_off.array+p.sq_entries*4,cz=p.cq_off.cqes+p.cq_entries*sizeof(struct io_uring_cqe);if(cz>sz)sz=cz;
 char*r=mmap(0,sz,3,MAP_SHARED|MAP_POPULATE,rfd,IORING_OFF_SQ_RING);
 sqes=mmap(0,p.sq_entries*sizeof*sqes,3,MAP_SHARED|MAP_POPULATE,rfd,IORING_OFF_SQES);
 sqt=(void*)(r+p.sq_off.tail);sqm=(void*)(r+p.sq_off.ring_mask);sqa=(void*)(r+p.sq_off.array);
 cqh=(void*)(r+p.cq_off.head);cqt=(void*)(r+p.cq_off.tail);cqm=(void*)(r+p.cq_off.ring_mask);cqes=(void*)(r+p.cq_off.cqes);}
static void batch(int fd,char*buf,off_t*offs,int n){unsigned t=*sqt;for(int i=0;i<n;i++){unsigned k=t&*sqm;struct io_uring_sqe*s=&sqes[k];memset(s,0,sizeof*s);s->opcode=IORING_OP_READ;s->fd=fd;s->addr=(unsigned long)(buf+4096*i);s->len=4096;s->off=offs[i];s->user_data=i;sqa[k]=k;t++;}
 atomic_store_explicit((_Atomic unsigned*)sqt,t,memory_order_release);
 int got=0,sub=n;while(got<n){int r=syscall(__NR_io_uring_enter,rfd,sub,n-got,IORING_ENTER_GETEVENTS,0,0);if(r<0){perror("enter");exit(1);}sub-=r;
  unsigned h=*cqh;while(h!=atomic_load_explicit((_Atomic unsigned*)cqt,memory_order_acquire)){if(cqes[h&*cqm].res!=4096){printf("res %d\n",cqes[h&*cqm].res);exit(1);}h++;got++;}atomic_store_explicit((_Atomic unsigned*)cqh,h,memory_order_release);}}
int main(){const char*f="/tmp/uring/data.bin";long pages=65536;// 256 MiB
 int w=open(f,O_CREAT|O_RDWR|O_TRUNC,0600);char*b;posix_memalign((void**)&b,4096,4096*64);memset(b,7,4096*64);for(long i=0;i<pages/64;i++)if(write(w,b,4096*64)<0)return 1;fsync(w);
 ring(IORING_SETUP_SINGLE_ISSUER|IORING_SETUP_DEFER_TASKRUN);unsigned s=1;off_t o[32];
 #define R() ((off_t)(rand_r(&s)%pages)*4096)
 for(int d=0;d<2;d++){int fd=open(f,O_RDONLY|(d?O_DIRECT:0));if(fd<0){perror("open");return 1;}
  if(!d)for(long i=0;i<pages;i++)pread(fd,b,4096,i*4096);
  long N=d?6400:640000;
  for(int rep=0;rep<3;rep++){double a=now();for(long i=0;i<N;i++)if(pread(fd,b,4096,R())!=4096)return 2;double c=now();
   for(long i=0;i<N;i++){o[0]=R();batch(fd,b,o,1);}double e=now();
   for(long i=0;i<N/32;i++){for(int j=0;j<32;j++)o[j]=R();batch(fd,b,o,32);}double g=now();
   printf("%s: pread %.0f ns, io_uring one at a time %.0f ns, io_uring 32 at once %.0f ns each\n",d?"disk  ":"cached",(c-a)/N,(e-c)/N,(g-e)/N);}
 }}
