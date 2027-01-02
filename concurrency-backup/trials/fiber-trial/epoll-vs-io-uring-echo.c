#define _GNU_SOURCE
#include <liburing.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <errno.h>
#include <sched.h>
enum { MSG=64, BUFS=1024, BUFSZ=2048 };
static int N; static int srv[4096], cli[4096]; static volatile int stop; static long served; static double cpu;
static double t(int c){struct timespec s;clock_gettime(c,&s);return s.tv_sec+s.tv_nsec*1e-9;}
static void pairs(int n){int l=socket(AF_INET,SOCK_STREAM,0);struct sockaddr_in a={.sin_family=AF_INET};a.sin_addr.s_addr=htonl(INADDR_LOOPBACK);bind(l,(void*)&a,sizeof a);socklen_t z=sizeof a;getsockname(l,(void*)&a,&z);listen(l,4096);
 for(int i=0;i<n;i++){cli[i]=socket(AF_INET,SOCK_STREAM,0);connect(cli[i],(void*)&a,sizeof a);srv[i]=accept(l,0,0);int o=1;setsockopt(cli[i],6,TCP_NODELAY,&o,4);setsockopt(srv[i],6,TCP_NODELAY,&o,4);}close(l);}
static void *client(void*_){ // keeps one message in flight on every connection
 int ep=epoll_create1(0);char b[MSG]={0};for(int i=0;i<N;i++){struct epoll_event e={EPOLLIN,{.fd=cli[i]}};epoll_ctl(ep,EPOLL_CTL_ADD,cli[i],&e);send(cli[i],b,MSG,0);}
 struct epoll_event ev[512];while(!stop){int k=epoll_wait(ep,ev,512,50);for(int i=0;i<k;i++){char c[256];int r=recv(ev[i].data.fd,c,256,MSG_DONTWAIT);if(r>0)send(ev[i].data.fd,b,MSG,0);}}close(ep);return 0;}
static void *s_epoll(void*_){int ep=epoll_create1(0);for(int i=0;i<N;i++){struct epoll_event e={EPOLLIN,{.fd=srv[i]}};epoll_ctl(ep,EPOLL_CTL_ADD,srv[i],&e);}
 struct epoll_event ev[512];double c0=t(CLOCK_THREAD_CPUTIME_ID);while(!stop){int k=epoll_wait(ep,ev,512,50);for(int i=0;i<k;i++){char b[BUFSZ];int r=recv(ev[i].data.fd,b,BUFSZ,MSG_DONTWAIT);if(r>0){send(ev[i].data.fd,b,r,0);served++;}}}
 cpu=t(CLOCK_THREAD_CPUTIME_ID)-c0;close(ep);return 0;}
static void ringinit(struct io_uring*r){struct io_uring_params p={0};p.flags=IORING_SETUP_SINGLE_ISSUER|IORING_SETUP_DEFER_TASKRUN;int e=io_uring_queue_init_params(4096,r,&p);if(e){printf("init %s\n",strerror(-e));exit(1);}}
static void *s_plain(void*_){struct io_uring r;ringinit(&r);char(*b)[BUFSZ]=malloc((size_t)N*BUFSZ);
 for(int i=0;i<N;i++){struct io_uring_sqe*s=io_uring_get_sqe(&r);io_uring_prep_recv(s,srv[i],b[i],BUFSZ,0);s->user_data=i;}
 double c0=t(CLOCK_THREAD_CPUTIME_ID);while(!stop){struct __kernel_timespec ts={0,50000000};struct io_uring_cqe*c;io_uring_submit_and_wait_timeout(&r,&c,1,&ts,0);unsigned h,k=0;
  io_uring_for_each_cqe(&r,h,c){k++;long u=c->user_data;int i=u&0xffffff;struct io_uring_sqe*s=io_uring_get_sqe(&r);if(!s){io_uring_submit(&r);s=io_uring_get_sqe(&r);}
   if(u>>24){io_uring_prep_recv(s,srv[i],b[i],BUFSZ,0);s->user_data=i;}else{if(c->res<=0){io_uring_prep_nop(s);s->user_data=i|(1<<24);continue;}io_uring_prep_send(s,srv[i],b[i],c->res,0);s->user_data=i|(1<<24);served++;}}
  io_uring_cq_advance(&r,k);}
 cpu=t(CLOCK_THREAD_CPUTIME_ID)-c0;io_uring_queue_exit(&r);free(b);return 0;}
static void *s_multi(void*_){struct io_uring r;ringinit(&r);int e;char*mem=aligned_alloc(4096,BUFS*BUFSZ);struct io_uring_buf_ring*br=io_uring_setup_buf_ring(&r,BUFS,0,0,&e);if(!br){printf("bufring %s\n",strerror(-e));exit(1);}
 for(int i=0;i<BUFS;i++)io_uring_buf_ring_add(br,mem+i*BUFSZ,BUFSZ,i,BUFS-1,i);io_uring_buf_ring_advance(br,BUFS);
 #define ARM(i) {struct io_uring_sqe*s=io_uring_get_sqe(&r);io_uring_prep_recv_multishot(s,srv[i],0,0,0);s->flags|=IOSQE_BUFFER_SELECT;s->buf_group=0;s->user_data=i;}
 for(int i=0;i<N;i++)ARM(i);
 double c0=t(CLOCK_THREAD_CPUTIME_ID);while(!stop){struct __kernel_timespec ts={0,50000000};struct io_uring_cqe*c;io_uring_submit_and_wait_timeout(&r,&c,1,&ts,0);unsigned h,k=0;
  io_uring_for_each_cqe(&r,h,c){k++;long u=c->user_data;if(u>>24){int id=(u>>24)-1;io_uring_buf_ring_add(br,mem+id*BUFSZ,BUFSZ,id,BUFS-1,0);io_uring_buf_ring_advance(br,1);continue;}
   int i=u;if(c->res>0){int id=c->flags>>16;struct io_uring_sqe*s=io_uring_get_sqe(&r);if(!s){io_uring_submit(&r);s=io_uring_get_sqe(&r);}io_uring_prep_send(s,srv[i],mem+id*BUFSZ,c->res,0);s->user_data=((long)(id+1)<<24)|i;served++;}
   if(!(c->flags&IORING_CQE_F_MORE))ARM(i);}
  io_uring_cq_advance(&r,k);}
 cpu=t(CLOCK_THREAD_CPUTIME_ID)-c0;io_uring_queue_exit(&r);return 0;}
int main(int c,char**v){int ns[]={16,1000};void*(*f[])(void*)={s_epoll,s_plain,s_multi};char*nm[]={"epoll","io_uring, one read at a time","io_uring, shared buffers, standing read"};
 for(int q=0;q<2;q++)for(int rep=0;rep<2;rep++)for(int k=0;k<3;k++){N=ns[q];pairs(N);stop=0;served=0;pthread_t a,b;pthread_create(&a,0,f[k],0);usleep(20000);pthread_create(&b,0,client,0);double t0=t(CLOCK_MONOTONIC);usleep(1500000);stop=1;pthread_join(a,0);pthread_join(b,0);double d=t(CLOCK_MONOTONIC)-t0;
  printf("%4d conns %-42s %7.0f k msg/s  %.2f us server CPU each\n",N,nm[k],served/d/1000,cpu/served*1e6);for(int i=0;i<N;i++){close(srv[i]);close(cli[i]);}}}
