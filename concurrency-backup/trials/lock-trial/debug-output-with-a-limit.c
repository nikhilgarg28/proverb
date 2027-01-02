#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <fcntl.h>
#include <poll.h>
#include <time.h>
#include <pty.h>
#include <sys/uio.h>
#include <sys/socket.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec/1e6;}
static ssize_t nw(int fd,char*b,size_t n){struct iovec v={b,n};return pwritev2(fd,&v,1,-1,RWF_NOWAIT);}
// one debug line: wait at most `ms` for room, else drop
static int line(int fd,char*b,size_t n,int ms){double end=now()+ms;for(;;){ssize_t r=nw(fd,b,n);if(r==(ssize_t)n)return 1;if(r<0&&errno!=EAGAIN)return -errno;
  int left=(int)(end-now());if(left<=0)return 0;struct pollfd p={fd,POLLOUT,0};poll(&p,1,left);}}
int main(){char b[256];memset(b,'x',255);b[255]='\n';
 int p[2];pipe(p);int s[2];socketpair(AF_UNIX,SOCK_STREAM,0,s);int m,sl;openpty(&m,&sl,0,0,0);int f=open("/tmp/dbgsink/f",O_CREAT|O_RDWR|O_TRUNC,0600);int n=open("/dev/null",O_WRONLY);
 struct{char*n;int fd;}t[]={{"pipe",p[1]},{"socket",s[0]},{"terminal",sl},{"file",f},{"/dev/null",n}};
 for(int i=0;i<5;i++){double a=now();int k=0,r=1;while(k<4000&&(r=line(t[i].fd,b,256,200))==1)k++;
  printf("%-10s wrote %d lines, then %s after %.0f ms, blocking flag of fd kept: %s\n",t[i].n,k,r==1?"all fine":r==0?"gave up":strerror(-r),now()-a,(fcntl(t[i].fd,F_GETFL)&O_NONBLOCK)?"no":"yes");}
 // cost of a line on a pipe that is read
 int q[2];pipe(q);if(!fork()){char c[65536];close(q[1]);while(read(q[0],c,65536)>0);_exit(0);}
 int N=200000,lost=0;double a=now();for(int i=0;i<N;i++)if(line(q[1],b,256,200)!=1)lost++;double z=now();
 a=now()-0;double c0=now();for(int i=0;i<N;i++)write(q[1],b,256);double c1=now();
 printf("read pipe: %d lost of %d; plain write %.2f us\n",lost,N,(c1-c0)*1e3/N);
 c0=now();for(int i=0;i<N;i++)line(q[1],b,256,200);c1=now();printf("with limit %.2f us\n",(c1-c0)*1e3/N);}
