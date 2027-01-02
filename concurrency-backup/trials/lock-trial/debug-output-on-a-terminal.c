#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <fcntl.h>
#include <poll.h>
#include <time.h>
#include <pty.h>
#include <termios.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec/1e6;}
static int line(int fd,char*b,size_t n,int ms){double end=now()+ms;size_t o=0;for(;;){ssize_t r=write(fd,b+o,n-o);if(r>0){o+=r;if(o==n)return 1;continue;}if(r<0&&errno!=EAGAIN)return -errno;
  int left=(int)(end-now());if(left<=0)return 0;struct pollfd p={fd,POLLOUT,0};poll(&p,1,left);}}
int main(){char b[256];memset(b,'x',255);b[255]='\n';int m,s,p[2];openpty(&m,&s,0,0,0);pipe(p);int f[2]={s,p[1]};char*nm[]={"terminal","pipe"};
 for(int i=0;i<2;i++){char path[64];sprintf(path,"/proc/self/fd/%d",f[i]);int fd=open(path,O_WRONLY|O_NONBLOCK|O_NOCTTY|O_CLOEXEC);
  double a=now();int k=0,r=1;while(k<4000&&(r=line(fd,b,256,200))==1)k++;
  printf("%s, opened again without blocking: %d lines, then %s after %.0f ms; original still blocks: %s\n",nm[i],k,r==0?"gave up":strerror(-r),now()-a,(fcntl(f[i],F_GETFL)&O_NONBLOCK)?"no":"yes");}
 }
