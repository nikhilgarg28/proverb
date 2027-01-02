// Can a program end while its helper thread is stuck in a write to stderr?
// The reading end belongs to another process (the parent), which never reads.
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <util.h>
#else
#include <pty.h>
#endif
static double now(void){struct timeval t;gettimeofday(&t,0);return t.tv_sec+t.tv_usec*1e-6;}
static void*helper(void*a){(void)a;char b[256];memset(b,'x',256);for(;;){ssize_t r=write(2,b,256);(void)r;}return 0;}
static const char*K[]={"pipe","socket","terminal","terminal, output stopped with ^S"};
static const char*W[]={"exit()","_exit()","abort()","killed by SIGTERM","crash"};
static int make(int k,int*rd,int*wr){int p[2];
  if(k==0){if(pipe(p))return -1;*rd=p[0];*wr=p[1];return 0;}
  if(k==1){if(socketpair(AF_UNIX,SOCK_STREAM,0,p))return -1;*rd=p[0];*wr=p[1];return 0;}
  if(openpty(rd,wr,0,0,0))return -1;
  if(k==2){struct termios t;tcgetattr(*wr,&t);cfmakeraw(&t);tcsetattr(*wr,TCSANOW,&t);}
  else if(write(*rd,"\x13",1)!=1)return -1;      // ^S typed on the other side
  return 0;}
int main(void){setvbuf(stdout,0,_IOLBF,0);
  for(int k=0;k<4;k++)for(int w=0;w<5;w++){int rd,wr;if(make(k,&rd,&wr)){printf("%s: no\n",K[k]);continue;}
    fflush(stdout);pid_t p=fork();
    if(!p){close(rd);dup2(wr,2);close(wr);pthread_t t;pthread_create(&t,0,helper,0);usleep(400000);
      if(w==0)exit(0);if(w==1)_exit(0);if(w==2)abort();if(w==4)*(volatile int*)8=1;sleep(60);}
    close(wr);usleep(500000);double a=now()-0.1;if(w==3){kill(p,SIGTERM);a=now();}
    int s,done=0;while(now()-a<4){if(waitpid(p,&s,WNOHANG)==p){done=1;break;}usleep(500);}
    if(done)printf("%-34s %-18s ends after %.2f s\n",K[k],W[w],now()-a);
    else{kill(p,SIGKILL);double b=now();int q=0;while(now()-b<2){if(waitpid(p,&s,WNOHANG)==p){q=1;break;}usleep(500);}
      printf("%-34s %-18s STILL THERE after 4 s, %s\n",K[k],W[w],q?"kill -9 ends it":"also after kill -9");
      if(!q){close(rd);b=now();while(now()-b<3)if(waitpid(p,&s,WNOHANG)==p){q=1;break;}printf("%-53s when the reader closes: %s\n","",q?"ends":"still there");rd=-1;}}
    if(rd>=0)close(rd);}
  return 0;}
