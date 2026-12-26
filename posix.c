// Can a line be written to stderr without a risk of blocking forever, and
// without changing how other programs use the same stderr? macOS and Linux.
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include <aio.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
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
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
enum {PIPE,SOCK,PTY}; static const char*K[]={"pipe","socket","terminal"};
static int rd,wr; static char line[256];
static void make(int k){int p[2];
  if(k==PIPE){if(pipe(p))exit(9);rd=p[0];wr=p[1];}
  if(k==SOCK){if(socketpair(AF_UNIX,SOCK_STREAM,0,p))exit(9);rd=p[0];wr=p[1];}
  if(k==PTY){struct termios t;if(openpty(&rd,&wr,0,0,0))exit(9);tcgetattr(wr,&t);cfmakeraw(&t);tcsetattr(wr,TCSANOW,&t);}
  memset(line,'x',255);line[255]='\n';}
static int nb(int fd){return !!(fcntl(fd,F_GETFL)&O_NONBLOCK);}
// writes until the target is full; reports how it stopped
static void fill(int fd,const char*how){int n=0;for(;n<100000;n++){ssize_t r=write(fd,line,256);if(r<0){printf("  %-34s stops after %d lines: %s; original nonblocking=%d\n",how,n,strerror(errno),nb(wr));return;}}printf("  %s: never full\n",how);}
static void t_devfd(int k){char s[32];snprintf(s,32,"/dev/fd/%d",wr);int f=open(s,O_WRONLY|O_NONBLOCK|O_NOCTTY);if(f<0){printf("  open /dev/fd nonblocking: %s\n",strerror(errno));return;}printf("  /dev/fd copy nonblocking=%d\n",nb(f));fflush(stdout);fill(f,"/dev/fd reopened");}
static void t_tty(int k){if(k!=PTY)return;int f=open(ttyname(wr),O_WRONLY|O_NONBLOCK|O_NOCTTY);if(f<0){printf("  open ttyname: %s\n",strerror(errno));return;}fill(f,"terminal opened by its name");}
static void t_send(int k){if(k!=SOCK)return;for(int n=0;n<100000;n++)if(send(wr,line,256,MSG_DONTWAIT)<0){printf("  send(MSG_DONTWAIT) stops after %d lines: %s\n",n,strerror(errno));return;}}
static void t_aio(int k){for(int n=0;n<100000;n++){struct aiocb*c=calloc(1,sizeof *c);c->aio_fildes=wr;c->aio_buf=line;c->aio_nbytes=256;if(aio_write(c)){printf("  aio_write: refused at line %d: %s\n",n,strerror(errno));return;}
  const struct aiocb*l[1]={c};struct timespec t={0,300000000};if(aio_suspend(l,1,&t)){printf("  aio_write: line %d not done in 0.3 s (%s), caller goes on\n",n,strerror(errno));return;}int e=aio_error(c);if(e){printf("  aio_write: line %d failed: %s\n",n,strerror(e));return;}aio_return(c);}}
static void onsig(int s){(void)s;}
static pthread_t mainthr;static void*kick(void*a){(void)a;for(;;){usleep(300000);pthread_kill(mainthr,SIGUSR1);}return 0;}
static void t_sig(int k){struct sigaction sa;memset(&sa,0,sizeof sa);sa.sa_handler=onsig;sigaction(SIGUSR1,&sa,0);mainthr=pthread_self();pthread_t t;pthread_create(&t,0,kick,0);fill(wr,"plain write, signal every 0.3 s");}
// the helper: owns the blocking write; callers wait for it at most `limit`
static pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;static pthread_cond_t c1=PTHREAD_COND_INITIALIZER,c2=PTHREAD_COND_INITIALIZER;static int full;
static void*helper(void*a){(void)a;pthread_mutex_lock(&m);for(;;){while(!full)pthread_cond_wait(&c1,&m);pthread_mutex_unlock(&m);ssize_t r=write(wr,line,256);(void)r;pthread_mutex_lock(&m);full=0;pthread_cond_signal(&c2);}return 0;}
static int say(double limit){int ok=1;pthread_mutex_lock(&m);if(!full){full=1;pthread_cond_signal(&c1);}else ok=0;
  struct timeval tv;gettimeofday(&tv,0);double e=tv.tv_sec+tv.tv_usec*1e-6+limit;struct timespec ts={(time_t)e,(long)((e-(time_t)e)*1e9)};
  while(ok&&full)if(pthread_cond_timedwait(&c2,&m,&ts)==ETIMEDOUT)ok=0;pthread_mutex_unlock(&m);return ok;}
static void t_helper(int k){pthread_t t;pthread_create(&t,0,helper,0);int n=0;double a;for(;;n++){a=now();if(!say(1.0))break;}double b=now();int again=say(1.0);printf("  helper thread: %d lines, then the caller goes on after %.2f s; the next call returns %d after %.6f s\n",n,b-a,again,now()-b);}
static void*drain(void*a){(void)a;static char b[65536];while(read(rd,b,sizeof b)>0);return 0;}
static void t_cost(int k){pthread_t t,u;pthread_create(&u,0,drain,0);int N=20000;double a=now();for(int i=0;i<N;i++){ssize_t r=write(wr,line,256);(void)r;}double b=now();pthread_create(&t,0,helper,0);for(int i=0;i<N;i++)say(1.0);double c=now();printf("  cost per line: plain write %.2f us, through the helper %.2f us\n",(b-a)/N*1e6,(c-b)/N*1e6);}
// the check first, then a plain write: is there a race with other writers?
static void t_race(int k){volatile int*bar=mmap(0,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANON,-1,0);int hung=0,rounds=300;for(int r=0;r<rounds;r++){int go[2];if(pipe(go))exit(9);*bar=0;make(k);pid_t p[4];for(int i=0;i<4;i++)if(!(p[i]=fork())){__sync_fetch_and_add(bar,1);while(*bar<4);for(;;){struct pollfd f={wr,POLLOUT,0};if(poll(&f,1,0)<1||!(f.revents&POLLOUT))_exit(0);ssize_t w=write(wr,line,256);(void)w;}}
  close(go[0]);close(go[1]);double e=now()+0.05;int left=4;while(left&&now()<e){int s;pid_t q=waitpid(-1,&s,WNOHANG);if(q>0){left--;for(int i=0;i<4;i++)if(p[i]==q)p[i]=0;}else usleep(500);}
  if(left){usleep(100000);for(int i=0;i<4;i++)if(p[i]&&waitpid(p[i],0,WNOHANG)==p[i]){left--;p[i]=0;}}
  if(left)hung++;for(int i=0;i<4;i++)if(p[i]){kill(p[i],SIGKILL);waitpid(p[i],0,0);}close(rd);close(wr);if(hung>=20){rounds=r+1;break;}}
  printf("  poll, then a plain write, 4 processes at once: stuck in %d of %d rounds\n",hung,rounds);}
struct{const char*n;void(*f)(int);}T[]={{"/dev/fd",t_devfd},{"terminal by name",t_tty},{"send",t_send},{"aio",t_aio},{"signal",t_sig},{"helper",t_helper},{"cost",t_cost},{"race",t_race}};
int main(void){setvbuf(stdout,0,_IOLBF,0);signal(SIGPIPE,SIG_IGN);for(int k=0;k<3;k++){printf("%s\n",K[k]);for(unsigned i=0;i<sizeof T/sizeof*T;i++){fflush(stdout);double a=now();pid_t p=fork();if(!p){make(k);T[i].f(k);fflush(stdout);double z=now();printf("    [exit starts]\n");(void)z;exit(0);}
  double lim=T[i].f==t_race?60:8;int s;for(;;){pid_t q=waitpid(p,&s,WNOHANG);if(q==p)break;if(now()-a>lim){printf("  %s: STILL BLOCKED after %.0f s, killed\n",T[i].n,lim);kill(p,SIGKILL);double b=now();while(waitpid(p,&s,WNOHANG)!=p&&now()-b<5)usleep(1000);if(now()-b>=5)printf("  (and could not be killed)\n");break;}usleep(1000);}}}}
