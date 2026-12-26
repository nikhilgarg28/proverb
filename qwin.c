// debug! that never waits, on Windows: a queue, a helper thread that writes, and a wait of at most a second only when the program ends.
// qwin runs itself as: qwin child MODE COUNT END REPORT
#define _WIN32_WINNT 0x0A00
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#define CAP 8192
static char q[CAP][64];static int len[CAP];static volatile LONG head,tail,done,dropped;static int started,mode;static CRITICAL_SECTION m;static CONDITION_VARIABLE some;static HANDLE err;
static double now(void){LARGE_INTEGER f,t;QueryPerformanceFrequency(&f);QueryPerformanceCounter(&t);return (double)t.QuadPart/f.QuadPart;}
static DWORD WINAPI helper(void*a){(void)a;for(;;){char b[64];int n;EnterCriticalSection(&m);while(head==tail)SleepConditionVariableCS(&some,&m,INFINITE);n=len[head%CAP];memcpy(b,q[head%CAP],n);head++;LeaveCriticalSection(&m);DWORD w;WriteFile(err,b,n,&w,0);InterlockedIncrement(&done);}}
static void say(const char*s,int n){EnterCriticalSection(&m);if(!started)started=CreateThread(0,0,helper,0,0,0)!=0;if(!started||tail-head==CAP)dropped++;else{memcpy(q[tail%CAP],s,n);len[tail%CAP]=n;InterlockedIncrement(&tail);WakeConditionVariable(&some);}LeaveCriticalSection(&m);}
static void drain(void){double a=now();while(done<tail&&now()-a<1)Sleep(1);}
static LONG WINAPI crashed(EXCEPTION_POINTERS*e){(void)e;drain();return EXCEPTION_EXECUTE_HANDLER;}
static void aborted(int s){(void)s;drain();}
__attribute__((noinline)) static int deep(int x){volatile char b[4096];b[x&4095]=x;return deep(x+1)+b[(x*7)&4095];}
static int child(int n,const char*end,const char*rep){InitializeCriticalSection(&m);InitializeConditionVariable(&some);err=GetStdHandle(STD_ERROR_HANDLE);SetErrorMode(SEM_NOGPFAULTERRORBOX|SEM_FAILCRITICALERRORS);_set_abort_behavior(0,_WRITE_ABORT_MSG|_CALL_REPORTFAULT);
  if(mode){SetUnhandledExceptionFilter(crashed);signal(SIGABRT,aborted);ULONG g=65536;SetThreadStackGuarantee(&g);}
  double first=0,worst=0,a=now();for(int i=0;i<n;i++){char b[64];int k=sprintf(b,"line %d of the program\n",i);double x=now();say(b,k);double y=now()-x;if(!i)first=y;if(y>worst)worst=y;}double per=(now()-a)/n;
  if(rep){FILE*f=fopen(rep,"w");fprintf(f,"first call %.1f us, slowest %.1f us, %.2f us a line, %ld dropped",first*1e6,worst*1e6,per*1e6,dropped);fclose(f);}
  if(!strcmp(end,"crash"))*(volatile int*)8=1;if(!strcmp(end,"abort"))abort();if(!strcmp(end,"overflow"))return deep(n);if(mode)drain();ExitProcess(0);}
static HANDLE go(const char*self,int md,int n,const char*end,const char*rep,HANDLE*rd,int full){SECURITY_ATTRIBUTES sa={sizeof sa,0,TRUE};HANDLE wr;CreatePipe(rd,&wr,&sa,0);SetHandleInformation(*rd,HANDLE_FLAG_INHERIT,0);
  if(full){char z[4096]={0};DWORD w;CreatePipe(rd,&wr,&sa,4096);SetHandleInformation(*rd,HANDLE_FLAG_INHERIT,0);WriteFile(wr,z,4096,&w,0);}
  STARTUPINFOA si;memset(&si,0,sizeof si);si.cb=sizeof si;si.dwFlags=STARTF_USESTDHANDLES;si.hStdInput=GetStdHandle(STD_INPUT_HANDLE);si.hStdOutput=GetStdHandle(STD_OUTPUT_HANDLE);si.hStdError=wr;char cmd[700];sprintf(cmd,"\"%s\" child %d %d %s %s",self,md,n,end,rep?rep:"");PROCESS_INFORMATION pi;
  if(!CreateProcessA(0,cmd,0,0,TRUE,0,0,0,&si,&pi)){printf("CreateProcess failed %lu\n",GetLastError());exit(1);}CloseHandle(wr);CloseHandle(pi.hThread);return pi.hProcess;}
int main(int c,char**v){if(c>4&&!strcmp(v[1],"child")){mode=atoi(v[2]);return child(atoi(v[3]),v[4],c>5?v[5]:0);}
  const char*ends[]={"exit","abort","crash","overflow"};setvbuf(stdout,0,_IONBF,0);
  for(int md=0;md<2;md++)for(int e=0;e<4;e++)for(int n=1;n<=20;n+=19){int R=25,lost=0;double worst=0;for(int r=0;r<R;r++){HANDLE rd;double a=now();HANDLE p=go(v[0],md,n,ends[e],0,&rd,0);char b[4096];DWORD w;int got=0;while(ReadFile(rd,b,sizeof b,&w,0)&&w)for(DWORD i=0;i<w;i++)got+=b[i]=='\n';WaitForSingleObject(p,10000);double d=now()-a;if(d>worst)worst=d;CloseHandle(rd);CloseHandle(p);lost+=n-got;}
    printf("mode %d  %-9s %2d lines: %4d of %4d lost, slowest run %.2f s\n",md,ends[e],n,lost,n*R,worst);}
  for(int e=0;e<3;e++){HANDLE rd;double a=now();HANDLE p=go(v[0],1,20000,ends[e],"rep.txt",&rd,1);DWORD r=WaitForSingleObject(p,10000);double d=now()-a;char t[300]={0};FILE*f=fopen("rep.txt","r");if(f){fread(t,1,299,f);fclose(f);}
    printf("full pipe nobody reads, %-6s 20000 lines: %s; %s after %.2f s\n",ends[e],t,r==WAIT_OBJECT_0?"ends":"STILL THERE",d);if(r!=WAIT_OBJECT_0)TerminateProcess(p,1);CloseHandle(rd);CloseHandle(p);}
  return 0;}
