// Can a line be written to stderr without a risk of blocking forever, and
// without changing how other programs use the same stderr? Windows.
#define _WIN32_WINNT 0x0A00
#include <windows.h>
#include <stdio.h>
#include <string.h>
static FILE*out;static char line[256];
static double now(void){LARGE_INTEGER f,c;QueryPerformanceFrequency(&f);QueryPerformanceCounter(&c);return (double)c.QuadPart/f.QuadPart;}
static HANDLE rd,wr;
static void mkpipe(void){SECURITY_ATTRIBUTES sa={sizeof sa,0,TRUE};CreatePipe(&rd,&wr,&sa,0);}
// the helper: owns the blocking write; callers wait for it at most `ms`
static HANDLE hthr,evgo,evdone;static HANDLE target;static volatile LONG busy;static volatile DWORD werr;static volatile DWORD wn;
static DWORD WINAPI helper(void*a){(void)a;for(;;){WaitForSingleObject(evgo,INFINITE);DWORD n=0;BOOL ok=WriteFile(target,line,256,&n,0);werr=ok?0:GetLastError();wn=n;busy=0;SetEvent(evdone);}return 0;}
static void start(HANDLE t){target=t;busy=0;evgo=CreateEventW(0,0,0,0);evdone=CreateEventW(0,0,0,0);hthr=CreateThread(0,0,helper,0,0,0);}
static int say(DWORD ms){if(busy)return -1;busy=1;SetEvent(evgo);return WaitForSingleObject(evdone,ms)==WAIT_OBJECT_0&&!werr;}
static void t_helper(const char*what,HANDLE t){start(t);int n=0;double a;for(;n<100000;n++){a=now();if(say(1000)!=1)break;}double b=now();
  if(n==100000){fprintf(out,"%s: never full\n",what);fflush(out);return;}
  int again=say(1000);double c=now();fprintf(out,"%s: %d lines, then the caller goes on after %.2f s (err %lu); the next call returns %d after %.6f s\n",what,n,b-a,werr,again,c-b);fflush(out);
  BOOL ok=0;int tries=0;DWORD e=0;for(;tries<20&&busy;tries++){ok=CancelSynchronousIo(hthr);e=GetLastError();WaitForSingleObject(evdone,50);}
  fprintf(out,"%s: CancelSynchronousIo -> %d (err %lu) after %d tries; helper free again=%d, its write failed with %lu, %lu bytes written\n",what,ok,ok?0:e,tries,!busy,werr,wn);fflush(out);}
static DWORD WINAPI stuck(void*a){DWORD n;for(;;)if(!WriteFile((HANDLE)a,line,256,&n,0)){fprintf(out,"  (other writer: WriteFile failed %lu)\n",GetLastError());fflush(out);return 0;}}
static DWORD WINAPI drain(void*a){static char b[65536];DWORD n;while(ReadFile((HANDLE)a,b,sizeof b,&n,0));return 0;}
static DWORD WINAPI selfcancel(void*a){for(;;){Sleep(300);CancelSynchronousIo((HANDLE)a);}return 0;}
static int child(const char*t,const char*log){out=log?fopen(log,"a"):stdout;memset(line,'x',254);line[254]='\r';line[255]='\n';
  if(!strcmp(t,"reopen")){mkpipe();HANDLE h=ReOpenFile(wr,GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,FILE_FLAG_OVERLAPPED);fprintf(out,"pipe: ReOpenFile overlapped -> %s (err %lu)\n",h==INVALID_HANDLE_VALUE?"refused":"ok",h==INVALID_HANDLE_VALUE?GetLastError():0);}
  if(!strcmp(t,"nowait")){mkpipe();HANDLE d;DuplicateHandle(GetCurrentProcess(),wr,GetCurrentProcess(),&d,0,TRUE,DUPLICATE_SAME_ACCESS);DWORD m=PIPE_NOWAIT;BOOL ok=SetNamedPipeHandleState(wr,&m,0,0);DWORD e=ok?0:GetLastError(),st=99;BOOL g=GetNamedPipeHandleStateW(d,&st,0,0,0,0,0);fprintf(out,"pipe: set PIPE_NOWAIT -> %d (err %lu); another handle to the same pipe now has state %lu (read %d, err %lu)\n",ok,e,st,g,g?0:GetLastError());
    int n=0;DWORD w;for(;n<100000;n++){w=0;BOOL r=WriteFile(wr,line,256,&w,0);if(!r||w<256){fprintf(out,"pipe: nonblocking write stops after %d lines: ok=%d written=%lu err=%lu\n",n,r,w,r?0:GetLastError());break;}}}
  if(!strcmp(t,"helper-pipe")){mkpipe();t_helper("pipe, helper",wr);}
  if(!strcmp(t,"lock-pipe")){mkpipe();CreateThread(0,0,stuck,wr,0,0);Sleep(300);t_helper("pipe with another thread stuck in a plain write, helper",wr);}
  if(!strcmp(t,"cost")){mkpipe();CreateThread(0,0,drain,rd,0,0);int N=20000;DWORD w;double a=now();for(int i=0;i<N;i++)WriteFile(wr,line,256,&w,0);double b=now();start(wr);for(int i=0;i<N;i++)say(1000);double c=now();fprintf(out,"pipe, cost per line: plain write %.2f us, through the helper %.2f us\n",(b-a)/N*1e6,(c-b)/N*1e6);}
  if(!strcmp(t,"self")){mkpipe();HANDLE me;DuplicateHandle(GetCurrentProcess(),GetCurrentThread(),GetCurrentProcess(),&me,0,0,DUPLICATE_SAME_ACCESS);CreateThread(0,0,selfcancel,me,0,0);DWORD w;for(int n=0;;n++)if(!WriteFile(wr,line,256,&w,0)){fprintf(out,"pipe, plain write that another thread cancels: %d lines, then error %lu\n",n,GetLastError());break;}}
  if(!strcmp(t,"con")||!strcmp(t,"mark")||!strcmp(t,"con-lock")){HANDLE h=CreateFileW(L"CONOUT$",GENERIC_READ|GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,0,OPEN_EXISTING,0,0);DWORD m=0;BOOL c=GetConsoleMode(h,&m);
    if(!strcmp(t,"mark")){HWND w=GetConsoleWindow();DWORD_PTR r=0;LRESULT s=SendMessageTimeoutW(w,WM_SYSCOMMAND,0xFFF2,0,SMTO_NORMAL,3000,&r);fprintf(out,"console window %s, select mode asked for: %s\n",w?"found":"missing",s?"yes":"no answer");Sleep(300);}
    fprintf(out,"CONOUT$ %s, console mode %lx\n",h==INVALID_HANDLE_VALUE?"refused":"open",c?m:0xffffffff);fflush(out);
    if(!strcmp(t,"con-lock")){CreateThread(0,0,stuck,h,0,0);Sleep(3000);}
    t_helper(!strcmp(t,"mark")?"console with a selection, helper":!strcmp(t,"con-lock")?"console with another thread stuck, helper":"console nobody reads, helper",h);}
  fprintf(out,"    [exit starts]\n");fflush(out);return 0;}
typedef HRESULT(WINAPI*CPC)(COORD,HANDLE,HANDLE,DWORD,void**);
static void run(const char*self,const char*t,int mode){char cmd[600],log[]="child.log";DeleteFileA(log);sprintf(cmd,"\"%s\" %s %s",self,t,log);STARTUPINFOEXA si;memset(&si,0,sizeof si);si.StartupInfo.cb=mode==1?sizeof si:sizeof(STARTUPINFOA);DWORD fl=0;
  if(mode==1){HANDLE ir,iw,or_,ow;CreatePipe(&ir,&iw,0,0);CreatePipe(&or_,&ow,0,0);CPC f=(CPC)GetProcAddress(GetModuleHandleA("kernel32"),"CreatePseudoConsole");void*pc=0;COORD sz={80,25};HRESULT h=f(sz,ir,ow,0,&pc);if(h){printf("CreatePseudoConsole failed %lx\n",h);return;}
    SIZE_T n=0;InitializeProcThreadAttributeList(0,1,0,&n);si.lpAttributeList=malloc(n);InitializeProcThreadAttributeList(si.lpAttributeList,1,0,&n);UpdateProcThreadAttribute(si.lpAttributeList,0,0x20016,pc,sizeof pc,0,0);si.StartupInfo.dwFlags=STARTF_USESTDHANDLES;fl=EXTENDED_STARTUPINFO_PRESENT;}
  if(mode==2)fl=CREATE_NEW_CONSOLE;
  PROCESS_INFORMATION pi;if(!CreateProcessA(0,cmd,0,0,FALSE,fl,0,0,&si.StartupInfo,&pi)){printf("CreateProcess failed %lu\n",GetLastError());return;}
  double a=now();DWORD w=WaitForSingleObject(pi.hProcess,20000);double b=now();char buf[4000]={0};FILE*f=fopen(log,"r");if(f){size_t n=fread(buf,1,3999,f);buf[n]=0;fclose(f);}printf("== %s\n%s",t,buf);
  if(w==WAIT_OBJECT_0)printf("  process gone after %.2f s\n",b-a);else{TerminateProcess(pi.hProcess,1);DWORD g=WaitForSingleObject(pi.hProcess,5000);printf("  STILL RUNNING after 20 s, killed: %s\n",g==WAIT_OBJECT_0?"gone":"could not be killed");}fflush(stdout);Sleep(200);}
int main(int c,char**v){if(c>2)return child(v[1],v[2]);
  const char*p[]={"reopen","nowait","helper-pipe","lock-pipe","cost","self"};for(int i=0;i<6;i++)run(v[0],p[i],0);
  run(v[0],"con",1);run(v[0],"con-lock",1);run(v[0],"con",2);run(v[0],"mark",2);return 0;}
