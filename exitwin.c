// Can a program end on Windows while its helper thread is stuck in a write to stderr?
// The reading end of the pipe belongs to another process (the parent), which never reads.
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*W[]={"return from main","ExitProcess","abort()","TerminateProcess","crash","ended by the parent"};
static volatile LONG lines;
static DWORD WINAPI helper(void*a){HANDLE h=a;char b[256];memset(b,'x',256);for(;;){DWORD n;if(!WriteFile(h,b,256,&n,0))break;InterlockedIncrement(&lines);}return 0;}
static double now(void){LARGE_INTEGER f,t;QueryPerformanceFrequency(&f);QueryPerformanceCounter(&t);return (double)t.QuadPart/f.QuadPart;}
int main(int c,char**v){
  if(c>1){int w=atoi(v[1]);SetErrorMode(SEM_NOGPFAULTERRORBOX|SEM_FAILCRITICALERRORS);_set_abort_behavior(0,_WRITE_ABORT_MSG|_CALL_REPORTFAULT);
    CreateThread(0,0,helper,GetStdHandle(STD_ERROR_HANDLE),0,0);Sleep(700);
    LONG a=lines;Sleep(100);if(lines!=a||a<4){printf("not stuck: %ld lines\n",a);fflush(stdout);}
    if(w==0)return 0;if(w==1)ExitProcess(0);if(w==2)abort();if(w==3)TerminateProcess(GetCurrentProcess(),1);if(w==4)*(volatile int*)8=1;Sleep(60000);return 0;}
  setvbuf(stdout,0,_IONBF,0);
  for(int w=0;w<6;w++){SECURITY_ATTRIBUTES sa={sizeof sa,0,TRUE};HANDLE rd,wr;CreatePipe(&rd,&wr,&sa,0);SetHandleInformation(rd,HANDLE_FLAG_INHERIT,0);
    STARTUPINFOA si;memset(&si,0,sizeof si);si.cb=sizeof si;si.dwFlags=STARTF_USESTDHANDLES;si.hStdInput=GetStdHandle(STD_INPUT_HANDLE);si.hStdOutput=GetStdHandle(STD_OUTPUT_HANDLE);si.hStdError=wr;
    char cmd[600];sprintf(cmd,"\"%s\" %d",v[0],w);PROCESS_INFORMATION pi;
    if(!CreateProcessA(0,cmd,0,0,TRUE,0,0,0,&si,&pi)){printf("CreateProcess failed %lu\n",GetLastError());return 1;}
    CloseHandle(wr);Sleep(800);double a=now();if(w==5)TerminateProcess(pi.hProcess,1);
    DWORD r=WaitForSingleObject(pi.hProcess,6000);
    if(r==WAIT_OBJECT_0)printf("pipe  %-20s ends after %.2f s\n",W[w],now()-a);
    else{TerminateProcess(pi.hProcess,1);r=WaitForSingleObject(pi.hProcess,3000);printf("pipe  %-20s STILL THERE after 6 s, %s\n",W[w],r==WAIT_OBJECT_0?"TerminateProcess ends it":"also after TerminateProcess");
      if(r!=WAIT_OBJECT_0){CloseHandle(rd);rd=0;r=WaitForSingleObject(pi.hProcess,3000);printf("      when the reader closes: %s\n",r==WAIT_OBJECT_0?"ends":"still there");}}
    if(rd)CloseHandle(rd);CloseHandle(pi.hProcess);CloseHandle(pi.hThread);}
  return 0;}
