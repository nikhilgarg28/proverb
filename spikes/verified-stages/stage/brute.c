/* Runs the compiled resolver on every program of up to `max` tokens (7, or
   the argument) and compares it with a direct, slow reading of the
   specification. The hash is the one `lean/Eval.lean` prints. */
#include "scopes.c"
#include <stdio.h>
#include <stdlib.h>
static int level(const uint32_t *k, int n){int l=0;for(int x=0;x<n;x++)l+=k[x]==1?1:k[x]==2?-1:0;return l;}
static int visible(const uint32_t*k,const uint32_t*n,uint32_t name,int i,int j){
  if(!(j<i&&k[j]==3&&n[j]==name))return 0;
  for(int x=j;x<=i;x++)if(level(k,x)<level(k,j))return 0;return 1;}
int main(int argc,char**argv){int max=argc>1?atoi(argv[1]):7;uint64_t hash=7;
  static const uint32_t K[5]={1,2,3,3,4},N[5]={0,0,7,8,7};
  long cases=0,hits=0;
  for(int len=0;len<=max;len++){long total=1;for(int x=0;x<len;x++)total*=5;
    for(long c=0;c<total;c++){uint32_t k[8]={0},n[8]={0};long r=c;
      for(int x=0;x<len;x++){k[x]=K[r%5];n[x]=N[r%5];r/=5;}
      pv_t61 ks={.data=k,.len=len},ns={.data=n,.len=len};
      for(int i=0;i<=len;i++)for(uint32_t name=7;name<=8;name++){
        int want=-1;for(int j=i-1;j>=0;j--)if(visible(k,n,name,i,j)){want=j;break;}
        pv_t42 got=pv_f802(&ks,&ns,i,name);
        int g=got.tag==0?(int)got.payload.v0.f0:-1;
        cases++;hash=hash*31+(uint64_t)(g+1);hits+=g>=0;
        if(g!=want){printf("MISMATCH len %d code %ld i %d name %u: got %d want %d\n",len,c,i,name,g,want);return 1;}
      }}}
  printf("%ld lookups, %ld found a declaration, hash %lu\n",cases,hits,hash);return 0;}
