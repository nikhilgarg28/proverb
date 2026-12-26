/* The same comparison as brute_table.c, for the resolver with a table by name:
   `proverb build --emit c -o byname.c stage/byname.prvb`.
   Entries of tokens that are not uses hold the resolver's own data. */
#include "byname.c"
#include <stdio.h>
#include <stdlib.h>
static int level(const uint32_t *k, int n){int l=0;for(int x=0;x<n;x++)l+=k[x]==1?1:k[x]==2?-1:0;return l;}
static int visible(const uint32_t*k,const uint32_t*n,uint32_t name,int i,int j){
  if(!(j<i&&k[j]==3&&n[j]==name))return 0;
  for(int x=j;x<=i;x++)if(level(k,x)<level(k,j))return 0;return 1;}
int main(int argc,char**argv){int max=argc>1?atoi(argv[1]):7;
  static const uint32_t K[6]={1,2,3,3,4,4},N[6]={0,0,1,2,1,2};
  long tables=0,uses=0,hits=0;
  for(int len=0;len<=max;len++){long total=1;for(int x=0;x<len;x++)total*=6;
    for(long c=0;c<total;c++){uint32_t k[16]={0},n[16]={0};uint64_t out[16],link[16]={0},now[3]={0};long r=c;
      for(int x=0;x<len;x++){k[x]=K[r%6];n[x]=N[r%6];r/=6;}
      for(int x=0;x<16;x++)out[x]=99;
      pv_t82 ks={.data=k,.len=len},ns={.data=n,.len=len};pv_t83 os={.data=out,.len=len},ls={.data=link,.len=len},xs={.data=now,.len=3};
      pv_f928(&ks,&ns,&os,&ls,&xs);tables++;
      for(int i=0;i<16;i++){uint64_t want=99;
        if(i<len&&k[i]==4){want=0;uses++;
          for(int j=i-1;j>=0;j--)if(visible(k,n,n[i],i,j)){want=j+1;hits++;break;}}
        if((i>=len||k[i]==4)&&out[i]!=want){printf("MISMATCH len %d code %ld i %d: got %lu want %lu\n",len,c,i,(unsigned long)out[i],(unsigned long)want);return 1;}
      }}}
  printf("%ld tables, %ld uses, %ld found a declaration\n",tables,uses,hits);return 0;}
