#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
struct node { uint64_t value; struct node *near[4]; };
static uint64_t next(uint64_t x){ x^=x<<13; x^=x>>7; x^=x<<17; return x; }
static uint64_t run(size_t n, uint64_t times){ struct node*a=malloc(n*sizeof*a); uint64_t r=88172645463325252ull;
 for(size_t i=0;i<n;i++) a[i].value=i;
 for(size_t i=0;i<n;i++) for(int e=0;e<4;e++){ r=next(r); a[i].near[e]=&a[r&(n-1)]; }
 struct node*at=a; long b=clock();
 for(uint64_t j=0;j<times;j++){ r=next(r); uint64_t m=at->value; struct node*q[4]={at->near[0],at->near[1],at->near[2],at->near[3]}; for(int i=0;i<4;i++) q[i]->value+=m; at=q[r&3]; }
 printf("l%ld\n",(clock()-b)*100000/(long)times); uint64_t s=0; for(size_t i=0;i<n;i++) s=s*31+a[i].value; return s; }
int main(){ uint64_t a=run(1024,20000000),b=run(1048576,5000000); printf("#%d\n#%d\n",(int)(a&65535),(int)(b&65535)); }
