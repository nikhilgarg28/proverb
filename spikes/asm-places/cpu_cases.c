// Runs each modelled x86-64 instruction on this processor with edge-case and
// random inputs, and prints what it did. `CheckCpu.lean` replays the lines.
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u;
static u s=88172645463325252ull; static u rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static const u E[]={0,1,2,0x7fffffff,0x80000000,0xffffffff,0x7fffffffffffffff,0x8000000000000000,0xfffffffffffffffe,0xffffffffffffffff};
// a, b, d are in rax, rcx, rdx; carry and overflow are set from `fl` first.
#define OP(name,ins,defined) static void name(u a,u b,u d,u fl){u f,a0=a,d0=d; \
 __asm__("push %[fl]\n popfq\n " ins "\n pushfq\n pop %[f]":"+a"(a),"+d"(d),[f]"=r"(f):"c"(b),[fl]"r"(fl):"cc","memory"); \
 printf(#name " %lu %lu %lu %lu %lu %lu %lu %lu %lu %lu %lu %s\n",a0,b,d0,fl&1,(fl>>11)&1,a,d,f&1,(f>>6)&1,(f>>7)&1,(f>>11)&1,defined);}
OP(add,"add %%rcx,%%rax","czso") OP(adc,"adc %%rcx,%%rax","czso") OP(sub,"sub %%rcx,%%rax","czso")
OP(cmp,"cmp %%rcx,%%rax","czso") OP(xor,"xor %%rcx,%%rax","czso") OP(xor32,"xor %%ecx,%%eax","czso")
OP(inc,"inc %%rax","czso") OP(dec,"dec %%rax","czso") OP(neg,"neg %%rax","czso")
OP(mul,"mul %%rcx","co") OP(mulx,"mulx %%rcx,%%rax,%%rdx","czso")
OP(adcx,"adcx %%rcx,%%rax","czso") OP(adox,"adox %%rcx,%%rax","czso")
OP(mov,"mov %%rcx,%%rax","czso") OP(lea,"lea 24(%%rax,%%rcx,8),%%rax","czso")
typedef void F(u,u,u,u);
int main(){F*fs[]={add,adc,sub,cmp,xor,xor32,inc,dec,neg,mul,mulx,adcx,adox,mov,lea};
 for(unsigned k=0;k<sizeof fs/sizeof*fs;k++){
  for(int i=0;i<10;i++)for(int j=0;j<10;j++)for(int c=0;c<4;c++)fs[k](E[i],E[j],E[(i+j)%10],0x202|(c&1)|((c>>1)<<11)|((i^j)&1?0x40:0)|((i&1)?0x80:0));
  for(int i=0;i<600;i++){u r=rnd();fs[k](rnd(),rnd(),rnd(),0x202|(r&1)|((r>>1&1)<<11)|((r>>2&1)<<6)|((r>>3&1)<<7));}}
 return 0;}
