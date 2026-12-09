// For each prime 5<=p<B: r=ord_p(2), s=v2(r), t=odd part, T=ord_t(2),
// decide whether p | F(k)=2^(2^k+2)+3 for some k>=s, and the class c mod T (c in [s, s+T)).
// Also list k<s with p|F(k) (sporadic).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static uint32_t *spf; static long B;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1%m;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int factor(u64 n,u64*pf){int c=0;while(n>1){u64 q=spf[n];pf[c++]=q;while(n%q==0)n/=q;}return c;}
static u64 ordmod(u64 a,u64 m,u64 grp){ // order of a mod m, given multiple grp of order (grp<B)
  u64 pf[32];int c=factor(grp,pf);u64 o=grp;
  for(int i=0;i<c;i++){while(o%pf[i]==0&&powm(a,o/pf[i],m)==1)o/=pf[i];}return o;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 lambda_(u64 n){ // carmichael of odd n
  u64 l=1;while(n>1){u64 q=spf[n];u64 pk=1;while(n%q==0){n/=q;pk*=q;}u64 v=pk/q*(q-1);l=l/gcdu(l,v)*v;}return l;}
// hash table for BSGS
static u64 *hk; static uint32_t *hv; static u64 hsz;
static void hclear(u64 n){hsz=1;while(hsz<2*n+2)hsz<<=1;memset(hk,0xff,hsz*8);}
static void hput(u64 k,uint32_t v){u64 i=(k*0x9E3779B97F4A7C15ULL)&(hsz-1);while(hk[i]!=~0ULL){if(hk[i]==k)return;i=(i+1)&(hsz-1);}hk[i]=k;hv[i]=v;}
static long hget(u64 k){u64 i=(k*0x9E3779B97F4A7C15ULL)&(hsz-1);while(hk[i]!=~0ULL){if(hk[i]==k)return hv[i];i=(i+1)&(hsz-1);}return -1;}
// solve g^x = h mod m, x in [0,ord), g of order ord; return -1 if none
static long long bsgs(u64 g,u64 h,u64 m,u64 ord){
  u64 n=(u64)ceil(sqrt((double)ord));hclear(n);u64 cur=1%m;
  for(u64 j=0;j<n;j++){hput(cur,j);cur=mulm(cur,g,m);}
  u64 ginv_n=powm(powm(g,ord-1,m),n,m); // g^{-n}
  u64 y=h%m;for(u64 i=0;i<=n;i++){long j=hget(y);if(j>=0){u64 x=i*n+j; if(x<ord) return x; }y=mulm(y,ginv_n,m);}return -1;}
int main(int argc,char**argv){B=atol(argv[1]);
  spf=calloc(B+1,4);for(long i=2;i<=B;i++)if(!spf[i]){for(long j=i;j<=B;j+=i)if(!spf[j])spf[j]=i;}
  hk=malloc(sizeof(u64)*(1<<24)*2);hv=malloc(4*(1<<24)*2);
  long cnt=0,hit=0;
  for(long p=5;p<B;p++){ if(spf[p]!=p)continue; cnt++;
    u64 r=ordmod(2,p,p-1); int s=0;u64 t=r;while(!(t&1)){t>>=1;s++;}
    // sporadic k<s
    char spor[256]="";int ns=0;
    for(int k=0;k<s;k++){u64 ex=((powm(2,k,r))+2)%r; if((powm(2,ex,p)+3)%p==0){char b[16];sprintf(b,"%s%d",ns?";":"",k);strcat(spor,b);ns++;}}
    u64 T= (t==1)?1:ordmod(2,t,lambda_(t));
    long long cls=-1; u64 e=0;
    long long ee=bsgs(2,(p-3)%p,p,r);
    if(ee>=0){ e=ee; if(((e+r-2)%r) % (1ULL<<s) ==0){ // e==2 mod 2^s
        u64 a=(e+r-2)%r % t; // need 2^k = a mod t
        if(t==1) cls=s; else if(gcdu(a,t)==1){ long long x=bsgs(2,a,t,T); if(x>=0){ // k = x mod T, choose rep in [s,s+T)
              u64 k=x; while(k<(u64)s)k+=T; cls=k; } } } }
    if(cls>=0||ns){hit++;
      // verify: p|F(k) at k=cls and cls+T, not at cls+1 (if T>1)
      if(cls>=0){ for(int j=0;j<3;j++){u64 k=cls+j*T; u64 ex=(powm(2,k,r)+2)%r; if((powm(2,ex,p)+3)%p){fprintf(stderr,"VERIFY FAIL p=%ld\n",p);return 1;}} }
      printf("%ld %llu %d %llu %llu %lld %llu %s\n",p,r,s,t,T,cls,ee>=0?e:0ULL,ns?spor:"-");}
  }
  fprintf(stderr,"primes %ld, with divisibility %ld\n",cnt,hit);
}
