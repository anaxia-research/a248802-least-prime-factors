#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef unsigned long long u64; typedef __uint128_t u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1%m;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static ll gcdl(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a<0?-a:a;}
static ll egcd(ll a,ll b,ll*x,ll*y){if(!b){*x=1;*y=0;return a;}ll x1,y1;ll g=egcd(b,a%b,&x1,&y1);*x=y1;*y=x1-(a/b)*y1;return g;}
static ll inv(ll a,ll m){ll x,y;egcd(((a%m)+m)%m,m,&x,&y);return ((x%m)+m)%m;}
typedef struct{ll p,r,T,c,k0;} P;
int divF(ll p,ll r,ll k){ u64 ex=(powm(2,k,r)+2)%r; return (powm(2,ex,p)+3)%p==0; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); ll N=atoll(argv[2]); int n=0; P*a=malloc(sizeof(P)*200000);
  char line[512];
  while(fgets(line,512,f)){ll p,r,s,t,T,c,e;char sp[256]; if(sscanf(line,"%lld %lld %lld %lld %lld %lld %lld %s",&p,&r,&s,&t,&T,&c,&e,sp)<8)continue; if(c<0)continue;
    ll k0=c; while(k0-T>=0 && divF(p,r,k0-T)) k0-=T; a[n].p=p;a[n].r=r;a[n].T=T;a[n].c=c;a[n].k0=k0;n++;}
  ll *cm=malloc(sizeof(ll)*200000),*cn=malloc(sizeof(ll)*200000); int*cp=malloc(sizeof(int)*200000);
  for(int i=0;i<n;i++){
    ll T=a[i].T, c=a[i].k0; while(c<2)c+=T;
    int L=0,whole=-1;
    for(int j=0;j<i;j++){ ll Tp=a[j].T, cpp=a[j].c%Tp; ll g=gcdl(T,Tp); ll diff=((cpp-c)%Tp+Tp)%Tp; if(diff%g)continue;
      ll m=Tp/g; if(m==1){whole=j;break;}
      cm[L]=m; cn[L]=((diff/g)%m*inv((T/g)%m,m))%m; cp[L]=j; L++; }
    if(whole>=0){printf("%lld T=%lld k0=%lld NEVER1 %lld\n",a[i].p,T,a[i].k0,a[whole].p);continue;}
    // pair coverings by two classes of modulus 2 etc: detect small-modulus covering via sieve mod lcm of classes with m<=12
    ll w=-1;
    for(ll x=0;x<N;x++){int ok=1;for(int l=0;l<L;l++) if(x%cm[l]==cn[l]){ok=0;break;} if(ok){w=x;break;}}
    if(w<0){ // report small classes
      printf("%lld T=%lld k0=%lld NOWIT",a[i].p,T,a[i].k0); for(int l=0;l<L;l++) if(cm[l]<=12) printf(" (%lld,%lld,%lld)",cm[l],cn[l],a[cp[l]].p); printf("\n"); continue;}
    ll k=c+T*w;
    int ok=divF(a[i].p,a[i].r,k); for(int j=0;j<i&&ok;j++) if(divF(a[j].p,a[j].r,k)) ok=0;
    printf("%lld T=%lld k0=%lld first=%lld %s\n",a[i].p,T,a[i].k0,k,ok?"ok":"RECHECKFAIL");
  }
}
