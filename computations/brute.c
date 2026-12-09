#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int main(int argc,char**argv){ long B=atol(argv[1]); char*c=calloc(B+1,1);
 for(long i=2;i*i<=B;i++) if(!c[i]) for(long j=i*i;j<=B;j+=i)c[j]=1;
 long inf=0, fin=0;
 for(long p=5;p<=B;p++){ if(c[p])continue;
   // y_k = 2^(2^k) mod p, F(k)=4y+3; iterate k=0..p+40
   u64 y=2%p; long cnt=0, first=-1, second=-1;
   for(long k=0;k<=p+40;k++){ if((4*y+3)%p==0){ if(first<0)first=k; else if(second<0)second=k; cnt++; } y=y*y%p; }
   if(cnt>=2) inf++; else if(cnt==1) {fin++; printf("single %ld k=%ld\n",p,first);} 
 }
 printf("B=%ld infinite=%ld single=%ld\n",B,inf,fin);
}
