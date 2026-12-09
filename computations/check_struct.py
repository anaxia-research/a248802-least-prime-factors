import sys
from sympy import primerange
K=600
bad=0; stats={'empty':0,'point':0,'prog':0}
for p in primerange(5,200000):
    # Z_p in [0,K)
    x=pow(2,1,p); Z=[]
    y=2 # 2^(2^0)=2
    for k in range(K):
        if (4*y+3)%p==0: Z.append(k)
        y=y*y%p
    # A_d mod p : 4^(2^d-1)+3^(2^d-1); find least d<=K with p|A_d
    D=None
    for d in range(1,K):
        m=pow(2,d,p-1) - 1  # exponent mod p-1 (p-1 even, fine since 2^d-1 reduced)
        m%=(p-1)
        if (pow(4,m,p)+pow(3,m,p))%p==0: D=d;break
    if not Z: stats['empty']+=1; continue
    k0=Z[0]
    if len(Z)==1 and (D is None or k0+D>=K): stats['point']+=1; 
    else:
        exp=list(range(k0,K,D)) if D else [k0]
        if Z!=exp: bad+=1; print("BAD",p,Z[:5],D)
        else: stats['prog']+=1
print(stats,"bad",bad)
