# For each d, find all primes p (any size) with Z_p infinite and T_p | d:
# they are the primes dividing gcd(A_d, F(c)) for c in [K, K+d), K = 2^(d+1).
import gmpy2, sys, time
from gmpy2 import mpz
d0,d1=int(sys.argv[1]),int(sys.argv[2])
for d in range(d0,d1+1):
    t0=time.time()
    m=(1<<d)-1
    A=mpz(4)**m+mpz(3)**m
    K=1<<(d+1)
    # x = 2^(2^c) mod A, start c=0: x=2
    x=mpz(2)
    for c in range(K): x=x*x % A
    gs=[]
    for c in range(K,K+d):
        g=gmpy2.gcd(A,4*x+3); gs.append(int(g)); x=x*x%A
    print(d, "time %.1f"%(time.time()-t0), [ (c%d, g) for c,g in zip(range(K,K+d),gs) if g>1], flush=True)
