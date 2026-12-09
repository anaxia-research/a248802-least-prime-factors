import re, itertools, math
from math import lcm
tab={}
for line in open('primes_below_1e8.txt'):
    f=line.split(); p,r,s,t,T,c=map(int,f[:6])
    if c<0: continue
    k=c
    while k-T>=0 and (pow(2,(pow(2,k-T,r)+2)%r,p)+3)%p==0: k-=T
    tab[p]=(r,T,k)
stats={}; fails=[]; kfail=[]
for line in open('values_below_1e8.txt'):
    if 'NOWIT' not in line: continue
    q=int(line.split()[0]); T=tab[q][1]; k0=tab[q][2]; c=k0
    while c<2: c+=T
    cls=[tuple(map(int,x.split(','))) for x in re.findall(r'\((\d+,\d+,\d+)\)',line)]
    best=None
    for size in (1,2,3,4):
        for sub in itertools.combinations(cls,size):
            L=lcm(*[m for m,_,_ in sub])
            if all(any(n%m==r for m,r,_ in sub) for n in range(L)):
                best=sub;break
        if best: break
    if not best: fails.append(line.strip()); continue
    stats[len(best)]=stats.get(len(best),0)+1
    # k0 check: every covering prime p must have k0_p <= c
    for m,r,p in best:
        if tab[p][2]>c: kfail.append((q,p,tab[p][2],c))
print(stats, 'fails',len(fails), 'k0fails',len(kfail)); print(fails[:5]); print(kfail[:5])
