import sys, re, math
from math import gcd
tab={}
order=[]
for line in open('primes_below_1e8.txt'):
    f=line.split(); p,r,s,t,T,c=map(int,f[:6])
    if c<0: continue
    k=c
    while k-T>=0 and (pow(2,(pow(2,k-T,r)+2)%r,p)+3)%p==0: k-=T
    tab[p]=(r,T,k); order.append(p)
def divF(p,k):
    r=tab[p][0]; return (pow(2,(pow(2,k,r)+2)%r,p)+3)%p==0
cat={'first':0,'NEVER1':0,'NOWIT':0}; by13=0; cover_by={}; firstmax=(0,0); bad=[]
nowit=[]
for line in open(sys.argv[1]):
    m=re.match(r'(\d+) T=(\d+) k0=(\d+) (\S+)(.*)',line.strip())
    q,T,k0,kind,rest=int(m[1]),int(m[2]),int(m[3]),m[4],m[5]
    c=k0
    while c<2: c+=T
    if kind.startswith('first'):
        k=int(kind.split('=')[1]); cat['first']+=1
        if 'ok' not in rest: bad.append(line)
        if k>firstmax[0]: firstmax=(k,q)
    elif kind=='NEVER1':
        p=int(rest.split()[0]); cat['NEVER1']+=1; cover_by[p]=cover_by.get(p,0)+1
        if p==13: by13+=1
        # check k0 of p <= c  (otherwise initial elements need direct check)
        if tab[p][2]>c:
            # direct check of elements k=c+T n < tab[p][2]: is some smaller prime dividing?
            k=c
            while k<tab[p][2]:
                if not any(divF(pp,k) for pp in order if pp<q): bad.append(('EARLY',q,k))
                k+=T
    else:
        cat['NOWIT']+=1; nowit.append(line.strip())
print(cat, 'by13',by13, 'firstmax',firstmax, 'bad',bad[:5], len(bad))
print(sorted(cover_by.items(), key=lambda x:-x[1])[:12])
for l in nowit: print(l)
