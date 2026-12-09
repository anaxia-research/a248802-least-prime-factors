# exact densities of {k>=2: a(k)=q} for table primes q<Q, and of {k: a(k)>Q}
import sys, math
from fractions import Fraction
Q=int(sys.argv[2])
rows=[]
for line in open(sys.argv[1]):
    f=line.split(); p,r,s,t,T,c=map(int,f[:6])
    if c<0 or p>=Q: continue
    rows.append((p,T,c%T))
def crt(a1,m1,a2,m2):
    g=math.gcd(m1,m2)
    if (a2-a1)%g: return None
    l=m1//g*m2
    x=(a1+(a2-a1)//g*pow(m1//g,-1,m2//g)%(m2//g)*m1)%l
    return x,l
def union_density(cls):
    # density of union of classes (a mod m): inclusion-exclusion with pruning
    tot=Fraction(0)
    def rec(i,a,m,sign):
        nonlocal tot
        for j in range(i,len(cls)):
            r=crt(a,m,cls[j][0],cls[j][1])
            if r is None: continue
            tot+= sign*Fraction(1,r[1])
            rec(j+1,r[0],r[1],-sign)
    rec(0,0,1,1)
    return tot
res=[]
for i,(q,T,c) in enumerate(rows):
    # within class c mod T, remove smaller classes
    sub=[]
    for (p,Tp,cp) in rows[:i]:
        r=crt(c,T,cp,Tp)
        if r: sub.append(r)
    d=Fraction(1,T)-union_density([(c,T)]+sub)+Fraction(1,T) if False else None
    # density of class minus union of (class ∩ smaller)
    u=union_density(sub) if sub else Fraction(0)
    d=Fraction(1,T)-u
    res.append((q,d))
tot=sum(d for q,d in res)
for q,d in res: print(q,d,float(d))
print("total a<Q:",tot,float(tot),"  a>Q:",1-tot,float(1-tot))
