from fractions import Fraction
from math import gcd, isqrt, prod

def primes(D):
    return [p for p in range(2,D+1) if all(p%q for q in range(2,isqrt(p)+1))]

def endpoint(b,D):
    P=primes(D)
    Q=prod(P)
    z=sum((0 if p<b else 1 if p==b else b)*(Q//p)*pow(Q//p,-1,p) for p in P)%Q
    n=z+max(0,(D*D+1-z+Q-1)//Q)*Q
    return n,Q,P

def scan(n,D):
    S=[0]
    for d in range(1,D+1):
        if all(gcd(n-d,n-a)==1 for a in S):
            S.append(d)
    return S

def check(b,D,lift):
    n,Q,P=endpoint(b,D)
    n+=lift*Q
    if not (n>D*D and all(n%p==(0 if p<b else 1 if p==b else b) for p in P)):
        raise ValueError("CRT/height")
    S=scan(n,D)
    used=set()
    independent=[]
    for d in range(D+1):
        F={p for p in P if (n-d)%p==0}
        if not F&used:
            independent.append(d)
            used|=F
    if S!=independent:
        raise ValueError("independent event scan")
    expected=[0,1,b]+[d for d in range(b+1,D+1) if all((n-d)%p for p in P)]
    if S!=expected:
        raise ValueError("exact prefix")
    B=1+Fraction(1,b)+prod(Fraction(p,p-1) for p in P if p<=b)
    W=sum((Fraction(1,d) for d in S if d),Fraction())
    if W>B:
        raise ValueError("smooth reciprocal bound")
    rows=[]
    for p in P:
        d=b+2*p
        if p<=b or d>D or any(d%q==0 for q in P if q<b) or (d-1)%b==0:
            continue
        if d in S or gcd(n-d,n)!=1 or (n-d)%p or (n-b)%p:
            raise ValueError("owner row")
        if {q for q in P if (n-d)%q==0}!={p} or d>=4*p:
            raise ValueError("quarter rough")
        rows.append((d,p))
    if 3*sum((Fraction(1,d) for d,p in rows),Fraction()) < sum((Fraction(1,p) for d,p in rows),Fraction()):
        raise ValueError("weight transfer")
    return len(rows)

cases=rows=0
for b in (5,7,11,13,17,19):
    for D in sorted(set([b,b+1,3*b,3*b+1,43,64,100,160,200])):
        if D<b:
            continue
        for lift in (0,1,7):
            rows+=check(b,D,lift)
            cases+=1
n,_,_=endpoint(5,19)
if n!=2263266 or scan(n,19)!=[0,1,5,7,13,17]:
    raise ValueError("first fixture")
n,_,_=endpoint(5,43)
S=scan(n,43)
if 5 not in S or any(d in S for d in (19,43)) or not all(gcd(n-d,n-5)>1 for d in (19,43)):
    raise ValueError("repeat-owner fixture")
# Dropping either congruence exclusion creates a genuine different row type.
if gcd(n-27,n)==1 or (n-31)%5!=0 or 31<4*5:
    raise ValueError("negative controls")
print(f"PASS: {cases} strict CRT prefixes; {rows} quarter-rough rejected rows")
print(f"repeat-owner fixture n={n}, owner=5, rows=19,43")
