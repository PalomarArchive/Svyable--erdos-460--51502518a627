"""Deterministic CRT witnesses and independent full greedy prefix replay."""
from fractions import Fraction
from math import gcd, isqrt, prod

CASES = [
    (11, 2, (11,), 13, 53, (89, 1409, 1871, 2399)),
    (13, 2, (13,), 17, 103, (631, 709, 1021, 1801, 1879)),
    (17, 3, (11, 17), 19, 191, (3331,)),
]

def check(test, label):
    if not test:
        raise ValueError(label)

def primes_through(n):
    primes=[]
    for m in range(2,n+1):
        if all(m%p for p in primes if p<=isqrt(m)):
            primes.append(m)
    return primes

def fixture(Y,J,wheel,q,d,ps):
    owner=lambda p:d+2*J*p
    billed=lambda p:owner(p)+2*p
    A=max(map(billed,ps))
    primes=primes_through(A)
    W=prod(p for p in primes if p<=Y)
    check(q>Y and q in primes and d%q==1 and d%2==1,(q,d))
    check(all(p in primes and p>d for p in ps),ps)
    check(all(gcd(d*(owner(p))*(billed(p)),W)==1 for p in ps),"eligible")
    for i,l in enumerate(wheel,1):
        check(l<=Y and all((d+2*i*p)%l==0 for p in ps),(i,l))
    n,L=0,1
    for l in primes:
        if l<=Y:
            r=0
        elif l==q or l>d:
            r=d%l
        else:
            forbidden={d%l,*[f(p)%l for f in (owner,billed) for p in ps]}
            r=next(r for r in range(l) if r not in forbidden)
        n+=L*(((r-n)*pow(L,-1,l))%l)
        L*=l
    if n<=A*A:
        n+=L*((A*A-n)//L+1)
    check(n>A*A and n%W==0,"strict truncation")
    check((Y+1)**len(ps)<=n-d and (n-d)%prod(ps)==0,"product cap")
    # No factorization of enormous marks required: gcd(n-a,n-b)
    # equals gcd((n-a) mod (a-b),a-b).
    mod=[0]+[n%j for j in range(1,A+1)]
    selected=[0]
    events={d,*map(owner,ps),*map(billed,ps)}
    collisions={}
    for a in range(1,A+1):
        hits=[]
        for b in selected:
            c=gcd(mod[a-b]-a,a-b)
            if c!=1:
                hits.append((b,c))
                if a not in events:
                    break
        if not hits:
            selected.append(a)
        if a in events:
            collisions[a]=hits
    check(collisions[d]==[(1,q)],(Y,d,collisions[d]))
    T=J
    # log Y < J^2 follows for these fixtures from e>5/2.
    check(Fraction(Y)<Fraction(5,2)**(J*J),"tariff")
    credit=Fraction()
    for p in ps:
        a,e=owner(p),billed(p)
        check(collisions[a]==[] and collisions[e]==[(a,p)],(p,collisions[a],collisions[e]))
        check(2*T*p<=a,(p,a))
        credit+=Fraction(1,p)-Fraction(T,a)
    check(credit>=sum(Fraction(1,2*p) for p in ps),"half weight")
    print(Y,J,q,d,len(ps),A,n.bit_length(),credit)

if __name__=="__main__":
    for case in CASES:
        fixture(*case)
