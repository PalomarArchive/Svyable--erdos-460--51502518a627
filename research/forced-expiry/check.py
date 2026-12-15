from fractions import Fraction as Q
from math import isqrt, prod
from functools import lru_cache

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

@lru_cache(None)
def least(m):
    if m == 1:
        return m + 10**20
    for p in range(2, isqrt(m)+1):
        if m % p == 0:
            return p
    return m

def rough(n,d):
    return least(n-d) > d

def direct(n,d):
    return all((n-d)%p for p in range(2,d+1))

def cutoff(n):
    return isqrt(n-1)

def weight(n,D):
    return sum((Q(1,d) for d in range(1,D+1) if rough(n,d)),Q(0))

def expired(n,p):
    return least(n-p) == p

def bill(n,D):
    return sum((Q(1,p) for p in range(2,D+1) if expired(n,p)),Q(0))

def strict(n):
    return weight(n,cutoff(n))

def strict_bill(n):
    return bill(n,cutoff(n))

checks=0
for n in range(2,1201):
    D=cutoff(n)
    for d in range(1,D+1):
        require(rough(n,d)==direct(n,d),("rough",n,d))
        checks+=1
    for p in range(2,D+1):
        old=all((n-p)%q for q in range(2,p))
        new=direct(n,p)
        require(expired(n,p)==(old and not new),("expiry",n,p))
        if expired(n,p):
            require(n%p==0 and least(p)==p,("prime divisor",n,p))
        checks+=1
    for K in range(D+1):
        moved=sum((Q(1,d+1) for d in range(1,K+1) if rough(n,d)),Q(0))
        w=weight(n,K)
        b=bill(n+1,K+1)
        require(weight(n+1,K+1)+b==moved+1,("exact",n,K))
        require(w+Q(1,K+1)<=moved+1 and moved<=w,("aging",n,K))
        require(w<=weight(n+1,K)+b,("fixed",n,K))
        checks+=3
    require(strict(n)<=strict(n+1)+strict_bill(n+1)<=strict(n)+1,("strict",n))
    if least(n+1)==n+1:
        require(strict_bill(n+1)==0 and strict(n)<=strict(n+1),("prime",n))
    checks+=1
for n in range(2,120,3):
    running=Q(0)
    for h in range(1,31):
        running+=strict_bill(n+h)
        require(strict(n)<=strict(n+h)+running,("transport",n,h))
        checks+=1

require(expired(30,5) and not expired(31,5) and not expired(15,5),
        "perturbation / divisor insufficient")
require(cutoff(25)==4 and cutoff(26)==5,"strict square boundary")
require(strict(29)==Q(7,4) and strict(30)==1,"actual downward jump")
for Y in (5,7,11,13,17,19):
    ps=[p for p in range(2,Y+1) if least(p)==p]
    n=prod(ps)
    require(Y*Y<n,"primorial strict")
    expected=sum(map(lambda p:Q(1,p),ps),Q(0))
    require(strict_bill(n)==expected,("primorial loss",Y))
    before,after=strict(n-1),strict(n)
    require(after+expected<=before+1,("burst",Y))
    print(f"primorial Y={Y}: expiry={float(expected):.9f}, drop={float(before-after):.9f}")
    checks+=2
print(f"PASS: {checks} exact finite checks, prime divisor falsifier, square boundary, actual 29->30 drop")
