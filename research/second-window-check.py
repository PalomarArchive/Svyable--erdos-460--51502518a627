"""Exact independent replay; checks remain active under python -O."""
from math import gcd, isqrt, prod
import sys

def require(condition, detail):
    if not condition:
        raise AssertionError(detail)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def direct(n, limit):
    out = []
    for d in range(1, min(n, limit+1)):
        if gcd(n-d,n) == 1 and all(gcd(n-d,n-a)==1 for a in out):
            out.append(d)
    return out

def reserve(n, limit):
    # Any shared prime divides a positive offset difference <= limit.
    ps = [p for p in range(2,limit+1) if prime(p)]
    used = {p for p in ps if n%p==0}
    out = []
    for d in range(1,min(n,limit+1)):
        fs = {p for p in ps if (n-d)%p==0}
        if not used & fs:
            out.append(d)
            used |= fs
    return out

def check(n, q):
    limit = min(n-1,3*q)
    actual = direct(n,limit)
    require(actual == reserve(n,limit), ("scanner disagreement",n,q))
    expected = [1]+[d for d in range(2,limit+1)
                    if gcd(d,n)==1 and gcd(n-d,n-1)==1]
    require(actual == expected, ("window",n,q,actual,expected))
    for d in range(2,limit+1):
        if gcd(d,n)!=1 or d in actual:
            continue
        p=(d-1)//2
        require(d==2*p+1 and p>=q and prime(p) and (n-1)%p==0,
                ("witness",n,q,d,p))
    return len(actual)

def crt(n, modulus, r, p):
    return n+modulus*((r-n)*pow(modulus,-1,p)%p), modulus*p

def run():
    count=0
    for n in range(2,10001,2):
        q=next(k for k in range(2,n+2) if gcd(k,n)==1)
        count+=check(n,q)
    for y in (5,11,17,23,29):
        n=prod(p for p in range(2,y+1) if prime(p))
        q=next(p for p in range(y+1,2*y+2) if prime(p))
        check(n,q)
    masks=0
    linked=0
    for q in (3,5,7,11,13,17,19,23):
        ps=[p for p in range(q,2*q) if prime(p)]
        for mask in range(1 << (len(ps)-1)):
            n=0
            mod=prod(p for p in range(2,q) if prime(p))
            for j,p in enumerate(ps):
                r=ps[j+1]-p if mask>>j&1 else 1
                n,mod=crt(n,mod,r,p)
            # Keep candidate second-window primes anchor-eligible.
            for p in range(2*q+1,3*q+1):
                if prime(p):
                    n,mod=crt(n,mod,1,p)
            n+=mod
            require(direct(n,2*q)==[1]+ps,("first window",q,mask))
            for j,p in enumerate(ps):
                d=2*p+1
                if d<=3*q and prime(d):
                    require((d not in direct(n,3*q)) == (not bool(mask>>j&1)),
                            ("linked mask",q,mask,p,d))
                    linked+=1
            check(n,q)
            masks+=1
    require(direct(14,11)==[1,3,5,9], "sharp beyond q=3")
    require(direct(72,17)==[1,5,7,11,13], "sharp beyond q=5")
    # Endpoint 3q can be eligible for q=3; never discard it by rounding.
    require(9 in direct(14,9), "inclusive endpoint")
    print(f"PASS: 5000 even anchors, 5 primorials, {masks} CRT masks, "
          f"{linked} linked decisions; {count} selected offsets")

if __name__ == "__main__":
    run()
