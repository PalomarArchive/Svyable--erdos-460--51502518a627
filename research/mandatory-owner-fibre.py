#!/usr/bin/env python3
"""Exact finite CRT controls for mandatory distinct witness fibres.

No asserts; survives python -O. The asymptotic proof uses Linnik, not these
examples. The CRT integer is materialized, and actual gcd greedy is replayed.
"""
from fractions import Fraction
from math import gcd, isqrt, prod

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

def primes(n):
    sieve = bytearray(b"\x01") * (n+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b"\x00" * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def make_pairs(a):
    P = [p for p in primes(4*a) if 2*a<p<4*a]
    D = {}
    for p in P:
        d = a+2*p
        while d%3 != (-a)%3 or not prime(d):
            d += 2*p
        D[p] = d
    edges = {p:{r for r in P if r!=p and
                 ((D[p]-a)%r==0 or (D[r]-a)%p==0)} for p in P}
    remain = set(P)
    pairs = []
    while remain and len(pairs)<a-3:
        p = min(remain,key=lambda x:(len(edges[x]&remain),x))
        pairs.append((p,D[p]))
        remain -= edges[p]|{p}
    require(len({d for p,d in pairs})==len(pairs),"distinct demands")
    for p,d in pairs:
        require(p>2*a and p<4*a and d>4*a and prime(p) and prime(d),
                ("range",a,p,d))
        require((d-a)%p==0,"own incidence")
        require(all((d-a)%r!=0 for r,_ in pairs if r!=p),"cross incidence")
    return pairs

def fixture(a):
    pairs=make_pairs(a)
    require(bool(pairs),"empty pairs")
    D=max(d for p,d in pairs)
    P=primes(D)
    demands={d for p,d in pairs}
    labels={p for p,d in pairs}
    require(not demands&labels and a not in demands|labels,"roles")
    residues={p:a for p in labels}
    for r in demands|{a}:
        forbidden={0,1}|{d%r for d in demands}
        residues[r]=next(x for x in range(1,r) if x not in forbidden)
    zero=[p for p in P if p not in residues]
    M=prod(zero)
    n=0
    for p,r in sorted(residues.items()):
        n += M*((r-n)*pow(M,-1,p)%p)
        M *= p
    if n<=D*D:
        n += ((D*D-n)//M+1)*M
    require(n>D*D,"strict middle")
    require(all(n%p==residues.get(p,0) for p in P),"CRT")
    require(all(n%p==0 for p in P if p<a),"primorial divisibility")
    require(n%a!=0,"least omitted")
    require(all((n-a)%p for p in P if p<=a),"rough owner")
    for p,d in pairs:
        require(gcd(n,d)==1,("anchor eligible",p,d))
        require([r for r in P if r<=d and (n-d)%r==0]==[p],
                ("mandatory small factor",p,d))
    # Exact greedy by gcd, without relying on factor schedule.
    selected=[0]
    for d in range(1,D+1):
        if gcd(n,d)==1 and all(gcd(n-d,d-b)==1 for b in selected[1:]):
            selected.append(d)
    require(a in selected,"owner acceptance")
    for p,d in pairs:
        require(d not in selected,"rejected demand")
        hits=[b for b in selected if b<d and gcd(n-d,d-b)>1]
        require(hits==[a],("actual witness owner",p,d,hits))
        require(gcd(n-a,d-a)>1,"collision")
    load=a*sum((Fraction(1,p) for p,d in pairs),Fraction())
    require(load>Fraction(len(pairs),4),"normalized lower bound")
    print("a",a,"K",len(pairs),"D",D,"n_bits",n.bit_length(),
          "a*H",float(load),"selected_prefix",len(selected)-1)
    if a==11:
        print("  explicit pairs",pairs)
    return len(pairs)

def main():
    total=sum(fixture(a) for a in (11,31,101,257))
    print("mandatory distinct rows",total)

if __name__=="__main__":
    main()
