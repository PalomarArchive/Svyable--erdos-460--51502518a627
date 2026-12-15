#!/usr/bin/env python3
"""Exact CRT/matching regression for the four-q rejection theorem.
No assertions are used, so checks also execute under python -O.
"""
from fractions import Fraction
from math import gcd, isqrt, prod
from itertools import product

def require(ok, message):
    if not ok:
        raise ValueError(message)

def primes(N):
    return [p for p in range(2, N+1)
            if all(p % j for j in range(2, isqrt(p)+1))]

def greedy(n, D):
    out = []
    for d in range(1, min(D, n-1)+1):
        m = n-d
        if gcd(m,n)==1 and all(gcd(m,n-a)==1 for a in out):
            out.append(d)
    return out

def prime_scan(n, D):
    # Independent factor-owner scan.
    used = set()
    # The full CRT integer can be huge: for collisions through D,
    # only primes <= D can be shared, so trial division is clipped.
    small = primes(D)
    used = {p for p in small if n % p == 0}
    out = []
    for d in range(1,min(D,n-1)+1):
        hit = {p for p in small if (n-d)%p == 0}
        if not hit & used:
            out.append(d)
            used |= hit
    return out

def graph(q):
    P = primes(4*q)
    A = [1]+[p for p in P if q<=p<2*q]
    D = [p for p in P if 2*q<p<=4*q]
    R = [p for p in P if q<=p<2*q]
    G = {r:{a+2*r:a%r for a in A if a+2*r in D} for r in R}
    for r in R:
        require(len(set(G[r].values())) == len(G[r]), ("residue",q,r))
        require(0 not in G[r].values(), ("zero",q,r))
        require(len(G[r]) < r-1, ("no safe residue",q,r))
    return P,A,D,R,G

def crt(q, P, residues):
    n,M = 0,1
    for p in P:
        a = 0 if p<q else residues.get(p,1)
        n += M*((a-n)*pow(M,-1,p)%p)
        M *= p
    if n <= 4*q:
        n += M
    require(n>4*q and all(n%p==(0 if p<q else residues.get(p,1)) for p in P),"CRT")
    return n

def all_masks(R,G):
    # One matching witness per distinct achievable mask.
    states = {frozenset():{}}
    for r in R:
        new = dict(states)
        for mask, assignment in states.items():
            for d in G[r]:
                if d not in mask:
                    new.setdefault(mask|{d},{**assignment,r:d})
        states = new
    return states

def check(q, verify_all):
    P,A,D,R,G = graph(q)
    states = all_masks(R,G)
    best = max(states, key=lambda mask: sum((Fraction(1,d) for d in mask),Fraction()))
    selected = [p for p in D if p not in best]
    weight = sum((Fraction(1,d) for d in selected),Fraction())
    samples = states if verify_all else {best:states[best],frozenset():{}}
    for mask, ass in samples.items():
        residues = {r:G[r][ass[r]] if r in ass else
                    next(x for x in range(1,r) if x not in G[r].values()) for r in R}
        n = crt(q,P,residues)
        expected = A+[d for d in D if d not in mask]
        require(greedy(n,4*q)==expected,("gcd",q,mask,n))
        require(prime_scan(n,4*q)==expected,("factors",q,mask,n))
    # Every residue choice at small q, not merely the CRT lifts of matchings.
    if q<=13:
        actual=set()
        for rs in product(*(range(1,r) for r in R)):
            n=crt(q,P,dict(zip(R,rs)))
            scan=greedy(n,4*q)
            require(scan==prime_scan(n,4*q),("scan disagreement",q,n))
            actual.add(frozenset(d for d in D if d not in scan))
        require(actual==set(states),("mask equality",q))
    # Primorial itself when the endpoint is beyond 4q.
    n=prod(p for p in P if p<q)
    if n>4*q:
        out=greedy(n,4*q)
        require(out==prime_scan(n,4*q),("primorial scans",q))
        require(frozenset(d for d in D if d not in out) in states,("primorial mask",q))
    print(q,len(D),len(R),len(states),len(samples),str(weight),float(weight))
    if q==5:
        require(frozenset({11,17}) not in states,"q5 obstruction")
        require(len(states)==6,"q5 six masks")
        require(weight==Fraction(1,13)+Fraction(1,17),"q5 optimum")

def main():
    print("q candidate_offsets witness_primes masks checked_crt_lifts min_weight exact_decimal")
    for q in primes(67):
        if q>=5:
            check(q,q<=31)

if __name__=="__main__":
    main()
