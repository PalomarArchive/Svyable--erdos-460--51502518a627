#!/usr/bin/env python3
"""Independent exact checks for the delay/owner counterexamples."""
from math import gcd, isqrt, prod

def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def primes(D):
    return [p for p in range(2,D+1) if all(p%q for q in range(2,isqrt(p)+1))]

def direct(n,D):
    selected=[0]; rejected={}
    for d in range(1,min(D,n-1)+1):
        conflicts=[(a,gcd(n-a,n-d)) for a in selected if gcd(n-a,n-d)>1]
        if conflicts: rejected[d]=conflicts
        else: selected.append(d)
    return selected,rejected

def events(n,D):
    D=min(D,n-1)
    P=primes(D)
    hits=[[] for _ in range(D+1)]
    for p in P:
        for d in range(n%p,D+1,p):
            hits[d].append(p)
    owners={p:0 for p in hits[0]}
    selected=[0]; rejected={}
    for d in range(1,D+1):
        blocked=[p for p in hits[d] if p in owners]
        if blocked: rejected[d]=blocked
        else:
            selected.append(d)
            for p in hits[d]: owners[p]=d
    return selected,rejected,owners

def check(Y, pairs, q, owner):
    n=prod(primes(Y))
    D=isqrt(n-1)
    selected, rejected=direct(n,D)
    s2,r2,owners=events(n,D)
    require(selected==s2, f"independent scan mismatch Y={Y}")
    require(set(rejected)==set(r2), f"independent rejection mismatch Y={Y}")
    require(owners[q]==owner, "wrong blocker owner")
    require(q>Y and q in primes(q), "blocker is not a large prime")
    for p,a,d in pairs:
        require(p>Y and p in primes(p) and p!=q, "delayed prime invalid")
        require(Y<d<a<=D and gcd(n,d)==1, "bad strict middle/eligibility")
        require(a in selected and owners[p]==a, "wrong delayed prime owner")
        require(rejected[d]==[(owner,q)] and r2[d]==[q], "blocker not unique")
        require((n-d)%p==0 and (a-d)%(2*p)==0, "not a previous odd hit")
        require(a-d<2*p*(Y+1), "outside local spacing window")
    print(f"PASS Y={Y} n={n} D={D} forced blocker {q} owned at {owner}; {pairs}")

for n,D,want in [(8,5,[0,1,3,5]),(16,5,[0,1,3,5]),(10,5,[0,1,3]),(2,2,[0,1])]:
    require(direct(n,D)[0]==events(n,D)[0]==want,"endpoint/window regression")
check(17,[(59,337,101),(211,523,101)],41,19)
check(19,[(79,307,149),(89,1271,1093)],59,31)
