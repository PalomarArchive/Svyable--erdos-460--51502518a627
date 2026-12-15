"""Independent strict gcd replay of quarter-rough candidates."""
from math import gcd, isqrt, prod
from random import Random

CAP = 640
PRIMES = tuple(x for x in range(2,CAP+1)
               if all(x%d for d in range(2,isqrt(x)+1)))


def check(ok):
    if not ok:
        raise AssertionError("quarter-rough replay failed")


def trace(n, anchor, cap=CAP):
    used = {0} if anchor else set()
    for a in range(1,min(n-1,cap)+1):
        if all(gcd(n-a,n-b)==1 for b in used):
            used.add(a)
    return used


def small_factors(n,a):
    return [p for p in PRIMES if p<=a and (n-a)%p==0]


def blockers(n,a,e,used):
    ps=small_factors(n,a)
    return ({a-2*p for p in ps if 2*p<=a and a-2*p in used},
            {e for p in ps if a-e in (p,3*p) and (n-e)%p==0})


def audit(n,anchor):
    used=trace(n,anchor)
    e=1 if n%2 else 0 if anchor else 2
    for a in range(8,min(n-1,CAP)+1):
        ps=small_factors(n,a)
        if any(4*p<=a for p in ps):
            continue
        odd,res=blockers(n,a,e,used)
        check(all(2*b<a for b in odd))
        check(odd|res == {b for b in used if b<a and gcd(n-a,n-b)>1})
        check((a not in used)==bool(odd|res))
        if 64*n<=a**3 and a*a<n:
            check(sum(2*p<=a for p in ps)<=1)


if __name__ == "__main__":
    # Primorial 210: two candidates that the half-rough gate cannot decide.
    A=trace(210,True)
    check(blockers(210,23,0,A)==({1},set()) and 23 not in A)
    check(blockers(210,41,0,A)==(set(),set()) and 41 in A)
    # The three-step reserve term and the zero-offset odd term are necessary.
    check(blockers(13,10,1,trace(13,True))==(set(),{1}))
    check(blockers(15,10,1,trace(15,True))==({0},set()))
    check(10 in trace(15,False))
    # Strict threshold matters: the weaker a <= 4p allows an unlisted blocker.
    check(small_factors(15,12)==[3] and 12 not in trace(15,True))
    check(blockers(15,12,1,trace(15,True))==(set(),set()))
    # Strict a<n; the terminal unit has no blockers.
    check(19 in trace(20,True) and not small_factors(20,19))
    rng=Random(4604)
    ns=[*range(9,701),*(rng.randrange(9,10**15) for _ in range(160)),
        *(prod(p for p in PRIMES if p<=y) for y in PRIMES if 5<=y<=47)]
    for n in ns:
        for anchor in (False,True):
            audit(n,anchor)
    print(f"PASS: {2*len(ns)} strict prefixes; exact blockers, threshold, and convention controls")
