"""Direct gcd and independently calculated residue profiles, exact weights."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod


def check(ok, *context):
    if not ok:
        raise RuntimeError(context)


def primes(d):
    return [p for p in range(2, d+1) if all(p%j for j in range(2, isqrt(p)+1))]


def scan(n, d):
    s = [0]
    for a in range(1, d+1):
        if all(gcd(n-a, n-b) == 1 for b in s):
            s.append(a)
    return s


def lift(r):
    Q = prod(r)
    return Q + sum((Q//p)*pow(Q//p, -1, p)*v for p,v in r.items())%Q


def smooth(m, E):
    for p in E:
        while m%p == 0:
            m //= p
    return m == 1


def mass(xs):
    return sum((F(1,a) for a in xs if a), F(0))


def batch(d, E, stages, residue):
    n = lift(residue)
    s = scan(n, d)
    check(n>d and s == scan(n+prod(residue), d))
    old = mass(a for a in s if a and smooth(a, E))
    cap = old
    for P,Q,M in stages:
        E = E | P | Q
        for p in P:
            for m in range(1, min(M,d//p)+1):
                check(any(b < p*m and gcd(n-b,p*m-b)>1 for b in s))
        h = [a for a in range(1,d+1) if smooth(a,E)]
        term = mass(Q)*mass(h)+mass(P)*mass(a for a in h if a>M)
        new = mass(a for a in s if a and smooth(a,E))
        check(new <= old+term)
        old, cap = new, cap+term
    check(mass(s) == old <= cap)
    return s


def main():
    tested = active = releases = 0
    for d in range(2, 12):
        ps = primes(d)
        for vs in product(*(range(p) for p in ps)):
            r = dict(zip(ps,vs))
            n = lift(r)
            s = scan(n,d)
            check(s == scan(n+prod(ps),d), r)
            forced = [a for a in range(d+1) if all(a%p!=r[p] for p in ps if p<=a)]
            check(set(forced) <= set(s))
            if all(b in s for b in vs):
                check(s == forced)
                active += 1
            tested += 1
            for p,b in r.items():
                if b in s:
                    check([e for e in s if (n-e)%p == 0] == [b])
    for c in (1,2):
        for Z in (2,3,5):
            d = 21
            candidates = [p for p in primes(d//c) if p>Z]
            for mask in product((0,1),repeat=len(candidates)):
                P = [p for p,m in zip(candidates,mask) if m]
                r = {p:int(p in P) for p in primes(d)}
                r[2] = c-1
                if any((c*p)%q == 1 for p in P for q in P):
                    continue
                s = scan(lift(r),d)
                check(all(c*p in s for p in P) and mass(P)/c <= mass(s))
                releases += 1
    # Residues 2->0, 3->1 force rejection of 7, even when 1 owns 7.
    # The owner of 7 is offset 1. Removing cross-prime independence fails.
    r = {2:0,3:1,5:0,7:1}
    check(7 not in scan(lift(r),7))
    # Inactive first-hit residue 2 mod 3 at n=8: a=5 survives 3.
    check(5 in scan(8,5) and 2 not in scan(8,5) and 5%3 == 8%3)
    # Three active positive owners. The shields are 3 | 5-2 and 7 | 11-4.
    r = {p:0 for p in primes(51)}
    r.update({2:1,3:2,5:2,7:4,11:4})
    s = batch(51,{2},[({5},{3},1),({11},{7},1)],r)
    check({0,1,2,4} <= set(s) and 5 not in s and 11 not in s)
    print("profiles",tested,"all-active",active,"release sets",releases,"two-stage",s)
    print("PASS")


if __name__ == "__main__":
    main()
