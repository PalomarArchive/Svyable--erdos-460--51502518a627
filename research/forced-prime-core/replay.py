#!/usr/bin/env python3
"""Exact forced-prime diagnostic on five strict primorials.
This is the WHOLE middle band, not the asymptotic mesoscopic window.
No assertions that disappear under -O; no floats in any check.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def primes(D):
    flags = bytearray(b"\1") * (D+1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(D)+1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((D-p*p)//p+1)
    return [p for p in range(2, D+1) if flags[p]]


def scan(n, Y, D, ps):
    factors = [[] for _ in range(D+1)]
    for p in ps:
        for a in range(n % p or p, D+1, p):
            factors[a].append(p)
    owner, chosen, witnesses = {}, [], {}
    for a in range(1, D+1):
        if any(p <= Y for p in factors[a]):
            continue
        blockers = tuple(p for p in factors[a] if p in owner)
        if blockers:
            witnesses[a] = blockers
        else:
            chosen.append(a)
            for p in factors[a]:
                owner[p] = a
    return owner, chosen, witnesses


def verify(n, Y, D, ps, owner, chosen, witnesses):
    """Independent certificate pass by prime progressions, not offset scan.
    Checks anchor eligibility, uniqueness of owner, chronological coverage
    and every blocker row. p>D cannot block two offsets through D.
    """
    S = set(chosen)
    check(len(S) == len(chosen), "duplicate accepted offset")
    covered = defaultdict(list)
    independent_owner = {}
    for p in ps:
        hits = range(n % p or p, D+1, p)
        selected_hits = [a for a in hits if a in S]
        if n % p == 0:
            check(not selected_hits, (Y, p, "anchor collision"))
            continue
        check(len(selected_hits) <= 1, (Y, p, selected_hits))
        if selected_hits:
            b = selected_hits[0]
            independent_owner[p] = b
            for d in range(b+p, D+1, p):
                if gcd(n, d) == 1:
                    covered[d].append(p)
    check(independent_owner == owner, (Y, "owner mismatch"))
    check({a: tuple(v) for a,v in covered.items()} == witnesses,
          (Y, "chronological witness mismatch"))
    for a in range(1, D+1):
        eligible = gcd(n, a) == 1
        check((a in S) == (eligible and a not in covered),
              (Y, a, "greedy mismatch"))
    if Y <= 19:
        gcd_scan = []
        for a in range(1, D+1):
            if gcd(n,a)==1 and all(gcd(n-a,n-b)==1 for b in gcd_scan):
                gcd_scan.append(a)
        check(gcd_scan == chosen, (Y, "direct gcd mismatch"))


def loads(P, owner):
    result = defaultdict(Fraction)
    for p in P:
        result[owner[p]] += Fraction(1,p)
    return result


def iv(values):
    """Enclosure in integer units 10^-12; exact termwise floors."""
    Q = 10**12
    lo = count = 0
    for x in values:
        lo += x.numerator*Q//x.denominator
        count += 1
    return lo, lo+count


def test(Y, T=2):
    n = prod(primes(Y))
    D = isqrt(n-1)
    # All witness primes >Y>=17, so (log_2 log_2 p)^4 >=16.
    # Prove the upper-use condition for every d<=D by integer arithmetic.
    check(Y>=17 and D < (Y+1)**16, (Y, "qualifier proof unavailable"))
    ps = primes(D)
    owner, chosen, witnesses = scan(n,Y,D,ps)
    verify(n,Y,D,ps,owner,chosen,witnesses)
    # For the whole middle band, uses at offset 1 and p>a*Y^2
    # are free. Every remaining use satisfies the exact qualifiers.
    hard = [w for w in witnesses.values()
            if all(owner[p]>Y and p<=owner[p]*Y*Y for p in w)]
    mandatory = {w[0] for w in hard if len(w)==1}
    residual = [w for w in hard if not mandatory.intersection(w)]
    pool = {p for w in residual for p in w}
    check(not mandatory.intersection(pool), "residual overlaps mandatory")
    used = set(mandatory)
    base = loads(mandatory,owner)
    current = defaultdict(Fraction,base)
    for w in residual:
        if used.intersection(w):
            continue
        def increment(p):
            a=owner[p]
            h=current[a]
            cap=Fraction(T,a)
            return (max(0,h+Fraction(1,p)-cap)-max(0,h-cap), Fraction(1,p),p)
        p=min(w,key=increment)
        used.add(p)
        current[owner[p]]+=Fraction(1,p)
    check(all(used.intersection(w) for w in hard), "infeasible extension")
    # Exact zero marginal charge per owner proves global optimality:
    # every cover contains mandatory, and this cover attains its cost.
    for a,h in current.items():
        cap=Fraction(T,a)
        check(max(h-cap,0)==max(base[a]-cap,0), (Y,a,"nonzero headroom charge"))
    all_paid={p for w in hard for p in w}
    delay={p for p in mandatory if owner[p]>2*p}
    counts=defaultdict(int)
    for p in mandatory:
        counts[owner[p]]+=1
    multiplicity={p for p in mandatory if counts[owner[p]]>2}
    print("Y",Y,"D",D,"hard",len(hard),"forced",len(mandatory),
          "all-paid",len(all_paid),"residual",len(residual),
          "pool",len(pool),"extension",len(used-mandatory),
          "forced-prime-mass",iv(Fraction(1,p) for p in mandatory),
          "optimal-excess(T=2)",iv(max(h-Fraction(T,a),0) for a,h in base.items()),
          "delay>2 mass",iv(Fraction(1,p) for p in delay),
          "multiplicity>2 mass",iv(Fraction(1,p) for p in multiplicity))


if __name__ == "__main__":
    for Y in (17,19,23,29,31):
        test(Y)
    print("PASS: all five exact optima at T=2; independent progression verifier")
