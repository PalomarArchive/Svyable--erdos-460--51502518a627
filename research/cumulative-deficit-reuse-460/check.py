#!/usr/bin/env python3
"""Independent exact replay for the cumulative-deficit / owner-reuse reduction.

Two independent greedy implementations (pairwise-gcd scan and prime-factor
used-set scan) must agree on every endpoint.  All charge/cost comparisons
are exact rationals (fractions.Fraction).  Guards use explicit raises so
the checker still fails under `python3 -O`.
"""
import math
import sys
from collections import Counter
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def primes_upto(n):
    sieve = [True] * (n + 1)
    out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            step = i
            start = i * i
            if start <= n:
                sieve[start:n + 1:step] = [False] * ((n - start) // step + 1)
    return out


def greedy_gcd(n):
    """Anchored scan: offset d selected iff gcd(n-d, n-a)=1 for all earlier
    selected a (including anchor a=0)."""
    sel = []
    for d in range(n):
        if all(math.gcd(n - d, n - a) == 1 for a in sel):
            sel.append(d)
    return sel


def greedy_factors(n):
    """Same scan via prime-factor used-set."""
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def fac(m):
        s = set()
        while m > 1:
            p = spf[m]
            s.add(p)
            while m % p == 0:
                m //= p
        return s

    sel, used = [], set()
    for d in range(n):
        f = fac(n - d)
        if f.isdisjoint(used):
            sel.append(d)
            used |= f
    return sel


def owners_of(n, sel):
    owner = {}
    for d in sel:
        m = n - d
        x = m
        p = 2
        while p * p <= x:
            if x % p == 0:
                owner[p] = d
                while x % p == 0:
                    x //= p
            p += 1 if p == 2 else 2
        if x > 1:
            owner[x] = d
    return owner


def analyze(n, sel):
    owner = owners_of(n, sel)
    ps = primes_upto(n - 1)
    for p in ps:
        require(p in owner, f"prime {p} unowned at n={n}")
    cost = sum(Fraction(1, d) for d in sel if d > 0)
    rows = [p for p in ps if owner[p] > 0]
    charge = sum(Fraction(1, owner[p]) for p in rows)
    fibres = Counter(owner[p] for p in rows)
    K = max(fibres.values()) if fibres else 0
    # Aggregate charge inequality (exact rational form of the Lean theorem).
    require(charge <= K * cost, f"aggregate charge fails n={n}")
    # Fibre product divides the owner mark; band bound B^len <= n-d.
    for d, cnt in fibres.items():
        fibre = [p for p in rows if owner[p] == d]
        prod = 1
        for p in fibre:
            prod *= p
        require((n - d) % prod == 0, f"fibre product does not divide mark n={n} d={d}")
        B = min(fibre)
        require(B ** cnt <= n - d, f"band product bound fails n={n} d={d}")
    return cost, charge, K, owner


def main():
    endpoints = 0
    max_ratio = Fraction(0)
    # Complete endpoints, both implementations.
    for n in range(3, 601):
        a, b = greedy_gcd(n), greedy_factors(n)
        require(a == b, f"greedy implementations disagree n={n}")
        cost, charge, K, _ = analyze(n, a)
        if cost > 0:
            max_ratio = max(max_ratio, charge / cost)
        endpoints += 1
    # Larger endpoints, factor implementation + exact analysis.
    for n in [1000, 1260, 2310, 2311, 30030, 30031]:
        sel = greedy_factors(n)
        cost, charge, K, owner = analyze(n, sel)
        print(f"n={n} cost={float(cost):.4f} charge={float(charge):.4f} K={K}")
        endpoints += 1
    # Primorial-plus-one falsifier histories: every prime p<=y owned at 1.
    primorials = [(6, [2, 3]), (30, [2, 3, 5]), (210, [2, 3, 5, 7]),
                  (2310, [2, 3, 5, 7, 11]), (30030, [2, 3, 5, 7, 11, 13])]
    for q, ps in primorials:
        n = q + 1
        sel = greedy_factors(n)
        require(1 in sel, f"offset 1 not selected at n={n}")
        owner = owners_of(n, sel)
        for p in ps:
            require(owner[p] == 1, f"prime {p} not owned at 1 for n={n}")
        print(f"falsifier n={n}: fibre(1) contains {ps}")
    # Negative control: cap K=1 (injective owners) is false already at n=31.
    sel = greedy_factors(31)
    cost, charge, K, owner = analyze(31, sel)
    require(K >= 3 and charge > cost, "K=1 control should fail at n=31")
    # Boundary controls: empty rows / zero scale are trivial in Lean;
    # here check the smallest endpoints by hand.
    require(greedy_gcd(3) == [0, 1, 2], "n=3 history")
    require(greedy_gcd(6) == [0, 1, 5], "n=6 history")
    print(f"OK endpoints={endpoints} max charge/cost (n<=600)={float(max_ratio):.4f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
