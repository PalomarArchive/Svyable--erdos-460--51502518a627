#!/usr/bin/env python3
"""Independent exact rational replay of shifted-owner capacities.

Finite instances only: no sieve is certified. Explicit raises survive -O.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prime_factors(m):
    factors = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            factors.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        factors.append(m)
    return factors


def gcd_scan(n, anchored=True):
    selected = [0] if anchored and n else []
    for d in range(1, n):
        if all(gcd(n-d, n-b) == 1 for b in selected):
            selected.append(d)
    return selected


def factor_scan(n, anchored=True):
    selected, owner = [], {}
    for d in range(0 if anchored else 1, n):
        factors = prime_factors(n-d)
        if not any(q in owner for q in factors):
            selected.append(d)
            for q in factors:
                owner[q] = d
    return selected, owner


def weight(values):
    return sum((Fraction(1, b) for b in values if b), Fraction())


def main():
    counters = defaultdict(int)
    for n in range(2, 401):
        selected, owner = factor_scan(n)
        require(selected == gcd_scan(n), ("scanner", n))
        cost = weight(selected)
        for q, b in owner.items():
            for H in sorted({b, min(n-1, b+q-1), min(n-1, b+q), n-1}):
                ds = [d for d in range(b+1, H+1) if (n-d) % q == 0]
                cap = max(H-b, 0)//q
                require(len(ds) == cap, ("exact shifted count", n, q, b, H))
                counters["shifted_fibres"] += 1
        for P in (2, 4, 8, 16, 32):
            for J in (1, 2, 3):
                H = min(n-1, 2*J*P)
                row_mass = defaultdict(Fraction)
                rows_by_q = defaultdict(set)
                incident_by_q = defaultdict(Fraction)
                for p, t in owner.items():
                    if not P < p <= 2*P:
                        continue
                    for j in range(J):
                        d = n % p+j*p
                        if not 0 < d <= H or not d < t:
                            continue
                        row_mass[d] += Fraction(1, p)
                        blockers = [q for q in prime_factors(n-d)
                                    if owner[q] < d and q != p]
                        require(blockers, ("missing blocker", n, p, j, d))
                        for q in blockers:
                            rows_by_q[q].add(d)
                            incident_by_q[q] += Fraction(1, p)
                        counters["target_rows"] += 1
                C = max(row_mass.values(), default=Fraction())
                family_load, family_cap = defaultdict(Fraction), defaultdict(Fraction)
                for q, ds in rows_by_q.items():
                    b = owner[q]
                    actual = sum((row_mass[d] for d in ds), Fraction())
                    require(actual == incident_by_q[q], ("row multiplicity", n, P, J, q))
                    cap = ((H-b)//q)*C
                    require(actual <= cap, ("rational shifted capacity", n, P, J, q))
                    family_load[b] += actual
                    family_cap[b] += cap
                    counters["rational_label_caps"] += 1
                for B in sorted({0, 1, 3, min(8, n-1), H}):
                    early = [b for b in selected if 0 < b <= B]
                    prefix_cost = weight(early)
                    require(Fraction(len(early)) <= B*prefix_cost, ("harmonic count", n, B))
                    require(prefix_cost <= cost, ("same endpoint cost", n, B))
                    E = max((family_cap[b] for b in early), default=Fraction())
                    total = sum((family_load[b] for b in early), Fraction())
                    require(total <= E*B*cost, ("early retirement", n, P, J, B))
                    counters["early_owner_budgets"] += 1
    require(len([1, 7, 13, 19]) > (19-1)//6, "chronology falsifier")
    require(all((31-d) % 6 == 0 for d in [1, 7, 13, 19]), "falsifier divisibility")
    require(weight(gcd_scan(6)) == Fraction(6, 5), "anchored n=6")
    require(weight(gcd_scan(6, False)) == Fraction(61, 30), "unanchored n=6")
    require(3*(Fraction(1, 5)+Fraction(1, 7)) == Fraction(36, 35), "rational control")
    require(3*(Fraction(1, 5)+Fraction(1, 7)) > 3*Fraction(1, 5), "one-label undercharge")
    print("PASS", ", ".join(f"{key}={value}" for key, value in sorted(counters.items())))
    print("PASS strict chronology, shared-row reciprocal weights, empty prefix, n=6 convention switch")


if __name__ == "__main__":
    main()
