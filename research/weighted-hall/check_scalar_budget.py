#!/usr/bin/env python3
"""Exact scalar-budget barrier controls and actual strict-scan cost checks."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def gcd_scan(n):
    selected = [0] if n else []
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    return selected

def factor_scan(n):
    selected, used = [], set()
    for a in range(n):
        x, ps, p = n-a, set(), 2
        while p*p <= x:
            if x % p == 0:
                ps.add(p)
                while x % p == 0:
                    x //= p
            p += 1
        if x > 1:
            ps.add(x)
        if not used.intersection(ps):
            selected.append(a)
            used.update(ps)
    return selected

def rhs(B, C, L):
    return (1 + (B-1)*C)*L

def main():
    require(gcd_scan(2) == [0,1], "strict n=2 boundary")
    require(gcd_scan(1) == [0], "n>=2 hypothesis boundary")
    cost_checks = 0
    for n in range(2, 401):
        selected = gcd_scan(n)
        require(selected == factor_scan(n), ("independent scan", n))
        require(1 in selected, ("forced offset one", n))
        cost = sum((Q(1,a) for a in selected if a), Q(0))
        require(cost >= 1, ("full same-endpoint cost", n, cost))
        for B in {1, n//2, n-1}:
            K = B
            require(Q(K) <= rhs(Q(B), Q(1), Q(1)), ("unit extreme", n, B))
            require(Q(K) <= rhs(Q(B), cost, Q(1)), ("actual scalar", n, B))
            cost_checks += 1

    values = [Q(-1), Q(0), Q(1,2), Q(1), Q(3,2), Q(2), Q(3), Q(4)]
    scalar_checks = 0
    for K,B,C,L in product(values, repeat=4):
        if K <= B and B >= 1 and C >= 1 and L >= 1:
            require(K <= rhs(B,C,L), ("scalar", K,B,C,L))
            require(K <= rhs(B,Q(1),L), ("unit", K,B,L))
            scalar_checks += 1
    rows = [(Q(1),Q(1),Q(1)), (Q(3,2),Q(2),Q(5,4)),
            (Q(7),Q(7),Q(2))]
    cone_checks = 0
    for coeff in product([Q(0), Q(1,3), Q(1), Q(2)], repeat=3):
        left = sum((w*K for w,(K,B,L) in zip(coeff,rows)), Q(0))
        right = sum((w*rhs(B,Q(1),L) for w,(K,B,L) in zip(coeff,rows)), Q(0))
        require(left <= right, ("unit cone", coeff,left,right))
        cone_checks += 1

    # Each omitted scalar hypothesis has a concrete exact failure.
    bad = [(Q(3),Q(2),Q(1),Q(1)), (Q(2),Q(2),Q(1,2),Q(1)),
           (Q(2),Q(2),Q(1),Q(1,2)), (Q(0),Q(0),Q(2),Q(1))]
    for row in bad:
        K,B,C,L = row
        require(not K <= rhs(B,C,L), ("missing-hypothesis control",row))
    require(not Q(-1) <= Q(-1)*rhs(Q(2),Q(1),Q(1)),
            "negative cone coefficient control")

    # An invalid chronological history still passes every scalar extremum.
    fake = [0,1,3,9,11,13]
    require(fake != gcd_scan(14), "fake history must be genuinely false")
    require(all(gcd(14-a,14-b)==1 for i,a in enumerate(fake) for b in fake[:i]),
            "fake pairwise control")
    require(all(gcd(14-5,14-b)==1 for b in fake if b<5),
            "missing positive offset is legal")
    fake_cost = sum((Q(1,a) for a in fake if a),Q(0))
    require(fake_cost >= 1, "fake baseline")
    for B in range(1,14):
        require(Q(B) <= rhs(Q(B),fake_cost,Q(1)), ("fake scalar",B))
    print("PASS scalar cases",scalar_checks,"conic cases",cone_checks,
          "actual cost budgets",cost_checks,"endpoints 2..400")
    print("PASS four missing-hypothesis falsifiers, negative coefficient, "
          "n=1/n=2 boundary, fake n=14 history")

if __name__ == "__main__":
    main()
