#!/usr/bin/env python3
"""Exact finite regression of aligned upper-band transport; no floats."""
from fractions import Fraction
from math import gcd


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def gcd_scan(n, anchor):
    accepted = []
    for a in range(1, n):
        if anchor and gcd(n-a, n) != 1:
            continue
        if all(gcd(n-a, n-b) == 1 for b in accepted):
            accepted.append(a)
    return set(accepted)


def factors(m):
    out = set()
    d = 2
    while d*d <= m:
        while m%d == 0:
            out.add(d)
            m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def prime_scan(n, anchor):
    used = factors(n) if anchor else set()
    accepted = set()
    for a in range(1, n):
        f = factors(n-a)
        if not f.intersection(used):
            accepted.add(a)
            used.update(f)
    return accepted


def deep(m, cutoff):
    check(m > 0, ("strict mark", m))
    return all(p > cutoff for p in factors(m))


def weight(S):
    return sum((Fraction(1, a) for a in S), Fraction())


def main():
    scans = {}
    for n in range(2, 151):
        for b in (False, True):
            S = gcd_scan(n, b)
            check(S == prime_scan(n, b), (n, b, "independent scan"))
            check(all(0 < a < n for a in S), (n, b, "strict"))
            scans[n, b] = S
    rows = slices = lost = gained = 0
    for n in range(2, 121):
        for h in range(0, min(12, n-1)+1):
            for b in (False, True):
                for c in (False, True):
                    S, T = scans[n,b], scans[n+h,c]
                    for F in (2, 3, 5):
                        A = max(1, h)
                        eligible = set(range(A, n))
                        for a in eligible:
                            check(n+h-(a+h) == n-a, (n,a,h,"same mark"))
                            if a in S and a+h not in T:
                                check(not deep(n-a,F*a), (n,a,h,b,c,F,"earlier fringe"))
                                lost += 1
                            if a+h in T and a not in S:
                                check(not deep(n-a,F*(a+h)), (n,a,h,b,c,F,"later fringe"))
                                gained += 1
                            rows += 1
                        # Empty, singleton, half, and complete aligned slices.
                        for D in sorted({A-1, A, (A+n)//2, n-1}):
                            I = {a for a in eligible if a<=D}
                            E = S & I
                            Z = {a+h for a in I if a+h in T}
                            e = weight(E)
                            z = weight(Z)
                            ef = weight(a for a in E if not deep(n-a,F*a))
                            zf = weight(d for d in Z if not deep(n+h-d,F*d))
                            delta = sum((Fraction(1,a)-Fraction(1,a+h) for a in E), Fraction())
                            check(z<=e+zf and e<=z+ef+delta,
                                  (n,h,b,c,F,A,D,e,z,ef,zf,delta))
                            slices += 1
    # Both hypotheses genuinely needed, on actual anchored scans.
    check(1 in scans[6,True] and deep(5,2) and 6 not in scans[11,True],
          "large shift falsifier")
    check(2 in scans[5,True] and deep(3,2) and 3 not in scans[6,True],
          "F=1 falsifier")
    check(1 in scans[2,True] and 2 in scans[3,True] and deep(1,100),
          "unit boundary")
    check(not deep(2,2) and deep(2,1), "strict cutoff equality")
    check(lost>0 and gained>0, "nonvacuity")
    print("PASS",len(scans),"independent scans,",rows,"aligned rows,",slices,"weighted slices")
    print("Nonvacuous earlier-only/later-only incidences:",lost,gained)
    print("PASS shift>offset and F=1 falsifiers; unit, empty slice, strict cutoff boundaries")


if __name__ == "__main__":
    main()
