"""Finite falsifiers and independent exact tests for the affine bills."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt


def require(cond, *context):
    if not cond:
        raise RuntimeError(context)


@lru_cache(None)
def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def scans(n):
    left, right, used = [0], [0], set()
    for d in range(n):
        if d and all(gcd(n - d, n - e) == 1 for e in left):
            left.append(d)
        fs = {q for q in primes if (n-d) % q == 0}
        if used.isdisjoint(fs):
            used.update(fs)
            if d:
                right.append(d)
    require(left == right, n)
    return set(left)


def assess(n, sel, b, u, v, D):
    global bills, tested, clean, doubled, rough, earlier, hit_count, confined
    if b*n+u < v:
        return
    defect = {q for q in primes if q <= D and (b*n+u-v) % q}
    centres = [e for e in sel if b*e+u == v]
    if centres:
        s = centres[0]
        for d in sel:
            if s < d <= D:
                require(all(q in defect for q in primes if (d-s) % q == 0), n, s, d)
        confined += 1
        return
    rows, owners = {}, {}
    for p in primes:
        if p <= max(2, u, v):
            continue
        for k in (1, 2):
            if k == 2 and 2 not in defect:
                continue
            d, rem = divmod(v+k*p-u, b)
            if rem or not 0 < d <= D:
                continue
            tested += 1
            h = [q for q in defect if q <= d and (n-d) % q == 0]
            for e in sel:
                if e < d:
                    require(all(q == p or q in h for q in primes
                                if (n-d) % q == (d-e) % q == 0), n, p, d, e)
            if h:
                hit_count += 1
            else:
                clean += 1
                doubled += k == 2
                if d < p:
                    rough += 1
                    require(all((n-d) % q for q in primes if q <= d), n, d, p)
                if p > u+1:
                    require(d in sel, n, d, p, b, u, v)
                if d not in sel:
                    earlier += 1
                    require(p == u+1 and 1 in sel, n, p, u)
                es = [e for e in sel if 0 < e <= d and b*e+u-v in (p, 2*p)]
                require(es, n, b, u, v, d)
                for e in es:
                    require(owners.setdefault(e, p) == p, n, e)
            rows[p] = (d, h)
    for K in (None, 59):
        def w(d):
            return F(1, d) if K is None else K//d
        raw = sum(w(3*p) for p in rows)
        fees = sum(w(3*p) for q in defect for p, (_, h) in rows.items() if q in h)
        cost = sum(w(d) for d in sel if 0 < d <= D)
        require(raw <= fees + cost, n, b, u, v, D, K)
        require(sum(w(3*p) for p, (_, h) in rows.items() if not h) <= cost)
        bills += 1


primes = [p for p in range(2, 1601) if prime(p)]
bills = tested = clean = doubled = rough = earlier = hit_count = confined = 0
for n in range(2, 161):
    sel = scans(n)
    for b, u, v in [(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 4),
                    (1, 1, 0), (1, 2, 0), (2, 0, 1), (2, 1, 0),
                    (3, 1, 0), (3, 0, 2), (4, 0, 3), (5, 2, 0)]:
        for D in sorted({0, 1, n//2, n-1}):
            assess(n, sel, b, u, v, D)
# p=3, b=1, u=2, v=0, n=7, k=2. No defect hits d=4
# but 3 divides both marks 6 and 3, and owner 1 pays.
require(4 not in scans(7) and 1 in scans(7) and gcd(6, 3) == 3)
# A selected centre is a genuine obstruction, even with zero defect.
require(3 not in scans(6) and 0 in scans(6))
# Perturb the centre status while retaining the same rational line.
require(2 in scans(5) and 2 not in scans(6))
require(all(x > 0 for x in (bills, tested, clean, doubled, rough, earlier, hit_count, confined)))
print("bills, rows, clean, clean doubled, rough, earlier, hit, root cases")
print(bills, tested, clean, doubled, rough, earlier, hit_count, confined)
print("PASS")
