"""Run with python3 research/escape.py. Written proof in Escape.md."""
from math import gcd, isqrt, prod


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def direct(n, anchor, limit):
    owners = [n] if anchor else []
    out = []
    for a in range(1, min(n, limit + 1)):
        if all(gcd(n-a, m) == 1 for m in owners):
            owners.append(n-a)
            out.append(a)
    return out


def factors(m):
    d = 2
    while d*d <= m:
        if m % d == 0:
            yield d
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        yield m


def reserved(n, anchor, limit):
    used = set(factors(n)) if anchor else set()
    out = []
    for a in range(1, min(n, limit + 1)):
        fs = set(factors(n-a))
        if used.isdisjoint(fs):
            out.append(a)
            used.update(fs)
    return out


def check(n):
    q = next(p for p in range(2, n+2) if prime(p) and n % p)
    limit = min(n-1, max(32, 2*q+1))
    a = direct(n, True, limit)
    assert a == reserved(n, True, limit)
    u = direct(n+1, False, limit+1)
    assert u == reserved(n+1, False, limit+1) == [1]+[x+1 for x in a]
    end = 2 if q == 2 else 2*q
    assert [x for x in a if x <= end] == [1]+[
        p for p in range(q, min(n, end+1)) if prime(p) and n % p]
    if q < n:
        assert a[1] == q
    if q > 2 and 2*q+1 < n:
        assert ((2*q+1 in a) == (gcd(2*q+1,n) == gcd(n-1,q) == 1))
    return q > 2 and any(gcd(x,n) == 1 and x not in a for x in range(1,limit+1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: asserts are the tests")
    bad = [n for n in range(2,10001) if check(n)]
    assert bad[0] == 10
    assert direct(8,True,5) == [1,3,5] and 8-5 == 3
    # Positive control: n=16 is the all-rough q=3 comparison (marks 15,13,11).
    assert direct(16,True,5) == [1,3,5]
    # Falsifier control: at n=10 offset 5 is blocked by the anchor (mark 5).
    assert direct(10,True,5) == [1,3] and 5 not in direct(10,True,9)
    # Boundary control: strict cutoff a < n; n=2 selects only offset 1.
    assert direct(2,True,5) == [1]
    assert direct(4,True,3) == [1,3]
    assert direct(3,False,2) == [1,2]
    for y in (5,11,17,23,29):
        check(prod(p for p in range(2,y+1) if prime(p)))
    print("PASS: 9999 consecutive anchors + 5 primorials, both scans and shifts")
    print("first failure of extending coprimality alone:", bad[0])
    print("controls: n=8,16 -> [1,3,5]; n=10 -> [1,3] (offset 5 blocked); n=2 -> [1]")

    cases = 0
    for q in (3, 5, 7, 11, 13, 17, 19, 23):
        ps = [p for p in range(q, 2*q) if prime(p)]
        for mask in range(1 << (len(ps)-1)):
            mod = prod(p for p in range(2,q) if prime(p))
            n = 0
            for j, p in enumerate(ps):
                residue = ps[j+1]-p if mask >> j & 1 else 1
                n += mod * ((residue-n)*pow(mod,-1,p) % p)
                mod *= p
            n += mod
            assert direct(n,True,2*q) == [1]+ps
            for i,p in enumerate(ps):
                proper = any((n-p)%r == 0 for r in range(2,p+1))
                assert proper == bool(mask << 1 & (1 << i))
            cases += 1
    print("CRT masks passed:", cases)
