"""Exact replay of the forced-baseline residual row-price certificate."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt
from random import Random


def check(ok):
    if not ok:
        raise AssertionError("owner-dual audit failed")


def dual(edges, caps):
    rem = caps.copy()
    credit = Q(0)
    for edge in edges:
        price = min(rem[p] for p in edge)
        credit += price
        for p in edge:
            rem[p] -= price
    return credit


def factor(x):
    p = 2
    while p * p <= x:
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        yield x


def real_trace(n):
    # Offset eligibility via gcd; accept by prior prime ownership, checking
    # every acceptance against the original pairwise gcd recursion.
    select, edges, owners = [], [], {}
    for d in range(1, isqrt(n - 1) + 1):
        if gcd(d, n) != 1:
            continue
        m = n - d
        ps = tuple(factor(m))
        prior = tuple(p for p in ps if p in owners)
        check(bool(prior) == any(gcd(m, n - a) > 1 for a in select))
        if prior:
            edges.append(prior)
        else:
            select.append(d)
            for p in ps:
                owners[p] = d
    return edges, owners


def fixture(Y, n):
    edges, owners = real_trace(n)
    forced = {e[0] for e in edges if len(e) == 1}
    free = {p for p in owners if owners[p] == 1}
    middle = forced - free
    residual = [e for e in edges if not set(e).intersection(forced | free)]
    check(residual == ([(659, 673)] if Y == 23 else []))
    counts = 0
    for T in (Q(0), Q(1), Q(773, 673), Q(941, 659), Q(2), Q(10)):
        H = defaultdict(Q)
        for p in middle:
            H[owners[p]] += Q(1, p)
        cap = {}
        for p in {p for e in residual for p in e}:
            a = owners[p]
            z = H[a] - T / a
            cap[p] = max(0, z + Q(1, p)) - max(0, z)
        d = dual(residual, cap)
        check(d == (max(0, Q(1, 673) - T / 773) if Y == 23 else 0))
        if Y == 23 and T == 1:
            check(d == Q(100, 520229))
        counts += 1
    return counts


def artificial():
    # Two residual rows. All four optional primes share an owner. Any
    # first addition is free; any pair puts that owner above tariff.
    edges = [(0, 1), (2, 3)]
    check(dual(edges, dict.fromkeys(range(4), Q(0))) == 0)
    check(dual(edges, dict.fromkeys(range(4), Q(3))) - 5 == 1)
    # Reused prime must pay both row prices from one budget.
    check(dual([(0, 1), (0, 2)], dict.fromkeys(range(3), Q(1))) == 1)
    rng = Random(460)
    counts = 0
    for _ in range(700):
        owner = [rng.randrange(3) for _ in range(7)]
        w = [Q(rng.randrange(11), 7) for _ in owner]
        z = [Q(rng.randrange(-9, 10), 5) for _ in range(3)]
        rows = [tuple(sorted(rng.sample(range(7), rng.randrange(2, 5))))
                for _ in range(rng.randrange(6))]
        base = sum(max(0, x) for x in z)
        caps = {p: max(0, z[a] + w[p]) - max(0, z[a])
                for p, a in enumerate(owner)}
        lo = base + dual(rows, caps)
        slopes = [Q(rng.randrange(5), 4) for _ in z]
        caps2 = {p: slopes[a] * w[p] for p, a in enumerate(owner)}
        lo2 = sum(t * x for t, x in zip(slopes, z)) + dual(rows, caps2)
        opt = None
        for bits in product((0, 1), repeat=len(owner)):
            if not all(any(bits[p] for p in row) for row in rows):
                continue
            load = z[:]
            for p, bit in enumerate(bits):
                if bit:
                    load[owner[p]] += w[p]
            cur = sum(max(0, x) for x in load)
            opt = cur if opt is None else min(opt, cur)
        check(opt is not None and max(lo, lo2) <= opt)
        counts += 1
    return counts


if __name__ == "__main__":
    print("PASS:", artificial(), "exhaustively optimized rational fixtures;",
          fixture(19, 9699690) + fixture(23, 223092870),
          "exact primorial tariff checks (Y=19,23)")
