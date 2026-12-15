#!/usr/bin/env python3
"""Independent gcd/factor-scan replay on the actual strict anchored process."""
from collections import Counter
from math import gcd, prod
from fractions import Fraction

LIMIT = 1500
FACTORS = [[] for _ in range(LIMIT + 1)]
for p in range(2, LIMIT + 1):
    if not FACTORS[p]:
        for x in range(p, LIMIT + 1, p):
            FACTORS[x].append(p)
WHEELS = [(y, prod(p for p in range(2, y + 1) if FACTORS[p] == [p]))
          for y in (1, 2, 3, 5, 7)]


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def gcd_scan(n):
    a_set = []
    for a in range(n):
        if all(gcd(n-a, n-c) == 1 for c in a_set):
            a_set.append(a)
    return a_set


def factor_scan(n):
    owners = {}
    selected = []
    for a in range(n):
        if not any(p in owners for p in FACTORS[n-a]):
            selected.append(a)
            for p in FACTORS[n-a]:
                owners[p] = a
    return selected, owners


def witness(n, a, owners):
    return {q: owners[q] for q in FACTORS[n-a] if owners[q] < a}


def main():
    counts = Counter()
    first_sharing = None
    first_contraction = None
    first_sweep = None
    first_positive_sweep = None
    first_anchor_only_sweep = None
    for n in range(2, LIMIT + 1):
        selected, owners = factor_scan(n)
        require(selected[0] == 0 and selected[-1] == n-1, ('boundary', n))
        if n <= 250 or n in (406, 1248, LIMIT):
            require(selected == gcd_scan(n), ('independent scans', n))
            counts['direct gcd crosschecks'] += 1
        for b in selected:
            ps = FACTORS[n-b]
            for p in ps:
                if p < b:
                    ws = witness(n, b-p, owners)
                    require(ws and p not in ws, ('backward', n, b, p))
                    counts['unit shadows'] += 1
                for y, w in WHEELS:
                    d = w*p
                    if d <= b:
                        require(b % d > y, ('forbidden residue', n, b, p, y))
                        counts['remainder cases'] += 1
                    if d*y > b:
                        continue
                    k = b//d-y
                    rows = [b-d*(k+i+1) for i in range(y)]
                    ws = [witness(n, a, owners) for a in rows]
                    require(all(0 < a < d*y for a in rows), ('prefix', n, b, p, y, rows))
                    seen = set()
                    for a, witnesses in zip(rows, ws):
                        require(bool(witnesses), ('empty', n, b, p, y, a))
                        require(not (seen & witnesses.keys()), ('collision', n, b, p, y, rows, ws))
                        for q, c in witnesses.items():
                            require(q > y and d % q != 0 and q <= a-c and c < a,
                                    ('wheel witness', n, b, p, y, a, q, c))
                        seen.update(witnesses)
                    counts['localized sweeps'] += 1
                    counts['distinct shadow rows'] += y
                    if y >= 2 and first_sweep is None:
                        first_sweep = (n, b, p, y, rows, ws)
                    if y >= 2 and first_anchor_only_sweep is None and all(set(m.values()) == {0} for m in ws):
                        first_anchor_only_sweep = (n, b, p, y, rows, ws)
                    if y >= 2 and first_positive_sweep is None and all(any(c > 0 for c in m.values()) for m in ws):
                        first_positive_sweep = (n, b, p, y, rows, ws)
            for i, p in enumerate(ps):
                for r in ps[i+1:]:
                    if r < b:
                        wp, wr = witness(n, b-p, owners), witness(n, b-r, owners)
                        if wp.keys() & wr.keys() and first_sharing is None:
                            first_sharing = (n, b, p, r, wp, wr)
                    for y, w in WHEELS:
                        if w*r < b and r-p <= y:
                            a, e = b-w*p, b-w*r
                            wp, wr = witness(n, a, owners), witness(n, e, owners)
                            require(wp and wr and not wp.keys() & wr.keys(),
                                    ('contracted separation', n, b, p, r, y, wp, wr))
                            counts['contracted pairs'] += 1
                            if w*(r-p) > y and first_contraction is None:
                                first_contraction = (n,b,p,r,y,a,e,wp,wr)
    require(first_sharing == (44,9,5,7,{2:0},{2:0}), ('first sharing', first_sharing))
    require(first_contraction == (1248,23,5,7,2,13,9,{13:0},{3:0}),
            ('first contracted', first_contraction))
    require(first_sweep == (40,33,7,2,[19,5],[{3:1},{5:0}]), ('first sweep', first_sweep))
    require(first_positive_sweep == (41,34,7,2,[20,6],[{3:2},{5:1}]),
            ('first positive sweep', first_positive_sweep))
    require(first_anchor_only_sweep == (45,38,7,2,[24,10],[{3:0},{5:0}]), ('first anchor only', first_anchor_only_sweep))
    for n in (0,1,2):
        require(factor_scan(n)[0] == gcd_scan(n), ('small endpoint', n))
    # A maximal pairwise-coprime full set can violate greedy chronology.
    # At n=10 choosing value 3 (offset 7) forbids the earlier value 9 (offset 1).
    n, fake = 10, [0,3,7,9]
    require(all(gcd(n-a,n-c)==1 for i,a in enumerate(fake) for c in fake[:i]), 'fake pairwise')
    require(all(a in fake or any(gcd(n-a,n-c)>1 for c in fake) for a in range(n)), 'fake maximal')
    # Offset 1 already violates chronology.
    require(1 not in fake and all(gcd(n-1,n-c)==1 for c in fake if c<1), 'fake chronology')
    # These are actual integer endpoints, but only their specified prefixes
    # are scanned. No full-tail computation is claimed at their huge heights.
    last_n = 0
    for M in (3, 12, 54, 450, 1000):
        D = prod(i for i in range(1, M+1) if i % 3) * (3*M+1)
        n = 2*D*D
        require(n > M and n > last_n and n % 3 == 2, ('locked endpoint', M))
        last_n = n
        actual = []
        for a in range(M+1):
            blockers = [c for c in actual if gcd(n-a,n-c)>1]
            if blockers:
                require(blockers == [0], ('nonanchor mask witness', M, a, blockers))
            else:
                actual.append(a)
        expected = [0]
        a = 1
        while a <= M:
            expected.append(a)
            a *= 3
        require(actual == expected, ('smooth prefix', M, actual, expected))
        require(sum((Fraction(1,a) for a in actual[1:]), Fraction(0)) < Fraction(3,2),
                ('prefix weight', M))
        counts['actual locked prefixes'] += 1
    print('full actual endpoints: 2..', LIMIT, sep='')
    print(dict(counts))
    print('first unfiltered sharing:', first_sharing)
    print('first contracted separation:', first_contraction)
    print('first two-row sweep:', first_sweep)
    print('first all-positive-owner sweep:', first_positive_sweep)
    print('first all-anchor sweep:', first_anchor_only_sweep)
    print('independent replay PASS')


if __name__ == '__main__':
    main()
