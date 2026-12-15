"""Exact finite controls for DeepFactorGeometry.lean (no analytic inference)."""
from fractions import Fraction
from math import gcd, isqrt, log


def require(p, context):
    if not p:
        raise AssertionError(context)


def factors(m):
    """Prime factors with multiplicity. Unit has no factors."""
    assert m > 0
    ans = []
    d = 2
    while d * d <= m:
        while m % d == 0:
            ans.append(d)
            m //= d
        d += 1
    if m > 1:
        ans.append(m)
    return ans


def deep(n, F, a):
    require(0 < a < n, ('strict', n, a))
    m = n - a
    return m == 1 or (factors(m)[0] > F * a)


def scan(n, anchored):
    """Distinct anchored/unanchored strict scans; never change conventions."""
    owned = set(factors(n)) if anchored else set()
    ans = set()
    for a in range(1, n):
        fac = set(factors(n - a))
        if fac.isdisjoint(owned):
            ans.add(a)
            owned.update(fac)
    return ans


def scan_slow(n, anchored):
    old = [n] if anchored else []
    ans = set()
    for a in range(1, n):
        m = n - a
        if all(gcd(m, t) == 1 for t in old):
            ans.add(a)
            old.append(m)
    return ans


def harmonic(A):
    return sum((Fraction(1, a) for a in A), Fraction())


def geometry():
    checks = 0
    for n in list(range(2, 360)) + [420, 630, 2310, 30030]:
        D = isqrt(n - 1)
        for F in {1, 2, 3, max(1, int(log(n))), 7}:
            pair_rows = []
            pair_budget = []
            candidates = set(range(1, D + 1)) | {n - 1}
            if n <= 140:
                candidates.update(range(1, n))
            for a in candidates:
                m = n - a
                if not deep(n, F, a):
                    continue
                ps = factors(m)
                b = F * a + 1
                require(b ** len(ps) < n, ('capacity', n, a, F, ps))
                if n <= b * b:
                    require(len(ps) <= 1, ('prime-root', n, a, F, ps))
                if n <= b ** 3:
                    require(len(ps) <= 2, ('semiprime-root', n, a, F, ps))
                # If the actual deep mark has two prime factors, its two
                # residues are tied to the SAME n and the SAME offset.
                if n <= b ** 3 and len(ps) == 2:
                    p, q = ps
                    require(p <= q and a + p*q == n and
                            F*a < p and F*a < q,
                            ('pair-row', n, a, F, p, q))
                    require(all(n % r == a for r in ps),
                            ('semiprime-residues', n, a, F, ps))
                    pair_rows.append((a, frozenset(ps)))
                    pair_budget.append((a, p, q))
                for p in ps:
                    require(b <= p and n % p == a, ('residue', n, a, F, p))
                # Includes b=0: the anchor does not cause a collision.
                if n <= 140 or a <= D:
                    for earlier in range(a):
                        require(gcd(n-a, n-earlier) == 1,
                                ('causal', n, a, earlier, F))
                checks += 1
            # The certified pair-row theorem says that at the same n,
            # different offsets cannot use the same prime factor.
            for i, (a, fac) in enumerate(pair_rows):
                for b, factors_b in pair_rows[i+1:]:
                    require(fac.isdisjoint(factors_b),
                            ('no-prime-reuse', n, F, a, b, fac, factors_b))
            # The finite Rat theorem has this EXACT direction:
            #   F * prime reciprocal mass <= 2 * owner reciprocal cost.
            mass = sum((Fraction(1, p)+Fraction(1, q)
                        for a, p, q in pair_budget), Fraction())
            cost = sum((Fraction(1, a) for a, p, q in pair_budget), Fraction())
            require(F * mass <= 2 * cost,
                    ('semiprime-tariff', n, F, mass, cost))
    require(checks > 100, ('not exercised', checks))
    return checks


def two_conventions_and_bands():
    count = 0
    inputs = list(range(2, 170)) + [210, 2310, 30030]
    for n in inputs:
        D = isqrt(n-1)
        scans = {True: scan(n, True), False: scan(n, False)}
        if n <= 120:
            for anchored in (True, False):
                require(scans[anchored] == scan_slow(n, anchored),
                        ('scan', n, anchored))
        for F in (1, 2, max(1, int(log(n)))):
            deep_strict = {a for a in range(1, D+1) if deep(n, F, a)}
            for anchored, selected in scans.items():
                require(deep_strict.issubset(selected),
                        ('forced', n, F, anchored, deep_strict-selected))
                for Y, L in ((0, 1), (1, 3), (2, 7), (7, 14), (11, 30)):
                    if L <= Y:
                        continue
                    mid = {a for a in selected if Y < a <= D}
                    low = {a for a in mid if a < L}
                    upper = {a for a in mid if L <= a}
                    upper_deep = {a for a in range(L, D+1) if deep(n, F, a)}
                    fringe = upper - upper_deep
                    require(upper_deep.issubset(upper),
                            ('slice-forced', n, F, anchored))
                    require(harmonic(mid) == harmonic(low) +
                            harmonic(upper_deep) + harmonic(fringe),
                            ('same-sequence-split', n, F, anchored, Y, L))
                    count += 1
        require((n - 1) in scans[True] and (n - 1) in scans[False],
                ('unit', n))
    return count


def boundary_and_falsifier():
    # Unconditional "deep implies prime" is false without the root cutoff.
    require(deep(50, 2, 1) and factors(49) == [7, 7],
            ('falsifier', 50, 1, 2))
    require((2*1 + 1)**2 < 50, 'falsifier threshold is genuinely absent')
    # Do not invert the weighted inequality: the smallest explicit
    # deep semiprime row has F*primeMass < 2*ownerCost.
    require(2 * (Fraction(1, 7)+Fraction(1, 7)) < 2 * Fraction(1, 1),
            ('tariff-reversed', 50, 1, 2))
    # The cubic-root bound is sharp. Without its hypothesis, m=8
    # has three repeated prime factors, even though every factor is deep.
    require(deep(9, 1, 1) and factors(8) == [2, 2, 2]
            and (1*1+1)**3 < 9, ('triple-falsifier', 9, 1, 1))
    # Exact equality at the cubic boundary is included.
    require((1*1+1)**3 == 8 and deep(8, 1, 1)
            and factors(7) == [7], ('cube-equality', 8, 1, 1))
    # Exact equality at the square boundary is included, not omitted.
    require((1*2 + 1)**2 == 9 and deep(9, 1, 2) and factors(7) == [7],
            ('root-equality', 9, 2, 1))
    # The minimum-factor inequality is strict: equality is a rejected test.
    require(not deep(8, 7, 1) and deep(8, 6, 1),
            ('factor-equality', 8, 1))
    require(deep(2, 100, 1) and factors(1) == [], 'unit convention')
    require(2 in scan(4, False) and 2 not in scan(4, True),
            'anchored/unanchored must never be conflated')
    # Strict domain: neither anchor a=0 nor excluded endpoint a=n is charged.
    require(0 not in scan(4, True) and 4 not in scan(4, True)
            and 0 not in scan(4, False) and 4 not in scan(4, False),
            'strict endpoint convention')
    # Primorial prefix controls: both scans run independently.
    for n, Y in ((30, 5), (210, 7), (2310, 11), (30030, 13)):
        anchored = scan(n, True)
        require(1 in anchored and all(a not in anchored for a in range(2, Y+1)),
                ('primorial-kill', n, Y))
    return True


def main():
    c = geometry()
    b = two_conventions_and_bands()
    boundary_and_falsifier()
    print(f'PASS exact deep-factor geometry: {c} cases')
    print(f'PASS anchored/unanchored same-sequence fractions: {b} cases')
    print('PASS positive, 2/3-factor falsifiers, cube/square equality, unit and strict boundaries')


if __name__ == '__main__':
    main()
