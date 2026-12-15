"""Literal anchored scans versus synchronous conflict updates, using exact costs."""
from fractions import Fraction
from math import gcd, isqrt


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def primes_upto(maximum):
    return [p for p in range(2, maximum + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def price(R, j):
    return (1 << j) * R * (j + 1) * (j + 2)


def cost(bits):
    return sum((Fraction(1, d) for d in range(1, bits.bit_length())
                if bits >> d & 1), Fraction())


def actual(n, stop):
    picked = []
    for d in range(stop + 1):
        if all(gcd(n - d, n - a) == 1 for a in picked):
            picked.append(d)
    return sum(1 << d for d in picked)


def inputs(n, stop, R, primes):
    # Each gap has size at most stop. Compute edges by prime residue,
    # independently of the literal pairwise gcd comparator.
    edges, late = [0] * (stop + 1), 0
    for p in primes:
        if p > stop:
            break
        previous = 0
        for d in range(n % p, stop + 1, p):
            edges[d] |= previous
            previous |= 1 << d
            if price(R, p.bit_length() - 1) <= d:
                late |= 1 << d
    return edges, late


def readout(edges, late, pins, R):
    H = len(edges).bit_length()
    depth = 1 + H * R * (H + 1) * (H + 2)
    old = 0
    for t in range(1, min(depth, len(edges)) + 1):
        live = sum(1 << d for d, conflicts in enumerate(edges) if not old & conflicts)
        new = (live & ~late) | (pins & late)
        if new == old:
            break
        old = new
    live = sum(1 << d for d, conflicts in enumerate(edges) if not old & conflicts)
    check(old == ((live & ~late) | (pins & late)), 'stabilization')
    return old, (live & late) == pins, t


def ordinary():
    ps = primes_upto(512)
    first, total, probes, peak = None, 0, 0, 0
    for n in range(1, 513):
        true = actual(n, n - 1)
        for R in (1, 2, 5):
            edges, late = inputs(n, n - 1, R, ps)
            pins = true & late
            decoded, valid, rounds = readout(edges, late, pins, R)
            peak = max(peak, rounds)
            check(valid and decoded == true, n, R)
            check(cost(pins) <= Fraction(1, R), 'budget', n, R)
            check(cost(true) == cost(decoded & ~late) + cost(pins), 'split')
            for j in range(n.bit_length() + 1):
                width = min(n, price(R, j))
                check((pins & ((1 << width) - 1)).bit_count() <= 1 << j, 'count')
            empty, ok, _ = readout(edges, late, 0, R)
            check(ok == (pins == 0), 'empty audit', n)
            if R == 1 and first is None and empty & ~true:
                extra = empty & ~true
                first = (n, (extra & -extra).bit_length() - 1)
                check(pins >> 17 & 1, 'actual late owner')
            # Exercise both 1-to-0 and 0-to-1 errors, plus an outside bit.
            for bit in {pins & -pins, (late & ~pins) & -(late & ~pins), 1 << n} - {0}:
                check(not readout(edges, late, pins ^ bit, R)[1], 'undetected', n, R)
                probes += 1
            total += 1
    check(first == (110, 79), first)
    check(price(1, 1) == 12 and not inputs(15, 14, 1, ps)[1] & (1 << 11))
    check(inputs(15, 14, 1, ps)[1] & (1 << 12), 'inclusive price threshold')
    print('full scans', total, 'invalid pins rejected', probes, 'peak rounds', peak,
          'first false positive', first)


def release(R, b, A):
    ps = primes_upto(A)
    check(b in ps and b % 3 == 2 and b >= 12 * R)
    M, r = 1, 0
    for q in ps:
        residue = b if q == 3 or q > b else 1 if q == b else 0
        r += M * ((residue - r) * pow(M, -1, q) % q)
        M *= q
    n = M + r
    check(A < M < n < 2 * M)
    true = actual(n, A)
    edges, late = inputs(n, A, R, ps)
    check(true & late & (1 << b), 'missing owner')
    decode, valid, _ = readout(edges, late, true & late, R)
    check(valid and decode == true, 'actual prefix')
    empty, valid, _ = readout(edges, late, 0, R)
    check(not valid)
    single, ok, _ = readout(edges, late, (true & late) ^ (1 << b), R)
    check(not ok)
    rows = []
    for p in ps:
        a = b + 2 * p
        if p <= b or a > A or any((n - a) % q == 0 for q in ps if q <= b):
            continue
        check(not late >> a & 1 and empty >> a & 1 and not true >> a & 1, a, p)
        check(edges[a] & true == 1 << b, 'nonunique', a)
        check(single >> a & 1, 'one-bit release')
        rows.append(a)
    check(len(rows) > 1, 'missing release')
    print('CRT release', R, b, 'through', A, 'unique rows', len(rows))


if __name__ == '__main__':
    ordinary()
    for R, b in [(1, 17), (2, 29), (4, 53)]:
        release(R, b, 2000)
