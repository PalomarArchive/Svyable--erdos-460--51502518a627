#!/usr/bin/env python3
"""Exact bounded blocker-capacity regression for Erdős #460.

This validates finite arithmetic, not an asymptotic divergence claim or Lean theorem.
Explicit require() checks also run with Python -O.
"""
from math import gcd, isqrt
from random import Random


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def primes_to(N):
    bits = bytearray([1]) * (N + 1)
    bits[0:2] = b'\0\0'
    for p in range(2, isqrt(N) + 1):
        if bits[p]:
            bits[p*p:N+1:p] = b'\0' * len(bits[p*p:N+1:p])
    return [p for p in range(2, N + 1) if bits[p]]


def factor_budget(n, P, q):
    """Largest r>=0 with q*P**r<n, or zero if q>=n."""
    r, product = 0, q
    while product * P < n:
        product *= P
        r += 1
    return r


def incidence(n, P, q, L, U):
    require(n > U >= L >= 1 and P >= 2 and q >= 2, 'domain')
    targets = [p for p in primes_to(2 * P) if P <= p <= 2 * P and p != q]
    pairs = [(a, p) for a in range(L, U + 1)
             if (n-a) % q == 0 for p in targets if (n-a) % p == 0]
    count = (U - L) // q + 1
    budget = factor_budget(n, P, q)
    require(len(pairs) <= count * budget, 'global blocker capacity')
    for a in range(L, U + 1):
        r = sum(aa == a for aa, _ in pairs)
        require(r <= budget, 'one-offset prime factor budget')
        if r >= 2:
            require(q * P * P < n, 'high-q one-prime exclusion')
    if U - L < q and q * P * P >= n:
        require(len(pairs) <= 1, 'short-window/high-q injection')
    return pairs, budget


def greedy(n, D):
    chosen = []
    for a in range(1, D + 1):
        if gcd(a, n) == 1 and all(gcd(n-a, n-b) == 1 for b in chosen):
            chosen.append(a)
    return chosen


def controls():
    pairs, r = incidence(397, 5, 11, 12, 12)
    require(pairs == [(12, 5), (12, 7)] and r == 2, 'two-prime same-offset sharpness')
    chosen = greedy(397, 12)
    require(1 in chosen and 12 not in chosen and
            (397-1) % 11 == (397-12) % 11 == 0,
            'actual earlier owner at n=397')

    pairs, r = incidence(43, 3, 7, 1, 8)
    require(pairs == [(1, 3), (8, 5)] and r == 1,
            'strict width boundary H=q (two offsets)')
    chosen = greedy(43, 8)
    require(1 in chosen and 8 not in chosen and 7 * 3 * 3 >= 43,
            'actual chronological boundary, qP^2>=n')
    require(incidence(89, 5, 11, 12, 12)[0] == [(12, 7)],
            'positive singleton above high-q cutoff')

    # If q=p is allowed, q is counted twice and the theorem is false.
    require((12-7) % 5 == 0 and 5 * 5 >= 12,
            'countermodel to dropping blocker-target distinctness')
    # If target labels are repeated, the product-of-distinct-primes proof fails.
    require((65-10) % 5 == 0 and (65-10) % 11 == 0
            and factor_budget(65, 5, 11) == 1,
            'countermodel to repeated target prime labels')


def actual_greedy_owner_demand(n, P, L, U):
    """All eligible delayed target-prime hits choose actual earlier q owners."""
    selected = set(greedy(n, U))
    allprimes = primes_to(n)
    owners = {}
    for b in sorted(selected):
        for q in allprimes:
            if (n-b) % q == 0:
                require(q not in owners, 'unique prime owner')
                owners[q] = b
    targets = [p for p in primes_to(2*P) if P <= p <= 2*P]
    by_owner = {}
    demand = 0
    for a in range(L, U+1):
        if gcd(n, a) != 1:
            continue
        for p in targets:
            if (n-a) % p or owners.get(p, n) <= a:
                continue
            require(a not in selected, 'unacquired prime candidate cannot be accepted')
            blockers = [q for q, b in owners.items()
                        if b < a and q != p and (n-a) % q == 0]
            require(bool(blockers), 'delayed candidate has real earlier cofactor blocker')
            q = min(blockers)
            by_owner[q] = by_owner.get(q, 0) + 1
            demand += 1
    capacity = 0
    for q, b in owners.items():
        Hq = sum(1 for t in range(1, (U-b)//q + 1)
                 if L <= b+t*q <= U) if U > b else 0
        rq = factor_budget(n, P, q)
        require(by_owner.get(q, 0) <= Hq * rq,
                'actual owner capacity per chosen blocker')
        capacity += Hq*rq
    require(demand <= capacity, 'global all-prime delayed demand')
    return demand


def main():
    controls()
    rng = Random(460)
    cases = 0
    for n in range(10, 240):
        qs = primes_to(n)
        for P in (2, 3, 5, 7, 11, 17, 29):
            if P >= n:
                continue
            for q in qs[:20]:
                for _ in range(3):
                    L = rng.randrange(1, n)
                    U = min(n - 1, L + rng.randrange(0, min(30, n-L+1)))
                    incidence(n, P, q, L, U)
                    cases += 1
    demand = sum(actual_greedy_owner_demand(n, P, 1, min(n-1, 120))
                 for n in (43, 89, 97, 113, 166, 197, 239, 397)
                 for P in (2, 3, 5, 7, 11, 17, 29))
    print('PASS actual greedy demand cross-check:', demand, 'assigned delayed pairs')
    print('PASS:', cases, 'exact bounded capacity cases; actual greedy owner,')
    print('two-prime collision, H=q boundary, missing-distinctness falsifiers')


if __name__ == '__main__':
    main()
