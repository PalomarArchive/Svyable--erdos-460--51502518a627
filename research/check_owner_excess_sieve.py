#!/usr/bin/env python3
"""Exact controls for OwnerExcessSieveCore.lean (Erdos 460).

Positive / falsifier / boundary controls, exact Fractions only.
Explicit raises (no assert) so `python3 -O` cannot pass vacuously.
"""
import math
import random
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def greedy_anchored(n):
    """Anchored greedy offsets 1<=a<n: mark m=n-a, accept if coprime
    to n and to all previously accepted marks (scan a increasing =
    m decreasing)."""
    accepted_marks = []
    offsets = []
    for a in range(1, n):
        m = n - a
        if math.gcd(m, n) != 1:
            continue
        if all(math.gcd(m, x) == 1 for x in accepted_marks):
            accepted_marks.append(m)
            offsets.append(a)
    return offsets


def main():
    # Boundary / falsifier controls from PR #43 window.
    check(greedy_anchored(8)[:3] == [1, 3, 5], "n=8 window {1,3,5}")
    check(greedy_anchored(16)[:3] == [1, 3, 5], "n=16 window {1,3,5}")
    check(5 not in greedy_anchored(10), "n=10 rejects offset 5 (falsifier)")
    check(greedy_anchored(10)[:2] == [1, 3], "n=10 window {1,3}")
    check(greedy_anchored(2) == [1], "n=2 strict cutoff boundary")

    # Constant-1 transfer falsifier: owner a=29, prime p=19 (Y=13).
    excess_t1 = Fraction(1, 19) - Fraction(1, 29)
    check(excess_t1 == Fraction(10, 551) and excess_t1 > 0,
          "T=1 excess 10/551 > 0")

    rng = random.Random(460)
    for trial in range(3000):
        # Excess split + transfer, exact rationals.
        owners = []
        for _ in range(rng.randrange(0, 12)):
            light = Fraction(rng.randrange(0, 50), rng.randrange(1, 30))
            heavy = Fraction(rng.randrange(0, 50), rng.randrange(1, 30))
            allow = Fraction(rng.randrange(0, 50), rng.randrange(1, 30))
            owners.append((light, heavy, allow))
        tot = sum(l + h for l, h, _ in owners)
        allow_sum = sum(a for _, _, a in owners)
        exc = sum(max(l + h - a, Fraction(0)) for l, h, a in owners)
        heavy_sum = sum(h for _, h, _ in owners)
        light_exc = sum(max(l - a, Fraction(0)) for l, _, a in owners)
        check(tot <= allow_sum + exc, f"transfer trial {trial}")
        check(exc <= heavy_sum + light_exc, f"excess split trial {trial}")
        if all(l <= a for l, _, a in owners):
            check(exc <= heavy_sum, f"light-inside trial {trial}")

        # Light charge: m<=K primes, a<=K*p each => sum 1/p <= K^2/a.
        K = rng.randrange(1, 8)
        a = rng.randrange(1, 200)
        primes = [rng.randrange(max(2, -(-a // K)), 500)
                  for _ in range(rng.randrange(0, K + 1))]
        if all(a <= K * p for p in primes):
            check(sum(Fraction(1, p) for p in primes) <= Fraction(K * K, a),
                  f"light charge trial {trial}")
            # Product budget.
            prod = 1
            for p in primes:
                prod *= p
            check(a ** len(primes) <= K ** len(primes) * prod,
                  f"product budget trial {trial}")

        # Markov histogram, sharp boundary included separately.
        xs = [rng.randrange(0, 30) for _ in range(rng.randrange(0, 20))]
        t = rng.randrange(0, 15)
        check(sum(1 for x in xs if x > t) * (t + 1) <= sum(xs),
              f"Markov trial {trial}")

        # Fubini charge table.
        table = [[rng.randrange(0, 20) for _ in range(5)] for _ in range(4)]
        check(sum(sum(r) for r in table) ==
              sum(sum(table[i][j] for i in range(4)) for j in range(5)),
              f"Fubini trial {trial}")

        # APR dyadic group.
        M = rng.randrange(1, 32)
        blocks = [(rng.randrange(1, M + 1), rng.randrange(0, 20))
                  for _ in range(rng.randrange(0, 10))]
        c = min([j * A for j, A in blocks], default=0)
        check(len(blocks) * c <= M * sum(A for _, A in blocks),
              f"APR dyadic trial {trial}")

    # Markov sharp boundary.
    check(3 * 3 == sum([3, 3, 3]), "Markov sharp [3,3,3] t=2")
    # Product budget boundary 49=7*7, delay equality a=K*p.
    check(49 ** 2 <= 7 ** 2 * 49, "product budget boundary 49")
    check(49 > 25, "49 not in first block Y=5 (boundary falsifier)")

    # CRT cost: pairwise coprime divisors product divides n;
    # duplicates falsifier 9 does not divide 105.
    check(105 % (3 * 5 * 7) == 0, "CRT product 3*5*7 | 105")
    check(105 % 9 != 0, "duplicate CRT falsifier 9 ∤ 105")
    # Owner uniqueness: prime dividing coprime marks must be 1.
    for a in range(1, 60):
        for b in range(1, 60):
            if math.gcd(a, b) == 1:
                for p in range(2, 60):
                    check(not (a % p == 0 and b % p == 0),
                          f"owner uniqueness {p}|{a},{b}")
    # E2 reuse bound.
    for M in range(1, 80):
        for s in range(M):
            for t in range(s + 1, M + 1):
                for q in range(2, 40):
                    if (M - s) % q == 0 and (M - t) % q == 0:
                        check(q <= t - s, f"E2 reuse q={q} s={s} t={t}")

    print("PASS owner-excess-sieve controls "
          "(3000 exact trials + falsifier/boundary)")


if __name__ == "__main__":
    main()
