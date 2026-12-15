#!/usr/bin/env python3
"""Independent audit for MixedSignBracket.lean (REDUCTION).

Re-derives, from scratch with exact Fractions, the bracket bound
    s * (class sum) - (total sum) <= (s - 1 - r) * x r
for antitone nonnegative x, its sharpness, the non-antitone falsifier,
and the odd-bracket form with the model weights w_d = a_d / d,
a_d = prod_{q <= d} (1 - 1/q), including the identification
    {odd d > D0 : d = p (mod s)} = {odd d > D0 : d = T0 (mod 2s)}
for odd s, p and T0 the first class element.  Guards are explicit
raises so the checks survive `python3 -O`.
"""
from fractions import Fraction
import random


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def bracket(x, s, r, J):
    cls = sum(x[j] for j in range(J) if j % s == r)
    tot = sum(x[j] for j in range(J))
    return s * cls - tot, (s - 1 - r) * x[r]


def main():
    rng = random.Random(460)
    trials = 0
    # Positive control: random antitone nonnegative x, all s, r, J.
    for _ in range(3000):
        n = rng.randint(1, 40)
        vals = sorted((Fraction(rng.randint(0, 100), rng.randint(1, 9))
                       for _ in range(n)), reverse=True)
        x = vals + [Fraction(0)] * 60
        s = rng.randint(1, 12)
        r = rng.randrange(s)
        J = rng.randint(0, n)
        lhs, rhs = bracket(x, s, r, J)
        check(lhs <= rhs, f"bracket violated s={s} r={r} J={J}: {lhs} > {rhs}")
        trials += 1
    # Boundary controls: s = 1 (bound 0, equality), r = s - 1 (bound 0),
    # J = 0 and J <= r (empty class), constant x (mean-zero exactly
    # when s | J).
    for s in range(1, 10):
        x = [Fraction(3)] * 100
        lhs, rhs = bracket(x, s, 0, 7 * s)
        check(lhs == 0, f"constant x, s|J: lhs={lhs}")
        lhs, rhs = bracket(x, s, s - 1, 37)
        check(lhs <= 0 == rhs, f"r=s-1: lhs={lhs}")
        lhs, rhs = bracket(x, s, s - 1, 0)
        check(lhs == 0, f"J=0: lhs={lhs}")
    # Sharpness control: x = 1 on j <= r, 0 after, J = r + 1: equality.
    for s in range(1, 15):
        for r in range(s):
            x = [Fraction(1) if j <= r else Fraction(0) for j in range(30)]
            lhs, rhs = bracket(x, s, r, r + 1)
            check(lhs == rhs == s - 1 - r,
                  f"sharpness s={s} r={r}: {lhs} vs {rhs}")
    # Falsifier control: non-antitone x violates the bound.
    x = [Fraction(0), Fraction(10)] + [Fraction(0)] * 5
    lhs, rhs = bracket(x, 2, 1, 2)
    check(lhs == 10 and rhs == 0 and lhs > rhs,
          f"falsifier: lhs={lhs} rhs={rhs}")
    # Odd bracket with model weights + class identification.
    def primes_upto(n):
        sieve = [True] * (n + 1)
        out = []
        for i in range(2, n + 1):
            if sieve[i]:
                out.append(i)
                for j in range(i * i, n + 1, i):
                    sieve[j] = False
        return out

    Dmax = 5000
    primes = primes_upto(Dmax)
    a = [Fraction(1)] * (Dmax + 1)
    cur = Fraction(1)
    pi = 0
    for d in range(1, Dmax + 1):
        while pi < len(primes) and primes[pi] == d:
            cur *= Fraction(d - 1, d)
            pi += 1
        a[d] = cur
    w = [Fraction(0)] + [a[d] / d for d in range(1, Dmax + 1)]
    check(all(w[d] >= w[d + 1] for d in range(1, Dmax)), "w antitone")
    odd_trials = 0
    worst_ratio = Fraction(0)
    for D0 in (101, 1001, 4001):
        for D in (D0 + 2, D0 + 100, Dmax):
            odds = [d for d in range(D0 + 1, D + 1) if d % 2 == 1]
            tot = sum(w[d] for d in odds)
            for s in (1, 3, 5, 15, 21, 105):
                for p in (3, 5, 7, 11, 13, 43):
                    cls_p = [d for d in odds if (d - p) % s == 0]
                    if not cls_p:
                        continue
                    T0 = cls_p[0]
                    # first class element is within the first s odds
                    r = (T0 - D0 - 2) // 2
                    check(0 <= r < s, f"r range: r={r} s={s}")
                    cls_2s = [d for d in odds if (d - T0) % (2 * s) == 0]
                    check(cls_p == cls_2s,
                          f"class identification D0={D0} s={s} p={p}")
                    B = sum(w[d] for d in cls_p) - tot / s
                    check(B <= (1 - Fraction(1, s)) * w[T0],
                          f"odd bracket D0={D0} D={D} s={s} p={p}")
                    check(B <= w[D0 + 1], f"note bound B_s <= w_(D0+1)")
                    if w[T0] > 0:
                        worst_ratio = max(worst_ratio, B / w[T0])
                    odd_trials += 1
    print(f"OK bracket trials={trials} odd_trials={odd_trials} "
          f"worst B/w_T0={float(worst_ratio):.6f} (bound < 1)")


if __name__ == "__main__":
    main()
