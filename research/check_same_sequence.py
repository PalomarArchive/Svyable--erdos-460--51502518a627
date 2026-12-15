#!/usr/bin/env python3
"""Exact controls for SameSequenceConcentration.lean (Erdos 460).

Positive: joint decomposition lower+deep <= W at the same n, same greedy A,
both conventions, primorials and general n; deep marks forced into A;
owner gap; deep-owner residue form; primorial joint floor 1+1/q.
Falsifier: F=0 deep-rough does not imply rough (hypothesis sharp);
separate-sequence parts each large somewhere, sum 0 arbitrarily far out;
escape floor 1/q decreasing to 0 (not divergence).
Boundary: offset exactly L (deep side) and L-1 (lower side); Fa = p exactly
(not deep); m=1 deep; deep composite with (Fa)^2 < n and none above sqrt(n)/F;
q = L (escape not in lower part).
Exact Fractions throughout. No bare asserts: survives python3 -O.
"""
from fractions import Fraction
import math
import random


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def primes_upto(N):
    if N < 2:
        return []
    s = [True] * (N + 1)
    s[0] = s[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(100000)


def prime_factors(m):
    out = []
    x = m
    for p in PRIMES:
        if p * p > x:
            break
        if x % p == 0:
            out.append(p)
            while x % p == 0:
                x //= p
    if x > 1:
        out.append(x)
    return out


def lpf(m):
    if m == 1:
        return None  # infinity
    return prime_factors(m)[0]


def is_prime(m):
    return m >= 2 and prime_factors(m) == [m]


def rough(m, a):
    return m == 1 or lpf(m) > a


def deep(F, m, a):
    return m == 1 or lpf(m) > F * a


def greedy_offsets(n, include_zero):
    used = set(prime_factors(n)) if include_zero else set()
    sel = []
    for a in range(1, n):
        m = n - a
        facs = prime_factors(m) if m > 1 else []
        if any(p in used for p in facs):
            continue
        sel.append(a)
        used.update(facs)
    return sel


def parts(n, sel, L, F, D):
    W = sum(Fraction(1, a) for a in sel)
    lower = sum(Fraction(1, a) for a in sel if a < L)
    deep_offsets = [a for a in range(L, D + 1) if a < n and deep(F, n - a, a)]
    deep_w = sum(Fraction(1, a) for a in deep_offsets)
    return W, lower, deep_w, deep_offsets


def main():
    # ---- positive: joint decomposition, same n / same A, both conventions
    primorials = [30, 210, 2310, 30030]
    rng = random.Random(460)
    cases = primorials + [rng.randrange(50, 3000) for _ in range(60)]
    table = []
    for n in cases:
        L = max(2, round(n ** 0.25))
        D = int(n ** 0.5)
        F = max(1, int(math.log(n)))
        for include_zero in (True, False):
            sel = greedy_offsets(n, include_zero)
            sel_set = set(sel)
            W, lower, deep_w, deep_offsets = parts(n, sel, L, F, D)
            check(lower + deep_w <= W, f"joint<=W n={n} zero={include_zero}")
            check(all(a in sel_set for a in deep_offsets),
                  f"deep forced n={n} zero={include_zero}")
            check(all(a >= L for a in deep_offsets), "deep offset >= L")
            check(lower >= 0 and deep_w >= 0, "nonneg parts")
            # same-witness boundedness: W<=C implies both <=C (take C=W)
            check(lower <= W and deep_w <= W, "same-witness bounded")
            # owner injectivity + gap
            owners = {}
            for a in sel:
                m = n - a
                if m > 1:
                    p = lpf(m)
                    check(p not in owners, f"owner injective n={n}")
                    owners[p] = a
            lower_proper_owners = [lpf(n - a) for a in sel
                                   if a < L and n - a > 1 and lpf(n - a) <= a]
            deep_owners = [lpf(n - a) for a in deep_offsets if n - a > 1]
            for p in lower_proper_owners:
                check(p < L, "lower proper owner < L")
            for a in deep_offsets:
                if n - a > 1:
                    check(lpf(n - a) > F * a >= L, "deep owner gap")
            check(not (set(lower_proper_owners) & set(deep_owners)),
                  "owner budgets disjoint")
            # deep-owner residue form + composite square bound
            for a in deep_offsets:
                m = n - a
                if m > 1:
                    p = lpf(m)
                    check(F * a < p, "Fa<p")
                    check(n % p == a, f"a=n%p n={n} a={a} p={p}")
                    check(m == p * (n // p), "m=p*(n/p)")
                    cof = m // p
                    if cof > 1:
                        check(all(q >= p for q in prime_factors(cof)),
                              "cofactor factors >= p")
                    if not is_prime(m):
                        check((F * a) ** 2 < n, "deep composite (Fa)^2<n")
            # hole witness: non-deep m>1 in [L,D] has prime factor <= F*a
            for a in range(L, D + 1):
                if a < n and n - a > 1 and not deep(F, n - a, a):
                    check(lpf(n - a) <= F * a, "hole witness")
                    p = lpf(n - a)
                    check(a % p == n % p, "hole location a=n mod p")
        if n in primorials:
            sel = greedy_offsets(n, True)
            W, lower, deep_w, _ = parts(n, sel, L, F, D)
            table.append((n, L, F, D, float(W), float(lower), float(deep_w),
                          float(W - lower - deep_w)))

    # ---- primorial joint floor 1 + 1/q (q = next prime, q < L)
    for n, q in [(30, 7), (210, 11), (2310, 13), (30030, 17)]:
        check(all(n % p == 0 for p in PRIMES if p < q), "primorial div")
        check(n % q != 0 and is_prime(q), "next prime")
        L = q + 10
        F, D = 3, int(n ** 0.5)
        for include_zero in (True, False):
            sel = greedy_offsets(n, include_zero)
            check(1 in sel and q in sel, "offsets 1,q forced")
            W, lower, deep_w, _ = parts(n, sel, L, F, D)
            check(Fraction(1) + Fraction(1, q) <= lower + deep_w,
                  f"joint floor n={n}")
            # killed initial segment: 2<=a<q not rough
            check(all(not rough(n - a, a) for a in range(2, q)),
                  "kill segment")
            check(rough(n - q, q), "escape rough")

    # ---- falsifiers
    # F=0: deep does not imply rough (m=4, a=3: lpf=2<=3 not rough, 2>0 deep)
    check(deep(0, 4, 3) and not rough(4, 3), "F>=1 sharp")
    # separate sequences do not combine (mod-3 abstract counterexample)
    f = lambda n: n if n % 3 == 0 else 0
    g = lambda n: n if n % 3 == 1 else 0
    for K in range(0, 200):
        check(f(3 * K) >= K and g(3 * K + 1) >= K, "each large somewhere")
        check(f(3 * K + 2) + g(3 * K + 2) == 0, "sum 0 arbitrarily far")
    # escape floor tends to 0, not divergence
    floors = [Fraction(1, q) for q in primes_upto(200) if q > 2]
    check(all(floors[i] > floors[i + 1] for i in range(len(floors) - 1)),
          "1/q decreasing")
    check(floors[-1] < Fraction(1, 100), "1/q small")

    # ---- boundary
    # Fa = p exactly is not deep: m=25, a=5, F=1, p=5
    check(not deep(1, 25, 5) and deep(1, 25, 4), "Fa=p boundary")
    # m=1 is deep and rough at any strength
    check(deep(100, 1, 7) and rough(1, 7), "m=1 deep")
    # deep composite example: n=27, a=2, m=25, F=2, p=5>4, n%p=2=a
    check(deep(2, 25, 2) and not is_prime(25) and 27 % 5 == 2
          and (2 * 2) ** 2 < 27, "deep composite example")
    # offset exactly L belongs to deep side, L-1 to lower side
    n, L, F, D = 30030, 27, 10, 173
    sel = greedy_offsets(n, True)
    _, lower, deep_w, deep_offsets = parts(n, sel, L, F, D)
    check(all(a >= L for a in deep_offsets), "a=L deep side")
    lower_offsets = [a for a in sel if a < L]
    check(all(a <= L - 1 for a in lower_offsets), "a=L-1 lower side")
    check(not (set(lower_offsets) & set(deep_offsets)), "parts disjoint")
    # q = L: escape offset is not in the lower part (strict q<L needed)
    check(17 not in [a for a in sel if a < 17], "q=L not lower")
    check(17 in [a for a in sel if a < 18], "q<L lower")

    print("primorial table (n, L=n^1/4, F=floor log n, D=floor sqrt n, "
          "W, lower, deep, remainder):")
    for row in table:
        print("  n=%d L=%d F=%d D=%d W=%.4f lower=%.4f deep=%.4f rem=%.4f"
              % row)
    print("PASS same-sequence concentration controls "
          f"({len(cases)} cases x2 conventions, exact Fractions)")


if __name__ == "__main__":
    main()
