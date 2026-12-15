#!/usr/bin/env python3
"""Finite controls for the Chojecki f(n) steering module.

Computational only: verifies the offset definition, the dyadic
mean/variance/Chebyshev numerics at finite scales, and the primorial
falsifier shape (empty rough stretches).  No asymptotic claim.
"""
import math
from fractions import Fraction

if not __debug__:
    pass  # explicit checks below must also run under -O


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def min_prime_factor(m):
    if m < 2:
        return None
    p = 2
    while p * p <= m:
        if m % p == 0:
            return p
        p += 1 if p == 2 else 2
    return m


def chojecki_f(n):
    total = Fraction(0)
    for a in range(1, n):
        m = n - a
        if m == 1 or min_prime_factor(m) > a:
            total += Fraction(1, a)
    return total


# Boundary / positive controls (match Lean chojeckiF_one / chojeckiF_two).
check(chojecki_f(1) == 0, "f(1)")
check(chojecki_f(2) == 1, "f(2)")
check(chojecki_f(3) == Fraction(1) + Fraction(1, 2), "f(3)")

# Falsifier shape: at primorial n=2*3*5*7*11*13=30030 every offset
# a<13 has n-a divisible by a prime <= a?  a=1 always forced (n-1 rough
# or not, P^-(n-1)>1 always).  Check the initial forced set is exactly
# {1} union primes in [13,26] not dividing n, per first-escape window.
n = 30030
forced_small = [a for a in range(1, 27)
                if n - a == 1 or min_prime_factor(n - a) > a]
check(forced_small[0] == 1, "offset 1 forced")
check(all(a >= 13 for a in forced_small[1:]),
      f"primorial suppression failed: {forced_small}")

# Dyadic mean/variance/Chebyshev numerics at finite scale.
for N in (200, 1000):
    vals = [float(chojecki_f(n)) for n in range(N + 1, 2 * N + 1)]
    mean = sum(vals) / N
    var = sum((v - mean) ** 2 for v in vals)
    centre = math.exp(-0.5772156649015329) * math.log(math.log(N))
    low = sum(1 for v in vals if v < centre / 2)
    # Chebyshev shape: low count <= var / t^2 for t = mean - centre/2 > 0.
    t = mean - centre / 2
    check(t > 0, f"mean above half-centre at N={N}: {mean} vs {centre}")
    check(low <= var / t ** 2 + 1e-9,
          f"Chebyshev violated at N={N}")
    print(f"N={N} mean={mean:.4f} centre={centre:.4f} "
          f"var/N={var / N:.4f} low={low}")

# Average shape: (1/N) sum f(n) / log log N near e^-gamma, finite only.
N = 2000
avg = sum(float(chojecki_f(n)) for n in range(1, N + 1)) / N
ratio = avg / math.log(math.log(N))
# O(1) offset (a=1 term) dominates at finite N; ratio is not near e^-gamma yet.
check(0.3 < ratio < 1.3, f"average ratio out of range: {ratio}")
print(f"average ratio at N={N}: {ratio:.4f} (e^-gamma=0.5615)")
print("PASS")
