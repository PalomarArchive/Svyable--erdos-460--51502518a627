"""Exact finite regression checks; not a substitute for Lean certification."""
from fractions import Fraction as F
from math import factorial, gcd
from functools import lru_cache

@lru_cache(None)
def level(p):
    k = 0
    while p >= 2 ** (2 ** (k + 1)):
        k += 1
    return k

@lru_cache(None)
def least(m):
    return next(d for d in range(2, m + 1) if m % d == 0)

def harmonic(ds):
    return sum((F(1, d) for d in ds), F(0))

def units(q):
    return sum(gcd(r, q) == 1 for r in range(q))

def proper_prefix(n, include_zero, dmax):
    selected = [0] if include_zero else []
    proper = []
    for d in range(1, min(n - 1, dmax) + 1):
        if all(gcd(n - d, n - e) == 1 for e in selected):
            selected.append(d)
            if n - d > 1 and least(n - d) <= d:
                proper.append(d)
    return proper

# Positive: gcd-class packing for every divisor of many small periods.
for q in range(1, 129):
    divs = [a for a in range(1, q + 1) if q % a == 0]
    assert units(q) * harmonic(divs) <= q

# Falsifier: the divisor assumption cannot simply be dropped.
assert units(5) * harmonic([1, 2]) > 5

# Boundary and positive: exact far and near inequalities.
for n in [0, 1, 2, 3, 4, 15, 16, 17, 255, 256, 257, 512, 1024]:
    assert sum((F(1, p * 4 ** level(p)) for p in range(2, n + 1)), F(0)) <= 2
    assert sum(level(least(m)) for m in range(2, n + 1)) <= 20 * n
    k = level(n)
    if k >= 2:
        for j in range(k):
            ell = min(2 ** j, k // 2)
            y = 2 ** ell
            assert factorial(y) <= n
            tail = sum(j < level(least(m)) for m in range(2, n + 1))
            assert tail * ell <= 4 * n

# Perturbation pair: periodic shift preserves the finite prefix; +1 need not.
assert proper_prefix(60, False, 5) == proper_prefix(120, False, 5)
assert proper_prefix(60, False, 5) != proper_prefix(61, False, 5)
for b in (False, True):
    shift = 2 if b else 0
    q = 60
    assert {3 + shift, 5 + shift} <= set(proper_prefix(q + shift, b, 5 + shift))

# Heuristic null: a linear prefix bound does not imply pointwise boundedness.
for n in range(1, 129):
    spikes = [m for m in range(1, n + 1) if m & (m - 1) == 0]
    assert sum(spikes) <= 2 * n
assert max(spikes) == 128
print('PASS: positive, falsifier, boundary, perturbation pair, heuristic null')
