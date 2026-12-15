#!/usr/bin/env python3
"""Exact controls for the 460 bridge-back bookkeeping (Fractions, no floats
in assertions). Positive / falsifier / boundary controls; explicit raises
so `python3 -O` cannot pass vacuously."""
from fractions import Fraction as F
import math

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# Positive: APR shape. total=log2-ish mass 0.693, charge 0.240 (expected
# (log2)^2/2), eps=0.4 => accepted >= total-charge = 0.453 >= eps.
total, charge, eps = F(693, 1000), F(240, 1000), F(2, 5)
check(charge + eps <= total, "APR hypothesis shape")
check(total - charge >= eps, "accepted >= eps conclusion")

# Falsifier: suppression below eps forces charge to cover total-eps.
acc = F(1, 100)
check(total - acc > total - eps, "suppressed => charge covers all but eps")
check(not (charge + eps <= total and acc < eps and total - acc <= charge),
      "APR + suppression + charging inconsistent")

# Blocks: J blocks at eps each vs middle bound C collide at J > C/eps.
C, e = F(3), F(1, 10)
J = int(C / e) + 1
check(J * e > C and (J - 1) * e <= C, "collision threshold sharp")

# Density != pointwise: altSeq pair average 1, hits 0 at every even index.
f = lambda n: 2 * (n % 2)
check(all(f(2*k) == 0 and f(2*k) + f(2*k+1) == 2 for k in range(500)),
      "altSeq controls")

# Owner location: same charge multiset, anchored weights differ.
w = [1, 0]
check(sum(a*b for a, b in zip(w, [3, 5])) != sum(a*b for a, b in zip(w, [5, 3])),
      "owner location matters")

# Boundary: eps = 0 APR is vacuous; one block never contradicts C >= eps.
check(F(0) <= total - charge, "eps=0 vacuous")
check(e <= C, "single block compatible with middle bound")

# Expected APR margin sanity (float only as a labelled sanity print).
print(f"expected charge (log2)^2/2 = {math.log(2)**2/2:.4f}, "
      f"margin to log2 = {math.log(2) - math.log(2)**2/2:.4f}")
print("PASS")
