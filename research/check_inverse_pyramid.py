#!/usr/bin/env python3
"""Exact checker for InversePyramid.lean controls.

Positive: random pyramids satisfying layer hypotheses obey
height*eps <= T*weight + excess (exact Fractions).
Falsifier: dropping excess fails on the one-owner example;
constant-one transfer fails at Y=13 and Y=37 (#460 data, PR #43).
Boundary: apex height 0; eps=0 vacuous.
Explicit raises only: PASS must survive python3 -O.
"""
import random
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# Falsifier controls, exact rationals.
check(Fraction(1, 19) > Fraction(1, 29), "Y=13 owner 29 prime 19")
mandatory = Fraction(1105628784363, 10**12)
middle37 = Fraction(1103642102778, 10**12)
check(mandatory > middle37, "Y=37 constant-one transfer")
check(mandatory - middle37 == Fraction(1986681585, 10**12), "Y=37 gap")

# One-owner excess falsifier: weight=budget=1, charge=2, eps=2, T=1.
check(not (1 * 2 <= 1 * 1), "excess dropped must fail")
check(1 * 2 <= 1 * 1 + (2 - 1), "excess exactly pays")

# Owner location matters, same total charge.
check(1 * 3 + 0 * 5 != 1 * 5 + 0 * 3, "located charge differs")
check(3 + 5 == 5 + 3, "total charge same")

# Boundary.
check(0 * 5 <= 3 * 0 + 0, "apex")
check(7 * 0 <= 1 * 0 + 0, "eps=0 vacuous")

# Random pyramids, exact integer arithmetic mirroring the Lean defs.
rng = random.Random(460)
trials = 0
for _ in range(3000):
    T = rng.randint(0, 5)
    layers = []
    for _ in range(rng.randint(0, 8)):
        owners = []
        for _ in range(rng.randint(0, 6)):
            weight = rng.randint(0, 20)
            budget = rng.randint(0, T * weight) if T * weight else 0
            charge = rng.randint(0, 40)
            owners.append((weight, budget, charge))
        layers.append(owners)
    if not layers:
        continue
    eps = min(sum(c for _, _, c in layer) for layer in layers)
    height = len(layers)
    weight = sum(w for layer in layers for w, _, _ in layer)
    excess = sum(max(c - b, 0) for layer in layers for _, b, c in layer)
    check(height * eps <= T * weight + excess, f"pyramid bound trial {trials}")
    # Apex dichotomy: caps below the bound force weight or excess over cap.
    C, E = rng.randint(0, weight + 5), rng.randint(0, excess + 5)
    if T * C + E < height * eps:
        check(C < weight or E < excess, f"dichotomy trial {trials}")
    trials += 1

check(trials > 2000, "enough trials")
print(f"PASS inverse-pyramid checker ({trials} exact random pyramids)")
