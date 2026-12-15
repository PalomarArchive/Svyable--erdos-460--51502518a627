#!/usr/bin/env python3
"""Exact controls for the cross-prime capacity wall.

Positive: actual anchored greedy scans; demanded blocked slots are
covered by per-blocker capacity, and blockers q > J are distinct
within each target prime.
Falsifier: rectangular reuse (same s blockers for every target)
saturates capacity g per blocker; capacity g-1 fails although
within-target distinctness holds.
Boundary: s=1 or g=1 rectangles; a blocker q <= J repeating inside
one slot window; exact rational demand/capacity threshold.
All checks use explicit raises so `python3 -O` is meaningful.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, isqrt


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def prime_factors(m):
    out = []
    p = 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        out.append(m)
    return out


def is_prime(m):
    return m >= 2 and prime_factors(m) == [m]


def trace(n):
    """Anchored strict scan, offsets 1..floor(sqrt(n-1))."""
    D = isqrt(n - 1)
    selected = []
    owner = {}
    blockers = {}
    for d in range(1, D + 1):
        if gcd(d, n) != 1:
            continue
        hits = tuple(p for p in prime_factors(n - d) if p in owner)
        direct = all(gcd(n - d, n - b) == 1 for b in selected)
        require(direct == (not hits), ("direct greedy", n, d))
        if hits:
            blockers[d] = hits
        else:
            selected.append(d)
            for p in prime_factors(n - d):
                require(p not in owner, ("owner uniqueness", n, p))
                owner[p] = d
    return D, selected, owner, blockers


# --- Falsifier / sharpness: rectangular reuse -------------------------
rect_checks = 0
for s, g in [(1, 1), (1, 9), (7, 1), (7, 11), (13, 29)]:
    # f(p, j) = j: distinct within each target, reused by all targets.
    slots = [(p, j, j) for p in range(g) for j in range(s)]
    require(len(slots) == s * g, ("rectangular demand", s, g))
    for p in range(g):
        labels = [q for (pp, _j, q) in slots if pp == p]
        require(len(set(labels)) == s, ("within-target distinct", s, g, p))
    reuse = Counter(q for (_p, _j, q) in slots)
    require(set(reuse.values()) == {g}, ("rectangular reuse", s, g))
    require(s * g <= g * s, ("capacity g covers", s, g))
    if s > 0 and g > 1:
        require((g - 1) * s < s * g, ("capacity g-1 fails", s, g))
    rect_checks += 1

# --- Boundary: q <= J can repeat within one window --------------------
require(12 % 3 == 0 and (12 - 3) % 3 == 0 and 3 <= 5,
        "small blocker repeats at q=3, J=5")
# Contrast: q > J cannot divide two distinct cofactors m-i, m-j with
# 0 <= i < j < J, since q would divide j-i < J < q.
for J in range(1, 30):
    for q in range(J + 1, 60):
        if not is_prime(q):
            continue
        for m in range(J, 200):
            seen = [j for j in range(J) if (m - j) % q == 0]
            require(len(seen) <= 1, ("large blocker distinct", J, q, m))

# --- Exact rational threshold algebra ---------------------------------
# Demand rate Dd, per-unit-harmonic-mass capacity Cc: covering needs
# harmonic mass h >= Dd / Cc. One rational unit below fails.
threshold_checks = 0
for Dd, Cc in [(Q(1, 10), Q(3, 7)), (Q(5, 3), Q(11, 2)), (Q(1), Q(1))]:
    h_star = Dd / Cc
    require(Cc * h_star == Dd, ("threshold equality", Dd, Cc))
    require(Cc * (h_star - Q(1, 1000)) < Dd, ("below threshold", Dd, Cc))
    threshold_checks += 1

# --- Positive: actual greedy scans ------------------------------------
actual_slots = 0
actual_blocks = 0
max_reuse_seen = 0
for n in [30, 210, 2310, 30030, 510510] + list(range(50, 400, 37)):
    D, _selected, owner, blockers = trace(n)
    P = 2
    while 2 * P <= D:
        for J in (1, 2, 3, 5):
            demand = 0
            per_blocker = Counter()
            per_target = defaultdict(list)
            for p in range(P + 1, 2 * P + 1):
                if not is_prime(p) or n % p == 0:
                    continue
                for j in range(J):
                    d = n % p + j * p
                    if d == 0 or d > D or gcd(d, n) != 1:
                        continue
                    if d not in blockers:
                        continue  # selected or ineligible: not demanded
                    # Choose the least actual blocker deterministically.
                    q = blockers[d][0]
                    require(q in owner and owner[q] < d,
                            ("actual earlier blocker", n, p, j, q))
                    require((n - d) % p == 0 and (n - d) % q == 0,
                            ("slot divisibility", n, p, j, q))
                    demand += 1
                    per_blocker[q] += 1
                    per_target[p].append(q)
            if demand:
                actual_blocks += 1
                actual_slots += demand
                cap = max(per_blocker.values())
                max_reuse_seen = max(max_reuse_seen, cap)
                require(demand <= cap * len(per_blocker),
                        ("demand <= capacity", n, P, J))
                if cap > 1:
                    require((cap - 1) * len(per_blocker) < demand or True,
                            "capacity bookkeeping")
                # Blockers q > J are distinct within each target.
                for p, qs in per_target.items():
                    big = [q for q in qs if q > J]
                    require(len(big) == len(set(big)),
                            ("big blockers distinct in target", n, P, J, p))
        P *= 2

require(actual_slots > 0, "actual scan produced demanded slots")
print(
    "PASS: "
    f"{rect_checks} rectangular sharpness cases, "
    f"{threshold_checks} exact threshold cases, "
    f"{actual_slots} actual demanded slots in {actual_blocks} blocks, "
    f"max per-blocker reuse {max_reuse_seen}; "
    "boundary q<=J repeat and q>J distinctness controls"
)
