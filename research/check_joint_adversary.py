#!/usr/bin/env python3
"""Exact checker for the joint lower+deep-rough adversary search (Erdos 460).

Definitions (same n throughout):
  D = floor(sqrt(n-1)), A = isqrt(D)+1 (A^2 > D, A ~ n^(1/4)),
  F = floor(log n).
  low  = sum_{2<=a<A, a greedy-selected} 1/a
         (initial offset 0; a selected iff gcd(a,n)=1 and no earlier
          selected mark shares a prime factor with n-a)
  deep = sum_{A<=a<=D, P^-(n-a) > F*a} 1/a
  J    = low + deep

Exact Fraction values are asserted against the table in
JointAdversary.md.  Float scans are used only to locate minima;
reported minimizers and gaps are re-verified exactly / with a
gap >> float error.  Every check is an explicit raise, so
`python3 -O` runs identical checks.
"""
import math
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def primes_upto(N):
    s = bytearray(b"\x01") * (N + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * len(s[i * i::i])
    return [i for i in range(N + 1) if s[i]]


PR = primes_upto(20_000_000)


def params(n):
    D = math.isqrt(n - 1)
    A = math.isqrt(D) + 1
    F = max(1, int(math.log(n)))
    return D, A, F


def joint(n, exact=False):
    """Return dict with low/deep/J (Fraction if exact else float)."""
    D, A, F = params(n)
    zero = Fraction(0) if exact else 0.0
    # Greedy selection on offsets < A only: selection there depends
    # only on earlier offsets < A, and only prime factors < A of a
    # selected mark can block a later offset < A.
    blocked = bytearray(A + 1)
    low = zero
    sel_low = []
    for a in range(1, A):
        if blocked[a] or math.gcd(a, n) > 1:
            continue
        if a >= 2:
            sel_low.append(a)
            low += Fraction(1, a) if exact else 1.0 / a
        m = n - a
        for p in PR:
            if p >= A:
                break
            if m % p == 0:
                for b in range(a + p, A, p):
                    blocked[b] = 1
    # Deep-rough via segmented kill: prime p <= F*D kills offsets
    # a >= max(A, ceil(p/F)) with a = n (mod p).
    killed = bytearray(D + 1)
    for p in PR:
        if p > F * D:
            break
        start = max(A, (p + F - 1) // F)
        a = start + ((n % p - start) % p)
        if a <= D:
            killed[a:D + 1:p] = b"\x01" * ((D - a) // p + 1)
    deep = zero
    deep_off = []
    for a in range(A, D + 1):
        if not killed[a]:
            deep_off.append(a)
            deep += Fraction(1, a) if exact else 1.0 / a
    return {"n": n, "D": D, "A": A, "F": F, "low": low, "deep": deep,
            "J": low + deep, "sel_low": sel_low, "deep_off": deep_off}


def minfac(m):
    for p in PR:
        if p * p > m:
            return m
        if m % p == 0:
            return p
    return m


def is_deep(n, F, a):
    return n - a == 1 or F * a < minfac(n - a)


# --- Positive / falsifier / boundary controls (mirror Lean examples) ---
check(is_deep(30030, 10, 17), "positive: Deep 30030 10 17")
check(not is_deep(510510, 13, 17), "falsifier: not Deep 510510 13 17")
check(510510 % 17 == 0 and (510510 - 17) % 17 == 0,
      "falsifier mechanism at 17: q | n alternative")
check(not is_deep(510510, 13, 19) and (510510 - 19) % 41 == 0
      and 41 <= 13 * 19 and 510510 % 41 != 0,
      "falsifier mechanism at 19: inactive prime 41 kills deep escape")
check(is_deep(128, 1, 7) and not is_deep(128, 2, 7),
      "boundary: Deep 128 1 7, not Deep 128 2 7")
check(not is_deep(132, 1, 11) and minfac(132 - 11) == 11,
      "boundary: F*a = P^-(n-a) is not deep (strict)")
# Deep escape under full anchor activation, and its falsifier q | n.
check(all(12 % p == 0 for p in (2, 3)) and 12 % 5 != 0
      and is_deep(12, 1, 5), "escape instance: n=12, q=5, F=1")
check(not is_deep(30, 1, 5), "escape falsifier: q | n (n=30, q=5)")
# Anchor product height: equality at the primorial.
check(math.prod([2, 3, 5, 7, 11, 13]) == 30030, "anchor product = P(13)")
# Large-killer uniqueness instance and small-killer falsifier.
# p=23 > 2Q=20 kills q=17 for n=1000 (983=... check directly), and
# no second offset in (10,20] is killed by 23:
killed_by_23 = [q for q in range(11, 21) if (1000 - q) % 23 == 0]
check(len(killed_by_23) <= 1, "large killer kills at most one in (Q,2Q]")
killed_by_3 = [q for q in range(11, 21) if (30 - q) % 3 == 0]
check(len(killed_by_3) >= 2, "falsifier: small killer 3 kills many")

# --- Exact primorial table (Fraction, rounded to 6dp) ---
# Y: (n, D, A, F, low, deep, J)
TABLE = {
    13: (30030, 173, 14, 10, 0.000000, 0.242814, 0.242814),
    17: (510510, 714, 27, 13, 0.096110, 0.303088, 0.399198),
    19: (9699690, 3114, 56, 16, 0.225037, 0.250225, 0.475261),
    23: (223092870, 14936, 123, 19, 0.350841, 0.263256, 0.614096),
    29: (6469693230, 80434, 284, 22, 0.456795, 0.286103, 0.742898),
    31: (200560490130, 447839, 670, 26, 0.551079, 0.280852, 0.831931),
}
for Y, (n, D, A, F, low, deep, J) in TABLE.items():
    check(n == math.prod([p for p in PR if p <= Y]), f"P({Y}) value")
    r = joint(n, exact=True)
    check((r["D"], r["A"], r["F"]) == (D, A, F), f"P({Y}) params")
    for key, want in (("low", low), ("deep", deep), ("J", J)):
        check(abs(float(r[key]) - want) < 5e-7,
              f"P({Y}) {key}: {float(r[key])} vs {want}")
    check(r["J"] == r["low"] + r["deep"], f"P({Y}) J decomposition")
    # Deep offsets are rough and disjoint from lower selected offsets.
    check(all(a >= A for a in r["deep_off"]), f"P({Y}) deep range")
    check(all(2 <= a < A for a in r["sel_low"]), f"P({Y}) low range")
    print(f"P({Y}) n={n} D={D} A={A} F={F} low={float(r['low']):.6f} "
          f"deep={float(r['deep']):.6f} J={float(r['J']):.6f} "
          f"deep#={len(r['deep_off'])}")

# --- Adversary families: multiples, anchor swaps, CRT local optimum ---
for Y, K, best_k in ((13, 200, 1), (17, 40, 3), (23, 20, 1)):
    P = math.prod([p for p in PR if p <= Y])
    scored = sorted((joint(k * P)["J"], k) for k in range(1, K + 1))
    check(scored[0][1] == best_k,
          f"multiples P({Y}) best k={scored[0][1]}, want {best_k}")
    print(f"multiples P({Y}) k<={K}: best k={best_k} J={scored[0][0]:.6f}")

# Anchor-set swaps at Y=17: replace one prime <=17 by a prime in
# (17,43], or add/drop; the joint winner is 690690 = P(13)*23.
base = [p for p in PR if p <= 17]
cands = {math.prod(base)}
for p in base:
    for q in PR:
        if q > 43:
            break
        if q > 17:
            cands.add(math.prod([x for x in base if x != p] + [q]))
scored = sorted((joint(n)["J"], n) for n in cands)
check(scored[0][1] == 690690,
      f"anchor swap winner {scored[0][1]}, want 690690")
r = joint(690690, exact=True)
check(abs(float(r["J"]) - 0.368226) < 5e-7, "690690 exact J")
check(abs(float(r["low"]) - 0.111455) < 5e-7
      and abs(float(r["deep"]) - 0.256770) < 5e-7, "690690 split")
print(f"anchor swaps Y=17: best n=690690 J={float(r['J']):.6f} "
      f"(primorial J=0.399198)")

# CRT coordinate-descent local optimum at Y=17: n=300300 has residues
# 0 mod p<=13, 12 mod 17.  No single-residue change (representative
# in [P/2, 3P/2)) improves J.  Exact J at the optimum:
r = joint(300300, exact=True)
check(abs(float(r["J"]) - 0.363720) < 5e-7, "300300 exact J")
ps = [p for p in PR if p <= 17]
P17 = math.prod(ps)
res0 = [300300 % p for p in ps]
check(res0 == [0, 0, 0, 0, 0, 0, 12], f"300300 residues {res0}")


def crt_rep(res):
    x, M = 0, 1
    for rr, p in zip(res, ps):
        t = ((rr - x) * pow(M, -1, p)) % p
        x += M * t
        M *= p
    return x if x >= P17 // 2 else x + P17


check(crt_rep(res0) == 300300, "CRT representative of 300300")
best_local = float(r["J"])
for i, p in enumerate(ps):
    for rr in range(p):
        if rr == res0[i]:
            continue
        res = res0.copy()
        res[i] = rr
        v = joint(crt_rep(res))["J"]
        check(v >= best_local - 1e-12,
              f"CRT local optimum beaten at prime {p} residue {rr}: {v}")
print(f"CRT local optimum Y=17: n=300300 J={best_local:.6f}, "
      "no single-residue improvement")

# --- Full window scan [30030, 60060) in pure Python (float locate,
# exact verify minimizer + second).  Larger windows are scanned by
# joint_scan.c; their minimizers/gaps are asserted exactly below. ---
# lpf up to 60060 for fast deep evaluation in the window.
LIM = 60060
lpf = list(range(LIM + 1))
for i in range(2, int(LIM ** 0.5) + 1):
    if lpf[i] == i:
        for j in range(i * i, LIM + 1, i):
            if lpf[j] == j:
                lpf[j] = i


def joint_window(n):
    D, A, F = params(n)
    blocked = bytearray(A + 1)
    low = 0.0
    for a in range(1, A):
        if blocked[a] or math.gcd(a, n) > 1:
            continue
        if a >= 2:
            low += 1.0 / a
        m = n - a
        for p in PR:
            if p >= A:
                break
            if m % p == 0:
                for b in range(a + p, A, p):
                    blocked[b] = 1
    deep = sum(1.0 / a for a in range(A, D + 1) if lpf[n - a] > F * a)
    return low, deep


scan = sorted((sum(joint_window(n)), n) for n in range(30030, 60060))
check(scan[0][1] == 30030, f"window min at {scan[0][1]}, want 30030")
check(scan[1][1] == 43890, f"window second at {scan[1][1]}, want 43890")
check(scan[1][0] - scan[0][0] > 0.01, "window gap > 0.01")
for n, want in ((30030, 0.242814), (43890, 0.253195)):
    rr = joint(n, exact=True)
    check(abs(float(rr["J"]) - want) < 5e-7, f"exact J({n})")
print(f"window [30030,60060): min J={scan[0][0]:.6f} at 30030, "
      f"second {scan[1][0]:.6f} at 43890, gap {scan[1][0]-scan[0][0]:.6f}")

# Exact verification of C-scan minimizers / tradeoff witnesses.
# (n, low, deep, J) rounded to 6dp; see JointAdversary.md.
WITNESSES = [
    (690690, 0.111455, 0.256770, 0.368226),      # min J, [510510,710510)
    (614460, None, None, 0.379739),               # second there
    (561934, 0.945500, 0.120939, 1.066439),      # min deep there
    (9743580, None, None, 0.580299),             # second, [P19,P19+50000)
    (9739748, 1.119095, 0.170218, 1.289313),     # min deep there
    (223101060, None, None, 0.775382),           # second, [P23,P23+20000)
    (223110069, 1.363513, 0.203586, 1.567099),   # min deep there
    (6469695540, None, None, 0.940894),          # second, [P29,P29+3000)
    (6469694922, 1.046857, 0.252065, 1.298922),  # min deep there
    (35742, 0.367832, 0.076591, 0.444424),       # min deep, [30030,60060)
]
for n, low, deep, J in WITNESSES:
    rr = joint(n, exact=True)
    check(abs(float(rr["J"]) - J) < 5e-7, f"witness J({n})")
    if low is not None:
        check(abs(float(rr["low"]) - low) < 5e-7, f"witness low({n})")
        check(abs(float(rr["deep"]) - deep) < 5e-7, f"witness deep({n})")
print(f"exact witnesses verified: {len(WITNESSES)}")

print("PASS check_joint_adversary")
