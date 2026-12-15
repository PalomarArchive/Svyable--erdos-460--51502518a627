#!/usr/bin/env python3
"""Checker for the claim-shadow height / claim-potential ledger.

Positive controls: the exact shadow excess identity, potential identity,
pairwise disjointness, and unselected-meets-claimed, verified both for
abstract hyperedge lists and for the Erdos #460 instantiation
(E_a = prime divisors of n-a, anchor = prime divisors of n), cross-checked
against the original gcd greedy definition.

Falsifier controls (must FAIL, proving the controls have teeth):
  * the identity with the excess term omitted;
  * the naive threshold claim sum_{claimed p} 1/p < 1;
  * the claim excess-reciprocal <= H_Y at a primorial;
  * the identity for a duplicate claimed list (Nodup dropped).

Boundary controls: empty scan, empty hyperedge (n-a = 1), Y = 1,
n prime, n = 2, n = 3.

No bare asserts: every guard raises SystemExit explicitly, so the
checker is meaningful under `python3 -O` as well.
"""
import math
import os
import shutil
import subprocess
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def prime_divs(m):
    out = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return out


def scan(claimed0, edges):
    claimed = list(claimed0)
    selected, unselected = [], []
    for E in edges:
        if all(p not in claimed for p in E):
            selected.append(E)
            claimed.extend(E)
        else:
            unselected.append(E)
    return selected, unselected, claimed


def height(C, E):
    return sum(1 for p in E if p in C)


def occ(p, edges):
    return sum(1 for E in edges if p in E)


def identity_lhs_rhs(claimed0, edges):
    sel, uns, C = scan(claimed0, edges)
    excess = sum(height(C, E) - 1 for E in uns)
    lhs = excess + sum(len(E) for E in sel) + len(uns)
    rhs = sum(occ(p, edges) for p in C)
    return lhs, rhs, sel, uns, C, excess


def verify_abstract(claimed0, edges, label):
    lhs, rhs, sel, uns, C, excess = identity_lhs_rhs(claimed0, edges)
    check(lhs == rhs, f"{label}: shadow excess identity {lhs} != {rhs}")
    # pairwise disjoint selected, disjoint from initial claimed
    seen = list(claimed0)
    for E in sel:
        check(all(p not in seen for p in E),
              f"{label}: selected hyperedge not disjoint from prior claims")
        seen.extend(E)
    check(sorted(seen) == sorted(C), f"{label}: claimed ledger mismatch")
    for E in uns:
        check(height(C, E) >= 1,
              f"{label}: unselected hyperedge misses final claimed set")
    # potential identity, exact rational weights w(p) = 1/p and w(p) = 1
    for w in (lambda p: Fraction(1, p), lambda p: Fraction(1)):
        final_pot = sum((w(p) for p in C), Fraction(0))
        incr = sum((w(p) for p in claimed0), Fraction(0)) + sum(
            (sum((w(p) for p in E), Fraction(0)) for E in sel), Fraction(0))
        check(final_pot == incr, f"{label}: potential identity failed")
    return sel, uns, C, excess


def greedy_offsets_gcd(n, Y):
    """Original anchored greedy definition, for cross-checking."""
    chosen = [0]
    out = []
    for a in range(1, Y + 1):
        if all(gcd(n - a, n - b) == 1 for b in chosen):
            chosen.append(a)
            out.append(a)
    return out


def run_460(n, Y):
    edges = [prime_divs(n - a) for a in range(1, Y + 1)]
    claimed0 = prime_divs(n)
    sel, uns, C, excess = verify_abstract(claimed0, edges, f"n={n},Y={Y}")
    gcd_sel = greedy_offsets_gcd(n, Y)
    # selected hyperedges in scan order must match gcd-greedy offsets:
    # replay scan tracking offsets directly.
    claimed = set(claimed0)
    scan_sel = []
    for a in range(1, Y + 1):
        E = prime_divs(n - a)
        if claimed.isdisjoint(E):
            scan_sel.append(a)
            claimed.update(E)
    check(scan_sel == gcd_sel,
          f"n={n},Y={Y}: hypergraph scan {scan_sel} != gcd greedy {gcd_sel}")
    check(len(sel) == len(gcd_sel), f"n={n},Y={Y}: selected count")
    S = sum((Fraction(1, a) for a in gcd_sel), Fraction(0))
    phi = sum(-math.log(1 - 1 / p) for p in C)
    recip = sum((Fraction(1, p) for p in C), Fraction(0))
    height_by_a = {a: height(C, prime_divs(n - a)) for a in range(1, Y + 1)}
    exc_recip = sum((Fraction(height_by_a[a] - 1, a)
                     for a in range(1, Y + 1) if a not in set(gcd_sel)),
                    Fraction(0))
    H_Y = sum((Fraction(1, a) for a in range(1, Y + 1)), Fraction(0))
    return {
        "n": n, "Y": Y, "sel": len(gcd_sel), "uns": Y - len(gcd_sel),
        "claimed": len(C), "excess": excess, "S": S, "Phi": phi,
        "density": math.exp(-phi), "recip": recip,
        "exc_recip": exc_recip, "H_Y": H_Y,
    }


def main():
    # ---- boundary controls (abstract) ----
    verify_abstract([], [], "empty scan")
    verify_abstract([2], [[]], "empty hyperedge, anchor claimed")
    verify_abstract([], [[], []], "two empty hyperedges")
    verify_abstract([2, 3], [[5], [2, 7], [7, 11], [13]], "toy scan")

    # ---- positive controls: #460 instantiation ----
    rows = []
    for n, Y in [(2, 1), (3, 2), (30, 29), (100, 99), (101, 100),
                 (100, 1), (30030, 2000), (30030, 10000), (510510, 5000)]:
        rows.append(run_460(n, Y))
    for r in rows:
        print(f"n={r['n']} Y={r['Y']} sel={r['sel']} uns={r['uns']} "
              f"claimed={r['claimed']} excess={r['excess']} "
              f"S={float(r['S']):.6f} Phi={r['Phi']:.6f} "
              f"exp(-Phi)={r['density']:.6f} recip={float(r['recip']):.6f} "
              f"exc_recip={float(r['exc_recip']):.6f} "
              f"H_Y={float(r['H_Y']):.6f}")

    # a = 1 is always selected (gcd(n-1, n) = 1): boundary sanity
    check(greedy_offsets_gcd(100, 1) == [1], "a=1 must be selected")

    # ---- falsifier controls ----
    # 1. Identity without excess must fail (n=30 has excess 12 > 0).
    edges30 = [prime_divs(30 - a) for a in range(1, 30)]
    lhs, rhs, sel, uns, C, excess = identity_lhs_rhs(prime_divs(30), edges30)
    check(excess > 0, "falsifier setup: n=30 excess should be positive")
    check(lhs - excess != rhs,
          "falsifier 1 failed: identity without excess unexpectedly holds")
    print(f"falsifier 1 ok: omitting excess breaks identity at n=30 "
          f"({lhs - excess} != {rhs}, excess={excess})")

    # 2. Naive threshold sum_{claimed} 1/p < 1 must fail at primorial.
    r = [x for x in rows if x["n"] == 30030 and x["Y"] == 10000][0]
    check(r["recip"] > 1,
          "falsifier 2 failed: claimed reciprocal sum unexpectedly < 1")
    print(f"falsifier 2 ok: sum_{{claimed p}} 1/p = {float(r['recip']):.6f} > 1 "
          f"at n=30030, Y=10000 (threshold-1 route dead)")

    # 3. Excess-reciprocal <= H_Y must fail at primorial 510510.
    r = [x for x in rows if x["n"] == 510510][0]
    check(r["exc_recip"] > r["H_Y"],
          "falsifier 3 failed: exc_recip unexpectedly <= H_Y")
    print(f"falsifier 3 ok: exc_recip={float(r['exc_recip']):.6f} > "
          f"H_Y={float(r['H_Y']):.6f} at n=510510, Y=5000 "
          f"(excess is not o(H_Y) at primorial scale)")

    # 4. Duplicate hyperedge (Nodup dropped) must break the identity.
    lhs, rhs, *_ = identity_lhs_rhs([2, 2], [[2]])
    check(lhs != rhs,
          "falsifier 4 failed: duplicate claimed list identity holds")
    print(f"falsifier 4 ok: duplicate claimed list [2,2] gives {lhs} != {rhs} "
          f"(Nodup hypothesis is load-bearing)")

    # ---- optional Lean audit ----
    if "--lean" in sys.argv:
        here = Path(__file__).resolve().parent
        lean = os.environ.get("LEAN_BIN") or shutil.which("lean") or str(
            Path.home() / ".elan" / "bin" / "lean")
        check(Path(lean).exists() or shutil.which(lean),
              f"lean binary not found: {lean}")
        proc = subprocess.run(
            [lean, "-DwarningAsError=true", str(here / "ShadowClaim.lean")],
            capture_output=True, text=True)
        print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
        check(proc.returncode == 0,
              f"lean exited {proc.returncode}")
        check("sorryAx" not in proc.stdout, "sorryAx present in axioms")
        for thm in ["shadow_excess_identity", "potential_identity",
                    "selected_pairwise_disjoint",
                    "unselected_meets_claimed", "unselected_le_occ_sum"]:
            check(f"ShadowClaim.{thm}" in proc.stdout,
                  f"missing #print axioms for {thm}")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for line in proc.stdout.splitlines():
            if "depends on axioms:" in line:
                inside = line.split("[", 1)[1].split("]", 1)[0]
                axioms = {a.strip() for a in inside.split(",") if a.strip()}
                check(axioms <= allowed,
                      f"non-standard axioms in line: {line}")
        src = (here / "ShadowClaim.lean").read_text()
        for bad in ["sorry", "admit", "native_decide"]:
            check(bad not in src, f"forbidden token in Lean source: {bad}")
        print("lean audit ok: exit 0, -DwarningAsError, standard axioms only")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
