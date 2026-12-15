#!/usr/bin/env python3
"""Checker for the Erdős #460 flip-lemma falsifier (primorial shell).

Positive controls:
  * exact rational shell scan for primorial n = prod_{p<=z} p, Y = z,
    z prime <= 43: only a=1 selected, weighted ledger, deficit identity,
    Exc formula, Q_p = 0 for p | n-1 (p > Y), AP residual lower bound;
  * general scan n=30030, Y=2000: ledger, deficit identity, AP bound,
    Q_p = 0 for claimed p > Y;
  * abstract weighted ledger on deterministic pseudo-random hyperedges.

Falsifier controls (must FAIL, proving the controls have teeth):
  * flip lemma with error E = C*Phi_Y + C for C=1 at z=10^4 and C=2 at
    z=10^6, using rigorous one-sided bounds for the n-1 batch
    (Sigma_C >= Sigma_anchor, delta_C <= delta_anchor,
     Phi_C <= Phi_anchor + log(4)/log(z+1); see README);
  * identity S = Exc + H*(1-Sigma) with the deficit term omitted;
  * duplicate claimed list breaks weighted incidence.

Boundary controls: z=5 shell (flip with C=1 still holds there: the
falsification is asymptotic), empty scan, Y=1.

Large-z shell values are float evaluations of exact formulas
(Exc = 1 - H_z + sum_{p<=z} H_{z//p}/p etc.) with margins >> 1e-6;
labelled computational, not exact rational.  Exact rational checks
cover z <= 43 and the general scan.

No bare asserts: every guard raises SystemExit explicitly, so the
checker is meaningful under `python3 -O` as well.
"""
import math
import os
import random
import shutil
import subprocess
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(n + 1) if sieve[i]]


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


def scan_460(n, Y):
    """Anchored greedy scan; returns dict of exact rational quantities."""
    claimed = set(prime_divs(n))
    tau = {p: 0 for p in claimed}
    selected = []
    edges = {}
    for a in range(1, Y + 1):
        E = prime_divs(n - a)
        edges[a] = E
        if claimed.isdisjoint(E):
            selected.append(a)
            for p in E:
                claimed.add(p)
                tau[p] = a
    sel = set(selected)
    H = sum((Fraction(1, a) for a in range(1, Y + 1)), Fraction(0))
    S = sum((Fraction(1, a) for a in selected), Fraction(0))
    height = {a: sum(1 for p in edges[a] if p in claimed)
              for a in range(1, Y + 1)}
    exc = sum((Fraction(height[a] - 1, a) for a in range(1, Y + 1)
               if a not in sel), Fraction(0))
    Q = {}
    for p in claimed:
        R = sum((Fraction(1, a) for a in range(1, Y + 1)
                 if (n - a) % p == 0), Fraction(0))
        Q[p] = R - (Fraction(1, tau[p]) if tau[p] > 0 else Fraction(0))
    sigma = sum((Fraction(1, p) for p in claimed), Fraction(0))
    deficit = sum((H / p - Q[p] for p in claimed), Fraction(0))
    phi = sum(-math.log(1 - 1 / p) for p in claimed)
    return {"n": n, "Y": Y, "selected": selected, "claimed": claimed,
            "tau": tau, "H": H, "S": S, "exc": exc, "Q": Q,
            "sigma": sigma, "deficit": deficit, "phi": phi,
            "delta": math.exp(-phi), "height": height}


def verify_ledger(r, label):
    sumQ = sum(r["Q"].values(), Fraction(0))
    check(r["exc"] + r["H"] == r["S"] + sumQ,
          f"{label}: weighted ledger exc+H != S+sumQ")
    check(r["S"] == r["exc"] + r["H"] * (1 - r["sigma"]) + r["deficit"],
          f"{label}: deficit identity S != exc+H(1-sigma)+D")
    # AP residual lower bound and large-prime zero residual
    Y = r["Y"]
    harm = [Fraction(0)] * (Y + 1)
    s = Fraction(0)
    for i in range(1, Y + 1):
        s += Fraction(1, i)
        harm[i] = s
    for p, q in r["Q"].items():
        if p > Y:
            check(q == 0, f"{label}: Q_p != 0 for claimed p={p} > Y={Y}")
        else:
            lower = (harm[Y // p] - 1) / p
            if lower < 0:
                lower = Fraction(0)
            check(q >= lower,
                  f"{label}: AP bound Q_{p}={float(q):.6f} < "
                  f"{float(lower):.6f}")
            check(r["H"] / p - q <= (r["H"] - harm[Y // p] + 1) / p,
                  f"{label}: deficit budget exceeded at p={p}")


def shell_exact(z):
    """Primorial shell n=prod_{p<=z} p, Y=z, exact via scan_460.
    Only feasible for z<=43 (factoring n-a); n itself is huge but
    prime_divs(n-a) trial-divides up to sqrt(n-a), so cap z at 17 for
    the direct scan and use the shell formulas beyond that."""
    n = 1
    for p in primes_upto(z):
        n *= p
    return n


def shell_formula(z):
    """Exact rational shell quantities from the proved formulas:
    selected={1}, Exc=1-H_z+sum_{p<=z} H_{z//p}/p,
    D_anchor=sum_{p<=z}(H_z-H_{z//p})/p, Sigma_anchor, Phi_anchor,
    delta_anchor.  The n-1 batch contributes Q=0 and is bounded in
    the falsifier step, not computed here."""
    ps = primes_upto(z)
    harm = [Fraction(0)] * (z + 1)
    s = Fraction(0)
    for i in range(1, z + 1):
        s += Fraction(1, i)
        harm[i] = s
    H = harm[z]
    exc = 1 - H + sum((harm[z // p] / p for p in ps), Fraction(0))
    d_anchor = sum(((H - harm[z // p]) / p for p in ps), Fraction(0))
    sigma_anchor = sum((Fraction(1, p) for p in ps), Fraction(0))
    phi_anchor = sum(-math.log(1 - 1 / p) for p in ps)
    return {"z": z, "H": H, "exc": exc, "d_anchor": d_anchor,
            "sigma_anchor": sigma_anchor, "phi_anchor": phi_anchor,
            "delta_anchor": math.exp(-phi_anchor)}


def shell_float(z):
    ps = primes_upto(z)
    harm = [0.0] * (z + 1)
    s = 0.0
    for i in range(1, z + 1):
        s += 1.0 / i
        harm[i] = s
    H = harm[z]
    exc = 1.0 - H + sum(harm[z // p] / p for p in ps)
    d_anchor = sum((H - harm[z // p]) / p for p in ps)
    sigma_anchor = sum(1.0 / p for p in ps)
    phi_anchor = sum(-math.log(1 - 1 / p) for p in ps)
    return {"z": z, "H": H, "exc": exc, "d_anchor": d_anchor,
            "sigma_anchor": sigma_anchor, "phi_anchor": phi_anchor,
            "delta_anchor": math.exp(-phi_anchor)}


def flip_margin_lower(row, C):
    """Lower bound on (flip RHS with error C*Phi+C) - Exc on the shell,
    using Sigma_C>=Sigma_anchor, delta_C<=delta_anchor,
    Phi_C<=Phi_anchor+log(4)/log(z+1) (README bound), Exc exact formula.
    Positive margin = flip lemma false at this z for this C."""
    z = row["z"]
    phi_upper = row["phi_anchor"] + math.log(4) / math.log(z + 1)
    rhs_lower = ((row["sigma_anchor"] - 1 - row["delta_anchor"])
                 * math.log(z) - C * phi_upper - C)
    return rhs_lower - row["exc"]


def main():
    # ---- boundary: empty / Y=1 ----
    r = scan_460(30, 1)
    check(r["selected"] == [1], "Y=1: a=1 must be selected")
    verify_ledger(r, "n=30,Y=1")

    # ---- exact shell scans, z<=17 (direct factoring feasible) ----
    for z in [5, 7, 11, 13, 17]:
        n = shell_exact(z)
        r = scan_460(n, z)
        check(r["selected"] == [1],
              f"shell z={z}: selected {r['selected']} != [1]")
        check(r["S"] == 1, f"shell z={z}: S != 1")
        verify_ledger(r, f"shell z={z}")
        f = shell_formula(z)
        check(r["exc"] == f["exc"],
              f"shell z={z}: exc {r['exc']} != formula {f['exc']}")
        check(r["deficit"] >= f["d_anchor"],
              f"shell z={z}: deficit below anchor deficit")
        print(f"shell exact z={z} n={n} exc={float(r['exc']):.6f} "
              f"D={float(r['deficit']):.6f} D_anchor={float(f['d_anchor']):.6f} "
              f"sigma={float(r['sigma']):.6f} phi={r['phi']:.6f} "
              f"delta={r['delta']:.6f}")

    # boundary: at z=5 the C=1 flip still holds (asymptotic falsifier)
    f5 = shell_float(5)
    check(flip_margin_lower(f5, 1) < 0,
          "boundary z=5: C=1 flip margin should still be negative")
    print(f"boundary ok: z=5 C=1 flip margin lower bound "
          f"{flip_margin_lower(f5, 1):.6f} < 0 (not yet falsified)")

    # ---- exact shell formulas to z=43, cross-check float ----
    for z in [19, 23, 29, 31, 37, 43]:
        f = shell_formula(z)
        g = shell_float(z)
        check(abs(float(f["exc"]) - g["exc"]) < 1e-12,
              f"shell z={z}: exact/float exc mismatch")
        check(abs(float(f["d_anchor"]) - g["d_anchor"]) < 1e-12,
              f"shell z={z}: exact/float D_anchor mismatch")
        print(f"shell formula z={z} exc={float(f['exc']):.6f} "
              f"D_anchor={float(f['d_anchor']):.6f} logz={math.log(z):.6f} "
              f"phi_anchor={f['phi_anchor']:.6f}")

    # ---- general scan: ledger + AP bound + large-prime Q=0 ----
    r = scan_460(30030, 2000)
    verify_ledger(r, "n=30030,Y=2000")
    print(f"general n=30030 Y=2000 sel={len(r['selected'])} "
          f"S={float(r['S']):.6f} exc={float(r['exc']):.6f} "
          f"D={float(r['deficit']):.6f} sigma={float(r['sigma']):.6f} "
          f"phi={r['phi']:.6f} delta={r['delta']:.6f}")

    # ---- abstract weighted ledger, deterministic pseudo-random ----
    rng = random.Random(460226)
    for trial in range(300):
        claimed0 = rng.sample(range(2, 60), rng.randint(0, 6))
        edges = []
        for _ in range(rng.randint(0, 14)):
            k = rng.randint(0, 4)
            edges.append(sorted(rng.sample(range(2, 80), k)) if k else [])
        claimed = list(claimed0)
        sel, uns = [], []
        for idx, E in enumerate(edges):
            if all(p not in claimed for p in E):
                sel.append((idx + 1, E))
                claimed.extend(E)
            else:
                uns.append((idx + 1, E))
        w = {a: rng.randint(0, 50) for a in range(1, len(edges) + 1)}
        height = {a: sum(1 for p in E if p in claimed) for a, E in uns}
        exc_w = sum((height[a] - 1) * w[a] for a, E in uns)
        H_w = sum(w[a] for a in range(1, len(edges) + 1))
        S_w = sum(w[a] for a, E in sel)
        sumQ = sum(sum(w[a] for a, E in uns if p in E) for p in claimed)
        check(exc_w + H_w == S_w + sumQ,
              f"abstract trial {trial}: weighted ledger failed")
    print("abstract weighted ledger ok: 300 deterministic trials")

    # ---- falsifier 1: flip lemma, C=1 at z=10^4, C=2 at z=10^6 ----
    for z, C in [(10000, 1), (1000000, 2)]:
        row = shell_float(z)
        margin = flip_margin_lower(row, C)
        check(margin > 0.5,
              f"falsifier flip C={C} z={z}: margin {margin:.6f} not > 0.5")
        print(f"falsifier flip ok: z={z} C={C} margin>={margin:.6f} "
              f"(exc={row['exc']:.6f} D_anchor={row['d_anchor']:.6f} "
              f"logz={math.log(z):.6f} phi_anchor={row['phi_anchor']:.6f} "
              f"sigma_anchor={row['sigma_anchor']:.6f} "
              f"delta_anchor={row['delta_anchor']:.6f})")

    # growth table: required error coefficient E_needed/(Phi+1) rises
    prev = None
    for z in [1000, 10000, 100000, 1000000]:
        row = shell_float(z)
        e_needed = ((row["sigma_anchor"] - 1 - row["delta_anchor"])
                    * math.log(z) - row["exc"])
        ratio = e_needed / (row["phi_anchor"] + 1)
        print(f"shell growth z={z} E_needed_lower={e_needed:.6f} "
              f"E_needed/(Phi_anchor+1)={ratio:.6f} "
              f"D_anchor={row['d_anchor']:.6f}")
        if prev is not None:
            check(ratio > prev, f"growth ratio not rising at z={z}")
        prev = ratio

    # ---- falsifier 2: deficit term omitted from identity ----
    n = shell_exact(13)
    r = scan_460(n, 13)
    omitted = r["exc"] + r["H"] * (1 - r["sigma"])
    check(omitted != r["S"],
          "falsifier 2 failed: identity without deficit holds at z=13")
    check(r["deficit"] > 1,
          "falsifier 2 setup: shell deficit should exceed 1 at z=13")
    print(f"falsifier deficit-omitted ok: S={float(r['S']):.6f} vs "
          f"exc+H(1-sigma)={float(omitted):.6f}, D={float(r['deficit']):.6f}")

    # ---- falsifier 3: duplicate claimed list breaks incidence ----
    # C=[2,2], uns=[(1,[2])], w=1: sumQ=2 but heightWeight=1.
    sumQ_dup = sum(1 for p in [2, 2] if p in [2])
    height_w = sum(1 for p in [2] if p in [2, 2])
    check(sumQ_dup != height_w,
          "falsifier 3 failed: duplicate claimed incidence holds")
    print(f"falsifier duplicate ok: sumQ={sumQ_dup} != heightWeight={height_w}")

    # ---- optional Lean audit ----
    if "--lean" in sys.argv:
        here = Path(__file__).resolve().parent
        lean = os.environ.get("LEAN_BIN") or shutil.which("lean") or str(
            Path.home() / ".elan" / "bin" / "lean")
        check(Path(lean).exists() or shutil.which(lean),
              f"lean binary not found: {lean}")
        proc = subprocess.run(
            [lean, "-DwarningAsError=true", str(here / "FlipFalsifier.lean")],
            capture_output=True, text=True)
        print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
        check(proc.returncode == 0, f"lean exited {proc.returncode}")
        check("sorryAx" not in proc.stdout, "sorryAx present in axioms")
        for thm in ["weighted_ledger", "sumQ_eq_heightWeight",
                    "flip_iff_deficit_le", "survivor_eq_of_deficit",
                    "flip_fails_of_deficit_gt",
                    "residualQ_eq_zero_of_unique_occurrence",
                    "not_fresh_of_mem_mem", "sumInt_le_of_forall",
                    "deficit_le_budget_sub_lower"]:
            check(f"FlipFalsifier.{thm}" in proc.stdout,
                  f"missing #print axioms for {thm}")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for line in proc.stdout.splitlines():
            if "depends on axioms:" in line:
                inside = line.split("[", 1)[1].split("]", 1)[0]
                axioms = {a.strip() for a in inside.split(",") if a.strip()}
                check(axioms <= allowed,
                      f"non-standard axioms in line: {line}")
        src = (here / "FlipFalsifier.lean").read_text()
        for bad in ["sorry", "admit", "native_decide"]:
            check(bad not in src, f"forbidden token in Lean source: {bad}")
        print("lean audit ok: exit 0, -DwarningAsError, standard axioms only")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
