#!/usr/bin/env python3
"""Independent integer replay of FirstResidueDescent.lean, no third-party modules.

The scanner uses GCD directly; witness enumeration uses a separate
prime-factor routine and the resulting exact owner timestamps.
"""
from math import gcd

MAX_N = 400


def primes_below(n):
    ps = []
    for x in range(2, n):
        if all(x % p for p in ps if p * p <= x):
            ps.append(x)
    return ps


def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def greedy(n):
    selected = [0]
    for d in range(1, n):
        if all(gcd(n-d, n-b) == 1 for b in selected):
            selected.append(d)
    return selected


def owner_times(n, selected):
    owners = {p: n for p in primes_below(n + 1)}
    for d in selected:
        for p in prime_factors(n-d):
            if owners[p] != n:
                raise RuntimeError(f"Owner conflict: n={n} p={p} d={d}")
            owners[p] = d
    return owners


def check_fixture(n, p, owner, residue, quotient):
    sel = greedy(n)
    tau = owner_times(n, sel)
    actual = (tau[p], n % p, n // p)
    want = (owner, residue, quotient)
    if actual != want:
        raise RuntimeError(f"Fixture n={n} p={p}: {actual} != {want}")
    return tau


def main():
    checked = 0
    late = 0
    early = 0
    positive_late = 0
    for n in range(2, MAX_N + 1):
        sel = greedy(n)
        tau = owner_times(n, sel)
        if n > 1 and 1 not in sel:
            raise RuntimeError(f"Greedy omitted 1 at n={n}")
        for p in primes_below(n):
            r, k = n % p, n // p
            witnesses = [q for q in primes_below(p)
                         if tau[q] < r and k % q == 0]
            is_late = p < tau[p]
            if is_late != bool(witnesses):
                raise RuntimeError(
                    f"Broken iff: n={n} p={p} tau={tau[p]} r={r} k={k}"
                    f" witnesses={witnesses}")
            if is_late:
                late += 1
                if gcd(n, r) == 1:
                    positive_late += 1
                    if not any(0 < tau[q] < r for q in witnesses):
                        raise RuntimeError(f"No positive predecessor: {n=} {p=}")
            else:
                early += 1
            checked += 1

    check_fixture(8, 3, 5, 2, 2)    # predecessor q=2 belongs to anchor 0
    t13 = check_fixture(13, 5, 8, 3, 2)
    if t13[2] != 1:
        raise RuntimeError("Expected positive predecessor at n=13")
    t7 = check_fixture(7, 3, 1, 1, 2)
    if not (2 < 3 and 2 == 7 // 3 and t7[2] == 7 % 3):
        raise RuntimeError("Expected counterexample to timing-free converse")
    t29 = owner_times(29, greedy(29))
    if not (t29[2] == 1 and t29[11] == 18 and t29[13] == 16):
        raise RuntimeError("Expected two delayed primes reusing owner q=2")
    t6 = owner_times(6, greedy(6))
    if not (t6[2] == 0 and t6[3] == 0):
        raise RuntimeError("Expected anchor-owned prime boundary")

    print(f"PASS: n=2..{MAX_N}; {checked} prime-endpoint cases")
    print(f"  late={late} early={early} positive-late={positive_late}")
    print("  controls: anchor n=8, positive n=13, timing n=7,")
    print("            noninjective reuse n=29, anchor boundary n=6")


if __name__ == "__main__":
    main()