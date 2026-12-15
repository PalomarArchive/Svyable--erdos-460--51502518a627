#!/usr/bin/env python3
"""Erdos 460 middle-band first block checker.

Exact finite checks only: classification controls, CRT-cost control,
direct-greedy vs active-prime method agreement on a small primorial,
and first-block accepted/blocked prime mass for primorial starts.
No assert statements: every check raises explicitly, so `python3 -O`
cannot vacate the run.
"""
from fractions import Fraction
from math import gcd


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def primes_upto(N):
    sieve = [True] * (N + 1)
    if N >= 0:
        sieve[0] = False
    if N >= 1:
        sieve[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def direct_greedy(n):
    """Anchored greedy offsets a in [1, n): accept iff mark n-a coprime
    to n and to every earlier selected mark."""
    sel = []
    marks = []
    for a in range(1, n):
        m = n - a
        if gcd(m, n) != 1:
            continue
        if all(gcd(m, x) == 1 for x in marks):
            sel.append(a)
            marks.append(m)
    return sel


def first_block(Y):
    """Primorial start n = prod_{p<=Y} p.  Accepted prime offsets in
    (Y, Y^2] via the active-prime characterization: prime p is blocked
    iff some active prime ell in (Y, p) has p = n (mod ell), where ell
    is active once an accepted owner c = n (mod ell) exists (c=1 first).
    Returns (accepted_mass, total_mass, accepted_count, total_count,
    active_count) with masses as exact Fractions."""
    ells = [p for p in primes_upto(Y * Y) if p > Y]
    n = 1
    for p in primes_upto(Y):
        n *= p
    nmod = {ell: n % ell for ell in ells}
    active = set()
    for ell in ells:
        if 1 % ell == nmod[ell]:
            active.add(ell)
    acc_mass = Fraction(0)
    tot_mass = Fraction(0)
    acc = 0
    for p in ells:
        tot_mass += Fraction(1, p)
        blocked = any(ell < p and p % ell == nmod[ell] for ell in active)
        if not blocked:
            acc_mass += Fraction(1, p)
            acc += 1
            for ell in ells:
                if p % ell == nmod[ell]:
                    active.add(ell)
    return acc_mass, tot_mass, acc, len(ells), len(active)


def main():
    # Positive / falsifier window controls (PR #43, corrected example).
    check([a for a in direct_greedy(8) if a <= 5] == [1, 3, 5], "n=8 window")
    check([a for a in direct_greedy(16) if a <= 5] == [1, 3, 5], "n=16 window")
    check([a for a in direct_greedy(10) if a <= 5] == [1, 3], "n=10 falsifier")
    # Boundary: strict cutoff a < n; n=2 selects only a=1.
    check(direct_greedy(2) == [1], "n=2 boundary")
    # Classification boundary: 49 is 5-rough composite, 49 > 5^2.
    check(all(49 % p != 0 for p in primes_upto(5)), "49 is 5-rough")
    check(49 > 25 and 49 == 7 * 7, "49 boundary composite")
    # Falsifier: 25 <= 5^2 is not 5-rough and not prime.
    check(25 % 5 == 0, "25 not 5-rough")
    # CRT cost control: 7, 11 | 78-1 and 7*11+1 = 78.
    check(77 % 7 == 0 and 77 % 11 == 0 and 7 * 11 + 1 == 78, "CRT cost 78")

    # Independent-method agreement: Y=7, n=210, first block (7, 49].
    sel = direct_greedy(210)
    direct = [a for a in sel if 7 < a <= 49]
    acc_mass, tot_mass, acc, tot, active = first_block(7)
    check(len(direct) == acc, f"Y=7 count direct {len(direct)} vs active {acc}")
    check(sum(Fraction(1, a) for a in direct) == acc_mass, "Y=7 mass agreement")
    check(all(a in primes_upto(49) for a in direct), "Y=7 accepted are prime")

    print("Y  total_mass  accepted_mass  blocked_mass  accepted/total  active")
    for Y in (20, 30, 41, 60, 100, 150):
        acc_mass, tot_mass, acc, tot, active = first_block(Y)
        print(f"{Y}  {float(tot_mass):.4f}  {float(acc_mass):.4f}  "
              f"{float(tot_mass - acc_mass):.4f}  {acc}/{tot}  {active}")
        check(acc_mass < tot_mass, f"Y={Y} some blocking occurs")
        check(acc_mass > Fraction(1, 2), f"Y={Y} accepted mass above 1/2 (finite data)")
    print("PASS")


if __name__ == "__main__":
    main()
