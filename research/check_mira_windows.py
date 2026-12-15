#!/usr/bin/env python3
"""Erdos 460 primorial windows (Mira 1201 assembly clone).
Windows = dyadic shells (A,2A] inside ONE exact primorial n=P(Y),
middle band Y<a<sqrt(n).  Normalized shell weight X_j=(log A)*w_j,
normalized capped charge Z_j=(log A)*capped_j (T=sqrt(log Y), least
assignment).  Exact Fractions for w/capped inputs; logs float (labelled
computational).  Full shells only for mean/variance (partial top shell
excluded)."""
import math, sys
from fractions import Fraction
from math import isqrt, gcd

if not __debug__:
    pass  # explicit checks below raise; -O must not vacate them

def check(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)

def primes_upto(N):
    sieve = bytearray(b'\x01') * (N + 1); sieve[0:2] = b'\x00\x00'
    for i in range(2, isqrt(N) + 1):
        if sieve[i]: sieve[i*i:N+1:i] = b'\x00' * ((N - i*i)//i + 1)
    return [i for i in range(N + 1) if sieve[i]]

def primorial(Y):
    n = 1
    for p in primes_upto(Y): n *= p
    return n

def compute(Y):
    n = primorial(Y); D = isqrt(n - 1)
    rough = bytearray(b'\x01') * (D + 1); rough[0] = 0
    for p in primes_upto(Y): rough[p:D+1:p] = b'\x00' * ((D - p)//p + 1)
    factors = {}
    for p in primes_upto(D - 1):
        if p <= Y: continue
        r = n % p
        for a in range(r, D + 1, p):
            if rough[a]: factors.setdefault(a, []).append(p)
    owner = {}; selected = []; least_used = set()
    for a in range(1, D + 1):
        if not rough[a]: continue
        fac = factors.get(a, []); active = [p for p in fac if p in owner]
        if not active:
            selected.append(a)
            for p in fac: owner[p] = a
        elif a > Y:
            least_used.add(min(active))
    primes_by_owner = {}
    for p in least_used:
        a = owner[p]
        if a > Y and p <= a * Y * Y:
            primes_by_owner.setdefault(a, set()).add(p)
    H = {a: sum((Fraction(1, p) for p in ps), Fraction(0))
         for a, ps in primes_by_owner.items()}
    return n, D, selected, H

def brute_selected(n, D):
    sel = []; marks = []
    for a in range(1, D + 1):
        m = n - a
        if gcd(m, n) != 1: continue
        if all(gcd(m, x) == 1 for x in marks):
            sel.append(a); marks.append(m)
    return sel

# controls: positive / falsifier / boundary (window rule n=8,16 vs 10; n=2)
for n, exp in [(8, [1, 3, 5]), (16, [1, 3, 5]), (10, [1, 3]), (2, [1])]:
    got = [a for a in brute_selected(n, 5) if a < min(n, 6)]
    check(got == exp, f'window n={n} {got}!={exp}')
# assembly controls mirroring Lean: half-bad variance, zero mean
xs = [0.0, 2.0, 0.0, 2.0]; mu = 1.0
check(abs(sum((x-mu)**2 for x in xs) - 4.0) < 1e-12, 'half-bad variance')
check(sum(1 for x in xs if x <= mu/2) == 2, 'half-bad count')
check(sum(1 for x in [0.0]*3 if x <= 0.5) == 3, 'zero-mean all bad')

print('Y shells meanX varX badX meanZ varZ badZ M cap/logY')
for Y in [19, 23, 29, 31]:
    n, D, selected, H = compute(Y)
    T = math.sqrt(math.log(Y))
    shells = {}
    for a in selected:
        if a > Y:
            j = a.bit_length() - 1
            shells.setdefault(j, [Fraction(0), 0.0])[0] += Fraction(1, a)
    capped_total = 0.0
    for a, h in H.items():
        j = a.bit_length() - 1
        c = min(float(h), T / a); capped_total += c
        shells.setdefault(j, [Fraction(0), 0.0])[1] += c
    # full shells: 2^(j+1) <= D and shell start >= Y (j>=5 for these Y)
    full = [j for j in sorted(shells) if 2**(j+1) <= D and 2**j >= Y]
    X = [math.log(2**j) * float(shells[j][0]) for j in full]
    Z = [math.log(2**j) * shells[j][1] for j in full]
    def stats(v):
        m = sum(v) / len(v)
        var = sum((x - m)**2 for x in v) / len(v)
        bad = sum(1 for x in v if x <= m / 2)
        return m, var, bad
    mX, vX, bX = stats(X); mZ, vZ, bZ = stats(Z)
    M = float(sum((Fraction(1, a) for a in selected if a > Y), Fraction(0)))
    check(capped_total <= T * M + 1e-9, 'capped <= T*M')
    # Chebyshev assembly sanity: bad*(mu/2)^2 <= varSum
    check(bX * (mX/2)**2 <= vX * len(X) + 1e-9, 'chebyshev X')
    check(bZ * (mZ/2)**2 <= vZ * len(Z) + 1e-9, 'chebyshev Z')
    print(Y, len(full), round(mX, 4), round(vX, 4), bX,
          round(mZ, 4), round(vZ, 4), bZ, round(M, 4),
          round(capped_total / math.log(Y), 4))
print('PASS')
