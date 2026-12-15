#!/usr/bin/env python3
"""Exact checker for E2AprIteration.md. Explicit raises (no assert), -O safe.
Recomputes primorial greedy to sqrt(n) by owner marking, block masses
mu/A/B, charge Q/Q2/Q3 (witness multiplicity moments), active Phi and
inactive I, all as exact Fractions. Controls: positive (identities),
falsifier (charge-APR margin c/j dead), boundary (49, n=10 offset 5).
Independent re-derivation: direct gcd greedy at Y=13 vs owner method.
"""
import math
from fractions import Fraction

def frac_sum(terms):
    """Exact Fraction sum by pairwise reduction (fast, still exact)."""
    terms = [t for t in terms if t]
    if not terms:
        return Fraction(0)
    while len(terms) > 1:
        terms = [terms[i] + terms[i+1] if i + 1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    return terms[0]

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def primes_upto(N):
    sieve = bytearray(b"\x01") * (N + 1)
    if N >= 0: sieve[0] = 0
    if N >= 1: sieve[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i*i:N+1:i] = b"\x00" * (((N - i*i)//i) + 1)
    return [i for i in range(N + 1) if sieve[i]]

def primorial_scan(Y):
    Amax_guess = 500000
    ps = primes_upto(Amax_guess)
    n = 1
    for p in ps:
        if p <= Y: n *= p
    Amax = int(n ** 0.5)
    ps = [p for p in ps if p <= Amax]
    rem = [n - a for a in range(Amax + 1)]
    fac = [[] for _ in range(Amax + 1)]
    for p in ps:
        a = n % p
        while a <= Amax:
            fac[a].append(p)
            while rem[a] % p == 0:
                rem[a] //= p
            a += p
    for a in range(Amax + 1):
        if rem[a] > 1:
            fac[a].append(rem[a])
    owner = {}
    selected = []
    blocked = bytearray(Amax + 1)
    for a in range(Amax + 1):
        if a == 0 or not blocked[a]:
            selected.append(a)
            for p in fac[a]:
                if p not in owner:
                    owner[p] = a
                    b = a + p
                    while b <= Amax:
                        blocked[b] = 1
                        b += p
    return n, Amax, ps, owner, selected

_SPF = None
def omega_small(a):
    # Omega(a) via cached smallest-prime-factor sieve (exact)
    global _SPF
    if _SPF is None or len(_SPF) <= a:
        N = max(a, 500000)
        spf = list(range(N + 1))
        for i in range(2, int(N ** 0.5) + 1):
            if spf[i] == i:
                for k in range(i * i, N + 1, i):
                    if spf[k] == k: spf[k] = i
        _SPF = spf
    c = 0
    while a > 1:
        c += 1; a //= _SPF[a]
    return c

def main():
    # boundary controls
    check(49 == 7 * 7 and 49 > 5**2 and math.gcd(49, 2*3*5) == 1,
          "49 boundary: 5-rough composite beyond 5^2")
    # n=10 falsifier: offsets selected {1,3} through 5, offset 5 rejected
    sel, marks = [], [10]
    for a in range(1, 6):
        if all(math.gcd(10 - a, m) == 1 for m in marks):
            sel.append(a); marks.append(10 - a)
    check(sel == [1, 3], f"n=10 control selected {sel} != [1,3]")

    # independent direct greedy vs owner method at Y=13
    n13, Amax13, _, _, sel13 = primorial_scan(13)
    marks, direct = [n13], [0]
    for a in range(1, Amax13 + 1):
        if all(math.gcd(n13 - a, m) == 1 for m in marks):
            direct.append(a); marks.append(n13 - a)
    check(direct == sel13, "direct gcd greedy != owner method at Y=13")

    rows = {}
    for Y in (23, 29, 31):
        n, Amax, ps, owner, selected = primorial_scan(Y)
        selset = set(selected)
        W = frac_sum(Fraction(1, a) for a in selected if a > 0)
        print(f"Y={Y} n={n} sqrt={Amax} W(sqrt)={float(W):.6f}")
        j = 1
        while Y ** j < Amax:
            lo, hi = Y ** j, min(Y ** (j + 1), Amax)
            rough = [a for a in range(lo + 1, hi + 1) if math.gcd(a, n) == 1]
            roughset = set(rough)
            mu = frac_sum(Fraction(1, a) for a in rough)
            A = frac_sum(Fraction(1, a) for a in rough if a in selset)
            B = mu - A
            active = [p for p in ps if Y < p <= hi and owner.get(p, 10**18) <= hi]
            m = {}
            for ell in active:
                a = n % ell
                while a <= lo: a += ell
                while a <= hi:
                    if a in roughset:
                        m[a] = m.get(a, 0) + 1
                    a += ell
            Q = frac_sum(Fraction(m.get(a, 0), a) for a in rough)
            Q2 = frac_sum(Fraction(m.get(a, 0) * (m.get(a, 0) - 1), 2 * a) for a in rough)
            Q3 = frac_sum(Fraction(m.get(a, 0) * (m.get(a, 0) - 1) * (m.get(a, 0) - 2), 6 * a)
                     for a in rough)
            Phi = frac_sum(Fraction(1, p) for p in active)
            total_primes = frac_sum(Fraction(1, p) for p in ps if Y < p <= hi)
            I = total_primes - Phi
            # positive controls: exact identities
            check(B <= Q, f"Y={Y} j={j}: blocked > charge")
            check(B + Q2 <= Q + Q3, f"Y={Y} j={j}: Bonferroni fails")
            check(A >= mu - Q + Q2 - Q3, f"Y={Y} j={j}: A < Bonferroni bound")
            check(Phi + I == total_primes and I >= 0, f"Y={Y} j={j}: Phi+I")
            # every blocked rough a has a witness; factor count <= j (full blocks)
            for a in rough:
                if a not in selset:
                    check(m.get(a, 0) >= 1, f"Y={Y} j={j}: blocked {a} no witness")
                if hi == Y ** (j + 1):
                    check(omega_small(a) <= j, f"Y={Y} j={j}: Omega({a}) > j")
            rows[(Y, j)] = dict(mu=mu, A=A, B=B, Q=Q, Q2=Q2, Q3=Q3, Phi=Phi, I=I, hi=hi)
            print(f" j={j} hi={hi} mu={float(mu):.4f} A={float(A):.4f} "
                  f"A*j={float(A*j):.4f} Q/mu={float(Q/mu):.4f} "
                  f"mu-Q={float(mu-Q):.4f} bonf={float(mu-Q+Q2-Q3):.4f} "
                  f"Phi={float(Phi):.4f} I={float(I):.4f}")
            j += 1

    # falsifier controls: charge-only APR margin c/j is dead
    r = rows[(31, 2)]
    check(r["mu"] - r["Q"] < Fraction(1, 20),
          "charge margin at Y=31,j=2 should be < 1/20 (c=1/10, c/j=1/20)")
    check(rows[(31, 3)]["Q"] > rows[(31, 3)]["mu"],
          "charge exceeds mu in truncated third block at Y=31")
    # A_j * j stability (computational, not a theorem)
    for Y in (23, 29, 31):
        check(rows[(Y, 1)]["A"] > Fraction(1, 2), f"Y={Y} A1 <= 1/2")
        check(2 * rows[(Y, 2)]["A"] > Fraction(11, 20), f"Y={Y} 2*A2 <= 11/20")
    print("PASS check_e2_apr")

if __name__ == "__main__":
    main()
