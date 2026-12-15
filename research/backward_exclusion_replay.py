"""Independent finite replay; no external packages. Not an asymptotic proof."""
from math import gcd, isqrt
from fractions import Fraction

def primes(x):
    return [p for p in range(2, x+1) if x % p == 0
            and all(p % d for d in range(2, isqrt(p)+1))]

def history(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    return selected

def replay(n):
    A = history(n)
    owner = {p: b for b in A for p in primes(n-b)}
    witnesses = {
        c: {q for q in primes(n-c) if q in owner and owner[q] < c}
        for c in range(1, n) if c not in A
    }
    assert all(witnesses.values())
    repeats = []
    for a in A[1:]:
        m = n-a
        assert gcd(m,n) == 1
        for c in range(1,a):
            if gcd(m,n-c) > 1:
                assert c not in A
                for q in witnesses[c]:
                    assert m % q and (a-c) % q
                    assert q <= c-owner[q]
        for p in primes(m):
            seen = {}
            for k in range(1,(a-1)//p+1):
                c = a-k*p
                for q in witnesses[c]:
                    assert q != p and k % q
                    if q in seen:
                        assert (k-seen[q]) % q == 0
                        repeats.append((a,p,q,seen[q],k))
                    seen[q] = k
        if m > 1:
            for p in range(2,n//m+1):
                if primes(p) == [p]:
                    assert p in owner and n-owner[p] > p*m
    return A,witnesses,repeats

assert history(2) == [0,1]
assert history(20) == [0,1,3,7,9,11,13,19]
first = None
for n in range(2,257):
    A,W,R = replay(n)
    if R and first is None:
        first = n
    if n == 20:
        assert W[2] == W[8] == {2}
assert first == 20
assert sum((Fraction(1,a) for a in history(2)[1:]),Fraction(0)) == 1
print("PASS: anchored n=2..256; first repeated witness n=20; both witnesses forced")
