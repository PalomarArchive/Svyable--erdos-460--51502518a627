"""Independent gcd checks for the exchange. No Lean theorem uses this script."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, gcd, isqrt, prod


def check(p):
    if not p:
        raise AssertionError("greedy exchange regression")


def weight(xs):
    return sum((Q(1, x) for x in xs), Q())


def primes(D):
    return [p for p in range(2, D + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def scan(n, end):
    chosen = [0]
    for d in range(1, end + 1):
        if all(gcd(n - d, n - a) == 1 for a in chosen):
            chosen.append(d)
    return set(chosen[1:])


def compatible(n, T):
    return (all(0 < d < n and gcd(n - d, n) == 1 for d in T)
            and all(gcd(n - d, n - e) == 1 for d, e in combinations(T, 2)))


def full_example():
    n, b, F = 948, 13, {23, 35, 47}
    G = scan(n, n - 1)
    check(b in G and not G & F and compatible(n, F))
    for d in F:
        check({a for a in G if a < d and gcd(n-a, n-d) > 1} == {b})
        for p in primes(n-d):
            if (n-d) % p == 0:
                k = p.bit_length() - 1
                check(d < (1 << k) * k * (k+1))
    removed = {a for a in G if any(gcd(n-a, n-d) > 1 for d in F)}
    check(removed == {13, 865, 895, 911})
    T = (G - removed) | F
    check(compatible(n, T))
    check(weight(F) - Q(1,b) == Q(8068,491855))
    gap = weight(T) - weight(G)
    check(gap == Q(180829740619,13875690418135))
    check(not compatible(n, T | {b}))
    check(not compatible(n, T | {865}))
    check(b not in scan(n+1,b))
    print("n=948 exact full gain", gap)


def planted(b, D):
    W = factorial(b)
    check(b < D and D % W == 0)
    P = [p for p in primes(D) if p > b]
    n = b + (D+1) * prod(P)
    check(D < n and n-b <= 8**D)
    check([q for q in primes(D) if (n-b) % q == 0] == P)
    F = {b+W*p for p in P if b+W*p <= D}
    G = scan(n, D)
    check(F and b in G and not F & G and compatible(n, F))
    check(compatible(n, (G-{b}) | F))
    for d in F:
        check({a for a in G if a < d and gcd(n-a,n-d) > 1} == {b})
    print("prefix b, D, number inserted", b, D, len(F))


if __name__ == "__main__":
    full_example()
    for args in [(1, 32), (2, 64), (3, 120), (4, 240), (5, 1200)]:
        planted(*args)
