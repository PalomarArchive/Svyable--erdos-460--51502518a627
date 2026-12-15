"""Exact CRT controls for earliest-owner obstruction; no third-party dependencies."""
from fractions import Fraction
from math import gcd, isqrt, prod


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def primes_through(D):
    return [p for p in range(2, D + 1)
            if all(p % r for r in range(2, isqrt(p) + 1))]


def next_prime(Y):
    p = Y + 1
    while not all(p % r for r in range(2, isqrt(p) + 1)):
        p += 1
    return p


def construct(Y, K):
    q = next_prime(Y)
    p = next_prime(q)
    P = prod(primes_through(Y))
    M = P * p
    D = q + K * M
    mod, n = 1, 0
    for r in primes_through(D):
        residue = 0 if r <= Y else q if r == p else 2
        n += mod * (((residue - n) * pow(mod, -1, r)) % r)
        mod *= r
    n += mod * max(0, (D * D - n) // mod + 1)
    require(D * D < n and n % P == 0, "endpoint/primorial")
    require(all((n - 1) % r for r in primes_through(D)), "uncleared owner 1")
    selected = []
    first = {}
    for d in range(1, D + 1):
        if gcd(n, n - d) != 1:
            continue
        owner = next((a for a in selected if gcd(n - a, n - d) != 1), None)
        if owner is None:
            selected.append(d)
        else:
            first[d] = owner
    require(selected[:2] == [1, q], "first escape")
    demands = [q + j * M for j in range(1, K + 1)]
    for d in demands:
        require(gcd(n, d) == 1 and d*d < n, "not strict eligible middle")
        require(gcd(n - 1, n - d) == 1, "earlier collision")
        require((n - q) % p == 0 and (n - d) % p == 0, "missing witness")
        require(first.get(d) == q, "not earliest actual owner")
    weight = sum((Fraction(1, d) for d in demands), Fraction())
    lower = sum((Fraction(1, M * (j + 1)) for j in range(1, K + 1)), Fraction())
    require(weight >= lower, "harmonic lower bound")
    print(f"Y={Y} q={q} p={p} K={K} D={D} n_bits={n.bit_length()} earliest={q} q*weight={q*weight}")


if __name__ == "__main__":
    for Y, K in [(2, 8), (3, 6), (5, 3), (7, 1)]:
        construct(Y, K)
    print("PASS: four exact CRT controls, actual earliest-owner scan")
