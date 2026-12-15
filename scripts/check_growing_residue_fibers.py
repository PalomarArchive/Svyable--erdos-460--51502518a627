"""Exact-rational regression, not a proof of the general theorem."""
from fractions import Fraction as F
from math import gcd, lcm, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def prime_product(a):
    return prod(p for p in (2, 3, 5, 7, 11) if p <= a)


def main():
    primes = (2, 3, 5, 7, 11)
    cases = 0
    for A in range(3, 12):
        P = prime_product(A)
        W = lcm(*range(1, A + 1))
        rough = [prime_product(a) for a in range(A + 1)]
        delta = [prod((F(p - 1, p) for p in primes if p <= a), start=F(1))
                 for a in range(A + 1)]
        for q in range(1, min(9, A)):
            M = lcm(P, q)
            count = M // q
            dQ = prod((F(p - 1, p) for p in primes if q % p == 0), start=F(1))
            for B in range(max(3, q + 1), A + 1):
                sums, squares = [0] * q, [0] * q
                for n in range(M):
                    w = sum(W // a for a in range(B, A + 1)
                            if gcd(n - a, rough[a]) == 1)
                    r = n % q
                    sums[r] += w
                    squares[r] += w * w
                baseline = sum((delta[a] / a for a in range(B, A + 1)), F(0))
                for r in range(q):
                    mean = F(sums[r], count * W)
                    variance = F(squares[r], count * W * W) - mean * mean
                    expected = sum((delta[a] / (a * dQ) for a in range(B, A + 1)
                                    if gcd(r - a, q) == 1), F(0))
                    label = (A, B, q, r)
                    require(mean == expected, ("mean", label))
                    require(abs(mean - baseline) <= F(q, B), ("mean error", label))
                    require(0 <= variance <= F(q, B - 1), ("variance", label))
                    cases += 1

    # Hypothesis-deletion control: q=3 is not supported by the cutoff a=2.
    actual = sum((F(1, 2) for n in (0, 3) if gcd(n - 2, 2) == 1), F(0)) / 2
    require(actual == F(1, 4) and actual != F(3, 8), "q<B deletion")

    # Pointwise-prefix falsifier: primorial endpoints.
    for A in (3, 5, 7, 11):
        n = prime_product(A)
        require(n > A, "strict positive offsets")
        actual = sum((F(1, a) for a in range(1, A + 1)
                      if gcd(n - a, prime_product(a)) == 1), F(0))
        require(actual == 1, ("primorial", A))

    print(f"PASS {cases} finite fiber/cutoff cases, {3*cases} assertions; 5 controls")


if __name__ == "__main__":
    main()
