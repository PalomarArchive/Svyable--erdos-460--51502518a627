"""Independent finite sanity checks; not a substitute for Lean or asymptotics."""
from fractions import Fraction
from math import isqrt
from random import Random


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    rng = Random(460)
    primes = [p for p in range(2, 200)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    height = transfer = 0
    for n in range(2, 121):
        for V in (1, 2, 4):
            for R in (0, min(3, n - 1), min(10, n - 1)):
                for P in (2, 5, 13, 29, 61):
                    S = [p for p in primes if P <= p < 2 * P and any(
                        (v*n+s) % p == 0 or (v*n-s) % p == 0
                        for v in range(1, V+1) for s in range(R+1))]
                    assert P**len(S) <= (V*n+R)**(2*V*(R+1))
                    assert P*sum((Fraction(1,p) for p in S), Fraction()) <= len(S)
                    height += 1
        for _ in range(100):
            a = rng.randrange(n+1)
            v = rng.randrange(1, 6)
            s = rng.randrange(v*a+1)
            for p in primes:
                if (n-a) % p == 0 and ((v*a+s) % p == 0 or (v*a-s) % p == 0):
                    assert (v*n+s) % p == 0 or (v*n-s) % p == 0
                    transfer += 1
    assert (height, transfer) == (5355, 8838)
    print("PASS", height, "finite height/reciprocal cases;",
          transfer, "valid phase transfer cases")


if __name__ == "__main__":
    main()
