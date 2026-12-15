"""Small exhaustive specification oracle; not a substitute for Lean."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def scan(b, n, k):
    selected = set()
    for d in range(1, k + 1):
        m = n - d
        if m > 0 and (not b or gcd(m, n) == 1) and all(
            gcd(m, t) == 1 for t in selected
        ):
            selected.add(m)
    return selected


def spec(b, n, selected):
    universe = set(range(1, n))
    return (
        selected <= universe
        and all(gcd(x, y) == 1 for x, y in combinations(selected, 2))
        and all(not b or gcd(x, n) == 1 for x in selected)
        and all(
            m in selected
            or (b and gcd(m, n) != 1)
            or any(t > m and gcd(m, t) != 1 for t in selected)
            for m in universe
        )
    )


def rough(n, m):
    return all(m % p for p in range(2, n - m + 1) if prime(p))


def main():
    count = cases = prefixes = 0
    for n in range(13):
        universe = list(range(1, n))
        primes = [p for p in universe if prime(p)]
        for b in (False, True):
            found = []
            for mask in range(1 << len(universe)):
                candidate = {
                    m for i, m in enumerate(universe) if mask >> i & 1
                }
                count += 1
                if spec(b, n, candidate):
                    found.append(candidate)
            assert len(found) == 1, (b, n, found)
            selected = found[0]
            cases += 1
            for k in range(n + 4):
                assert scan(b, n, k) == {
                    m for m in selected if m >= n - k
                }, (b, n, k)
                prefixes += 1
            proper = {m for m in selected if not rough(n, m)}
            weight = sum((Fraction(1, n - m) for m in proper), Fraction(0))
            unreserved = []
            for p in primes:
                reserved = (b and n % p == 0) or any(
                    m % p == 0 and rough(n, m) for m in universe
                )
                if not reserved:
                    unreserved.append(p)
                    assert sum(m % p == 0 for m in proper) == 1, (b, n, p)
                    assert weight >= Fraction(1, n - p), (b, n, p)
            assert (weight == 0) == (not unreserved), (b, n)
    print(f"PASS: {cases} convention/input cases; {count} candidate subsets; "
          f"{prefixes} scan prefixes; exact rational reservation bounds.")


if __name__ == "__main__":
    main()
