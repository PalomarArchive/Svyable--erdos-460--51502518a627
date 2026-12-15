"""Independent exact arithmetic checks for PrimeTail.lean."""
from fractions import Fraction as Q
from math import isqrt
from replay_greedy_exchange import scan, primes, weight


def check(ok, n):
    if not ok:
        raise AssertionError(f"prime tail regression at n={n}")


def replay(n):
    r = isqrt(n)
    count = len(primes(r))
    values = {n-p for p in primes(n-1)} | {n-1}
    G = scan(n, n-1)
    extra, missed = G-values, values-G
    check(len(extra) <= count and len(missed) <= 2*count, n)
    check(all(2*d >= n and any(a < d and (n-a) % (n-d) == 0
                                for a in G | {0}) for d in missed), n)
    # These extremal subsets test both signs for all subsets at once.
    check(weight(missed) <= Q(4*count, n), n)
    check(all(x*weight({d for d in extra if d >= x}) <= count for x in extra), n)
    for L in range(1, 4):
        X = r//L + 1
        if L**2 * 2**(L**2) <= r and 4*X <= n:
            delta = weight({d for d in extra if d >= X}) - weight(missed)
            check(abs(delta) <= Q(3, L), n)
    return bool(extra), bool(missed)


if __name__ == "__main__":
    cases = [replay(n) for n in range(2, 513)]
    # L=2 starts at r=64. Include the exact threshold and its neighbors.
    for n in (4095, 4096, 4097):
        replay(n)
    check((True, True) in cases and (False, True) in cases, 512)
    print("prime tail: 514 endpoints, both signs, anchor and square boundaries")
