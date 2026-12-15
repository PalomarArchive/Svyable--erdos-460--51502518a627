"""Exact gcd replay and controls for the strict half-rough criterion."""
from math import gcd, prod
from fractions import Fraction as Q
from random import Random

CAP = 620
PRIMES = tuple(k for k in range(2, CAP + 1)
               if all(k % j for j in range(2, int(k**0.5) + 1)))
IS_PRIME = frozenset(PRIMES)


def require(ok):
    if not ok:
        raise AssertionError("half-rough replay failed")


def candidate(n, a, strict=True):
    return all((2*p > a if strict else 2*p >= a) or (n-a) % p
               for p in PRIMES if p <= a)


def prefix(n, anchor, limit=CAP):
    selected, active = set(), [n] if anchor else []
    for a in range(1, min(n-1, limit) + 1):
        m = n-a
        if all(gcd(m, x) == 1 for x in active):
            selected.add(a)
            active.append(m)
    return selected


def audit(n):
    results = {}
    for anchor in (False, True):
        S = prefix(n, anchor)
        e = 1 if n % 2 else 0 if anchor else 2
        require(e == 0 or e in S)
        require((n-e) % 2 == 0)
        E = []
        for a in range(4, min(n-1, CAP) + 1):
            if not candidate(n,a):
                continue
            hit = a-e in IS_PRIME and (n-e) % (a-e) == 0
            require((a not in S) == hit)
            if hit:
                E.append(a)
        require((n-e) % prod(a-e for a in E) == 0)
        for L in (4, 11, 24, 100, 400, CAP+1):
            tail = [a for a in E if a >= L]
            require(sum((Q(1,a) for a in tail), Q()) <= Q(len(tail),L))
            require((L-e)**len(tail) <= n-e)
        results[anchor] = S
    if n % 2:
        require(not any(a >= 4 and candidate(n,a)
                        for a in results[True] ^ results[False]))


def main():
    # Both directions of failure of inclusion.
    require(5 in prefix(14,True) and 5 not in prefix(14,False))
    require(7 in prefix(14,False) and 7 not in prefix(14,True))
    require(candidate(14,5) and candidate(14,7))
    require(candidate(9,6,False) and not candidate(9,6) and 6 not in prefix(9,True))
    # The terminal mark 1 is a candidate and is always accepted.
    require(candidate(7,6) and 6 in prefix(7,True) and 6 in prefix(7,False))
    rng = Random(460)
    ns = [*range(4, 601), *(rng.randrange(4,10**15) for _ in range(200)),
          *(prod(p for p in PRIMES if p <= y) for y in PRIMES if 3 <= y <= 47)]
    for n in ns:
        audit(n)
    print(f"PASS: {len(ns)*2} strict greedy prefixes; two inclusion falsifiers, sharp boundary and reserve product controls")


if __name__ == "__main__":
    main()
