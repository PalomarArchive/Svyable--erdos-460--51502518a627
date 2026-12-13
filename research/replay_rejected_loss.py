"""Exact finite cross-checks of the CRT construction; no Lean output is used."""
from fractions import Fraction
from math import gcd, isqrt, prod


def check(condition):
    if not condition:
        raise AssertionError("rejected-loss regression")


def scale(p):
    k = p.bit_length() - 1
    return (1 << k) * k * (k + 1)


def primes(start, stop):
    return [p for p in range(start, stop)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def test(cutoff, stop):
    lo = cutoff + 32
    ps = primes(lo, stop)
    # Process increasing triples exactly as in the selection lemma.
    it = iter(ps)
    assignments = []
    residues = {2: 1, 3: 1}
    for p, q, r in zip(it, it, it):
        if r > 2 * p:
            continue
        b = (4 if r % 3 == 1 else 2) * r
        assignments.append((b, p, q, r))
        residues.update({p: b % p, q: b % q, r: 1})
    check(len({b for b, *_ in assignments}) == len(assignments))
    check(sum(Fraction(1,p) for p in ps) <= Fraction(6,lo) +
          6 * sum(Fraction(1,r) for *_,r in assignments))
    M = prod(residues)
    x = sum(a * (M // p) * pow(M // p, -1, p)
            for p, a in residues.items()) % M
    A = x + (cutoff + max(b for b, *_ in assignments) + 1) * M
    for j in (0, 1, 9):
        n = A + j * M
        for b, p, q, r in assignments:
            check(cutoff < b < n and gcd(n-b, n) == 1 and (n-b) % 2 == 1)
            check(gcd(n-b, n-1) % 3 == 0)
            check(all((n-b) % t == 0 and b+t < scale(t) for t in (p, q)))
            check(Fraction(1,b+p) + Fraction(1,b+q) - Fraction(1,b) >= Fraction(1,3*b))
    print(f'cutoff={cutoff}, centers={len(assignments)}, progression step bits={M.bit_length()}')


if __name__ == '__main__':
    check(scale(3) == 4 and scale(5) == 24)
    # A concrete center, an incompatible neighbor, and a perturbation of the endpoint.
    check(gcd(30085,30085-46) == 1 and gcd(30084,30085-46) % 3 == 0)
    check(gcd(30086-1,30086-46) % 3 != 0)
    check(gcd(30085-46,30085-52) > 1)
    test(0, 300)
    test(47, 800)
    test(1000, 2000)
