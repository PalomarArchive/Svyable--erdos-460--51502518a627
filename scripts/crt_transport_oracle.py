from itertools import combinations, product
from math import prod
from fractions import Fraction


def run():
    prime_pool = (2, 3, 5, 7)
    spaces = vectors = tests = 0
    for k in range(len(prime_pool) + 1):
        for q in combinations(prime_pool, k):
            m = prod(q)
            universe = set(product(*(range(p) for p in q)))
            r = lambda n: tuple(n % p for p in q)
            mapping = {r(n): n for n in range(m)}
            assert len(mapping) == m and set(mapping) == universe
            assert all(r(n+m) == r(n) for n in range(m))
            spaces += 1
            vectors += m
            for d in range(6):
                for e in range(d, 6):
                    for a in product((False, True), repeat=k):
                        for b in product((False, True), repeat=k):
                            allowed = {x for x in universe if all(
                                (not aa or v != d % p) and (not bb or v != e % p)
                                for p, v, aa, bb in zip(q, x, a, b))}
                            exact = sum(r(n) in allowed for n in range(m))
                            assert exact == len(allowed)
                            marginal_a = prod(Fraction(p-1, p) if aa else 1 for p, aa in zip(q, a))
                            marginal_b = prod(Fraction(p-1, p) if bb else 1 for p, bb in zip(q, b))
                            bonus = prod(Fraction(p, p-1) for p in q if (e-d) % p == 0)
                            assert Fraction(exact, m) <= marginal_a * marginal_b * bonus
                            assert sum(r(n) in allowed for n in range(2*m)) == 2*exact
                            for n in (0, m-1, m+1, 2*m+3):
                                count = sum(r(i) in allowed for i in range(n))
                                assert abs(count - Fraction(n*exact, m)) <= m
                            tests += 1
    print(f'PASS: {spaces} prime spaces, {vectors} representatives, {tests} activated pair events')


if __name__ == '__main__':
    run()
