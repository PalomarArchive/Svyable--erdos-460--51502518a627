"""Exact rational tests for the finite bracketing and normalized sieve-row kernels."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def mean(w, f):
    return sum((p * x for p, x in zip(w, f)), Q(0))


def variance(w, f):
    mu = mean(w, f)
    return mean(w, [(x - mu) ** 2 for x in f])


def bracket(w, lower, target, upper):
    check(sum(w) == 1 and min(w) >= 0, "invalid finite probability law")
    check(all(l <= t <= u for l, t, u in zip(lower, target, upper)), "invalid bracket")
    ml, mt, mu = (mean(w, f) for f in (lower, target, upper))
    vl, vt, vu = (variance(w, f) for f in (lower, target, upper))
    check(vt <= vl + vu + 2 * (mt - ml) * (mu - mt), "mean-product bound")
    check(vt <= vl + vu + (mu - ml) ** 2 / 2, "endpoint bound")
    check(vt >= 0, "variance nonnegative")
    for c in (Q(-3), Q(0), Q(7, 3)):
        check(mean(w, [(x-c)**2 for x in target]) == vt + (mt-c)**2, "centering")


def test_bracketing():
    triples = [(Q(l), Q(t), Q(u)) for l in range(-2, 3)
               for t in range(l, 3) for u in range(t, 3)]
    cases = 0
    for p in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
        for first, second in product(triples, repeat=2):
            lower, target, upper = map(tuple, zip(first, second))
            bracket((p, 1-p), lower, target, upper)
            cases += 1
    rng = Random(460)
    for _ in range(300):
        raw = [rng.randrange(6) for _ in range(4)]
        if sum(raw) == 0:
            raw[0] = 1
        w = [Q(x, sum(raw)) for x in raw]
        lower, target, upper = map(tuple, zip(*(rng.choice(triples) for _ in range(4))))
        bracket(w, lower, target, upper)
        cases += 1
    w = (Q(1, 2), Q(1, 2))
    lower, target, upper = (Q(-1), Q(0)), (Q(-1), Q(1)), (Q(0), Q(1))
    vt = variance(w, target)
    endpoints = variance(w, lower) + variance(w, upper)
    gap2 = (mean(w, upper)-mean(w, lower))**2
    check(vt == endpoints + gap2/2, "sharp positive equality")
    check(vt > endpoints + Q(49, 100)*gap2, "smaller coefficient falsifier")
    # Removing positivity of probability weights invalidates the bound.
    signed = (Q(2), Q(-1))
    lo, zero = (Q(-1), Q(-10)), (Q(0), Q(0))
    check(variance(signed, zero) >
          variance(signed, lo)+(mean(signed, zero)-mean(signed, lo))**2/2,
          "signed-mass falsifier")
    # Removing normalization invalidates the centering identity.
    check(variance((Q(2),), (Q(1),)) !=
          mean((Q(2),), (Q(1),))-mean((Q(2),), (Q(1),))**2,
          "unnormalized-mass falsifier")
    print("PASS:", cases, "finite rational bracketing laws; sharpness and two hypothesis falsifiers")


def spectrum(primes):
    result = {1: Q(1)}
    for p in primes:
        a, b = 1-Q(1, (p-1)**2), Q(p, (p-1)**2)
        out = {}
        for d, c in result.items():
            out[d] = out.get(d, Q(0)) + c*a
            out[d*p] = out.get(d*p, Q(0)) + c*b
        result = {d: c for d, c in out.items() if c}
    return result


def kernel(spec, gap):
    return sum((c for d, c in spec.items() if gap % d == 0), Q(0))


def test_sieve_rows():
    weights = [lambda j: Q(1), lambda j: Q(0), lambda j: Q(1, j+1),
               lambda j: Q(1, (j+1)**2), lambda j: Q(1, 2**j)]
    cases = 0
    for size in range(5):
        for primes in combinations((2, 3, 5, 7), size):
            spec = spectrum(primes)
            check(all(d > 0 and c >= 0 for d, c in spec.items()), "positive spectrum")
            check(sum((c/d for d, c in spec.items()), Q(0)) == 1, "exact mass")
            for w in weights:
                for i in range(4):
                    for h in range(10):
                        expanded = sum((w(i)*w(i+t)*kernel(spec, t) for t in range(1, h+1)), Q(0))
                        swapped = sum((c*sum((w(i)*w(i+j*d) for j in range(1, h//d+1)), Q(0))
                                       for d, c in spec.items()), Q(0))
                        row = sum((w(i)*w(i+t)*(kernel(spec, t)-1) for t in range(1, h+1)), Q(0))
                        check(expanded == swapped, "divisor-row interchange")
                        check(row <= 0, "normalized complete row")
                        cases += 1
    spec = spectrum((2,))
    check(spec == {2: Q(2)}, "parity zero-base factor retained")
    check(kernel(spec, 2)-1 == 1, "individual covariance can be positive")
    check(sum(kernel(spec, t)-1 for t in (1, 2)) == 0, "complete row equality")
    check(sum(kernel(spec, t)-1 for t in (2,)) > 0, "nonconsecutive-row falsifier")
    check(0*(kernel(spec, 1)-1)+1*(kernel(spec, 2)-1) > 0, "nonmonotone weights falsifier")
    check(sum(kernel({2: Q(4)}, t)-1 for t in (1, 2)) > 0, "unnormalized spectrum falsifier")
    print("PASS:", cases, "exact divisor rows; parity, boundary, and three hypothesis falsifiers")


if __name__ == "__main__":
    test_bracketing()
    test_sieve_rows()
