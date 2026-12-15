"""Independent exact arithmetic regression for periodic rough increment flux."""
import json
from math import gcd, isqrt, lcm, prod
MAX_D = 13
def require(ok, why):
    if not ok: raise AssertionError(why)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))
PRIMES = [p for p in range(2, MAX_D + 2) if prime(p)]
MODULUS = [1]
for a in range(1, MAX_D + 2):
    MODULUS.append(MODULUS[-1] * (a if prime(a) else 1))
def survives(x, a):
    return int(gcd(x - a, MODULUS[a]) == 1)
def div_exact(scale, denominator):
    require(scale % denominator == 0, ("inexact division", scale, denominator))
    return scale // denominator
def rough_prefix(x, d, scale):
    return sum(survives(x, a) * div_exact(scale, a) for a in range(1, d + 1))
def increment_prefix(x, d, scale):
    aging = sum(survives(x, a) * div_exact(scale, a * (a + 1)) for a in range(2, d + 1))
    expiry = sum(survives(x, p - 1) * div_exact(scale, p)
                 for p in PRIMES if p <= d and (x + 1) % p == 0)
    return div_exact(scale, 2) - aging - expiry
states = means = boundaries = intervals = negatives = 0
for d in range(1, MAX_D + 1):
    scale = lcm(*range(1, d + 2))
    period = MODULUS[d]
    total = 0
    for x in range(period):
        actual = increment_prefix(x, d, scale)
        expected = (rough_prefix(x + 1, d, scale) - rough_prefix(x, d, scale)
                    + survives(x, d) * div_exact(scale, d + 1))
        require(actual == expected, ("boundary flux", d, x))
        if d > 1:
            require(actual <= increment_prefix(x, d - 1, scale), ("monotonicity", d, x))
        total += actual
        states += 1
    phi = prod(p - 1 for p in PRIMES if p <= d)
    require(total == phi * div_exact(scale, d + 1), ("period mean", d, total))
    means += 1
    n = d + 1
    strict_jump = rough_prefix(n + 1, n, scale) - rough_prefix(n, n - 1, scale)
    require(increment_prefix(n, d, scale) == strict_jump, ("sharp boundary", d, n))
    boundaries += 1
    for start in sorted({0, 1, d, d + 1, period + 2}):
        for length in sorted({0, 1, 2, d, 2 * d + 3}):
            left = sum(increment_prefix(k, d, scale) for k in range(start, start + length))
            boundary_mass = sum(survives(k, d) * div_exact(scale, d + 1)
                                for k in range(start, start + length))
            right = rough_prefix(start + length, d, scale) - rough_prefix(start, d, scale) + boundary_mass
            require(left == right, ("interval", d, start, length))
            intervals += 1
    if d == 1:
        require(increment_prefix(0, d, scale) !=
                rough_prefix(1, d, scale) - rough_prefix(0, d, scale), "missing boundary")
        negatives += 1
    if d == 2:
        require(total != 0 and 6 * total == period * scale, "mean at D=2 is 1/6")
        negatives += 1
scale = lcm(*range(1, 7))
jump_at_five = rough_prefix(6, 5, scale) - rough_prefix(5, 4, scale)
require(jump_at_five == -11 * div_exact(scale, 20), "J(5)=-11/20")
negatives += 1
require(survives(1, 2) == 1, "periodic negative-translate control")
require((states, means, boundaries, intervals, negatives) == (35565, 13, 13, 311, 3),
        "unexpected coverage")
print(json.dumps(dict(status="PASS", max_D=MAX_D, periodic_states=states,
    exact_means=means, sharp_boundaries=boundaries, interval_checks=intervals,
    negative_controls=negatives, symmetric_falsifier="J(5)=-11/20"), sort_keys=True))
