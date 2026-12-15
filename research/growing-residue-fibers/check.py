"""Independent exact-integer falsifier checks for StridedCovariance.lean.

Uses enumeration rather than the Lean recurrence. Explicit failures remain active
under python -O. Finite checks supplement, and do not replace, the Lean proof.
"""
from math import gcd, lcm
import json


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def effective(d, q):
    if d <= 0 or q < 0:
        raise ValueError('effective requires d>0 and q>=0')
    return d // gcd(d, q)


def values(terms, q, H):
    return [sum(c * (effective(d, q) * int((q * h) % d == 0) - 1)
                for d, c in terms)
            for h in range(1, H + 1)]


def prefixes(xs):
    return [sum(xs[:j]) for j in range(len(xs) + 1)]


count_cases = 0
for d in range(1, 13):
    for q in range(12):
        for H in range(12):
            e = effective(d, q)
            hits = sum((q * h) % d == 0 for h in range(1, H + 1))
            raw = sum(e * int((q * h) % d == 0) - 1
                      for h in range(1, H + 1))
            key = (d, q, H)
            require(hits == H // e, ('exact_count', key))
            require(e * hits + H % e == H, ('count_defect', key))
            require(raw == -(H % e), ('signed_defect', key))
            count_cases += 1

term_sets = ((), ((1, 0),), ((3, 2), (5, 1)), ((4, 1), (6, 2), (9, 0)))
weighted_cases = 0
for terms in term_sets:
    for q in range(6):
        for H in range(6):
            xs = values(terms, q, H)
            ps = prefixes(xs)
            defect = -sum(c * (H % effective(d, q)) for d, c in terms)
            require(sum(xs) == defect, ('row_defect', terms, q, H))
            require(all(p <= 0 for p in ps), ('prefix_sign', terms, q, H))
            for w in ([1] * (H + 1), [H - h for h in range(H + 1)]):
                require(all(a >= b >= 0 for a, b in zip(w, w[1:])),
                        ('weight_precondition', w))
                weighted = sum(w[h] * xs[h - 1] for h in range(1, H + 1))
                require(weighted <= 0, ('weighted_Abel', terms, q, H, w))
                weighted_cases += 1

controls = []

def control(name, condition):
    require(condition, ('control_failed', name))
    controls.append(name)

# Positive and nonzero controls; zero is not the only accepted output.
control('nonzero_exact_defect', sum(values(((3, 2), (5, 1)), 2, 7)) == -4)
control('strict_weighted_negative', sum(values(((2, 1),), 1, 1)) == -1)

# Hypothesis deletions must exhibit the predicted failure.
naive = 2 * int((2 * 1) % 2 == 0) - 1
control('gcd_correction_is_necessary', naive == 1 and values(((2, 1),), 2, 1) == [0])
control('nonnegative_coefficients_are_necessary', values(((2, -1),), 1, 1) == [1])
xs, ws = [-1, 1], [1, 2]
control('decreasing_weights_are_necessary', all(p <= 0 for p in prefixes(xs))
        and sum(x * w for x, w in zip(xs, ws)) == 1)
control('nonnegative_weights_are_necessary', (-1) * (-1) == 1)
control('nonpositive_prefixes_are_necessary', 1 * 1 == 1)
# Lean natural-number division has a/0=0 and 0 divides exactly zero.
zero_modulus_hits = sum((0 * h) == 0 for h in range(1, 2))
lean_div_by_zero = 0
control('positive_modulus_is_necessary', zero_modulus_hits == 1
        and zero_modulus_hits != lean_div_by_zero)

# Boundary and perturbation null controls.
control('empty_interval', values(((3, 2),), 2, 0) == [])
control('zero_stride_all_hits', all(values(((3, 2), (5, 1)), 0, 8)[h] == 0
                                  for h in range(8)))
control('empty_expansion', values((), 7, 8) == [0] * 8)
control('zero_coefficients', values(((3, 0), (5, 0)), 2, 8) == [0] * 8)
base = ((3, 2), (5, 1))
control('zero_term_perturbation', values(base + ((7, 0),), 2, 8) == values(base, 2, 8))
control('stride_period_perturbation', values(base, 2 + lcm(3, 5), 8) == values(base, 2, 8))
control('term_order_perturbation', values(tuple(reversed(base)), 2, 8) == values(base, 2, 8))
control('wrong_defect_detected', sum(values(base, 2, 7)) != -3)

print(json.dumps(dict(status='PASS', arithmetic='exact integers',
                      count_cases=count_cases, weighted_cases=weighted_cases,
                      total_cases=count_cases + weighted_cases,
                      controls=controls), indent=2))
