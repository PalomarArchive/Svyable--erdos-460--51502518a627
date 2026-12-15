"""Exact finite replay and falsifiers; not a proof of an infinite theorem."""
from fractions import Fraction as F
from math import lcm, prod

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, int(p ** .5) + 1))]

def density(a):
    return prod((1 - F(1, p) for p in primes(a)), start=F(1))

def correlation(ps, h):
    return prod((F(p, p - 1) if h % p == 0 else 1 - F(1, (p - 1) ** 2)
                 for p in ps), start=F(1))

def prefix_replay():
    count = 0
    for a in range(2, 20):
        ps, total = primes(a), F(0)
        for h in range(1, 1001):
            total += correlation(ps, h)
            require(total <= h, ("prefix", a, h, total))
            count += 1
    require(correlation([], 0) == 1, "empty prime family")
    require(correlation([2], 1) == 0, "odd parity")
    require(correlation([2], 2) == 2, "even parity")
    require(correlation([2], 0) > 1, "zero-gap falsifier")
    return count

def residue_replay():
    tails = pairs = outcomes = 0
    for y in (0, 1, 2, 3, 5, 7, 11, 13):
        ps = [primes(a) for a in range(y + 1)]
        q = prod(ps[y])
        means = [density(a) for a in range(y + 1)]
        scale = q * lcm(*range(1, y + 1))
        center = [0] + [int(scale * means[a] / a) for a in range(1, y + 1)]
        require(all(F(center[a], scale) == means[a] / a
                    for a in range(1, y + 1)), "integer scale")
        marg = [0] * (y + 1)
        joint = [[0] * (y + 1) for _ in range(y + 1)]
        squares = [0] * (y + 1)
        for n in range(q):
            bits = [0] + [int(all((n - a) % p for p in ps[a]))
                          for a in range(1, y + 1)]
            value = 0
            for a in range(y, 0, -1):
                marg[a] += bits[a]
                value += (scale // a) * bits[a] - center[a]
                squares[a - 1] += value * value
                for b in range(a, y + 1):
                    joint[a][b] += bits[a] * bits[b]
            outcomes += 1
        for a in range(1, y + 1):
            require(F(marg[a], q) == means[a], ("marginal", y, a))
            for b in range(a, y + 1):
                require(F(joint[a][b], q) ==
                        means[a] * means[b] * correlation(ps[a], b - a),
                        ("joint", y, a, b))
                pairs += 1
        for k in range(y + 1):
            variance = F(squares[k], q * scale * scale)
            diagonal = sum((means[a] * (1 - means[a]) / (a * a)
                            for a in range(k + 1, y + 1)), start=F(0))
            require(variance <= diagonal, ("tail", y, k, variance, diagonal))
            if k:
                require(variance <= F(1, k), ("tail bound", y, k))
            tails += 1
    return tails, pairs, outcomes

def falsifiers():
    vals = []
    for n in range(6):
        j2 = int(n % 2 != 0)
        j4 = int(n % 2 != 0 and (n - 4) % 3 != 0)
        vals.append((F(j2) - F(1, 2)) / 2 + (F(j4) - F(1, 3)) / 4)
    variance = sum((z * z for z in vals), start=F(0)) / 6
    diag = F(1, 2) * F(1, 2) / 4 + F(1, 3) * F(2, 3) / 16
    require((variance, diag, variance - diag) ==
            (F(17, 144), F(11, 144), F(1, 24)), "sparse weight falsifier")
    require(correlation([2], 2) - 1 == 1, "pairwise negativity falsifier")
    require(sum((correlation([2, 2], h) for h in (1, 2)), start=F(0)) == 4,
            "repeated modulus falsifier")
    require(sum((correlation([2, 4], h) for h in range(1, 5)), start=F(0)) ==
            F(40, 9), "overlapping moduli falsifier")
    require(0 * (correlation([2], 1) - 1) +
            1 * (correlation([2], 2) - 1) == 1, "increasing weight falsifier")
    require(-1 * (correlation([2], 1) - 1) == 1, "negative weight falsifier")

def general_weight_replay():
    from itertools import product
    count = 0
    families = ((), (2,), (3,), (2, 5), (3, 7), (2, 3, 5))
    weights = (lambda a: F(0), lambda a: F(1), lambda a: F(1, max(a, 1)),
               lambda a: F(1, 2 ** a), lambda a: F(int(a <= 3)))
    y = 8
    for ps in families:
        residues = tuple(product(*(range(p) for p in ps)))
        rho = [prod((1 - F(1, p) for p in ps if p <= a), start=F(1))
               for a in range(y + 1)]
        bits = [[int(all(r != a % p for p, r in zip(ps, x) if p <= a))
                 for a in range(y + 1)] for x in residues]
        for weight in weights:
            for k in range(y + 1):
                for length in range(y - k + 1):
                    offsets = range(k + 1, k + length + 1)
                    values = [sum((weight(a) * (row[a] - rho[a]) for a in offsets),
                                  start=F(0)) for row in bits]
                    moment = sum((v * v for v in values), start=F(0)) / len(residues)
                    diagonal = sum((weight(a) ** 2 * rho[a] * (1 - rho[a])
                                    for a in offsets), start=F(0))
                    require(moment <= diagonal, ("general weights", ps, k, length))
                    count += 1
    for y in (2, 3, 5, 7, 11, 13):
        ps = primes(y)
        require(all(not all(0 != a % p for p in ps if p <= a)
                    for a in range(2, y + 1)), ("zero residue", y))
    return count

if __name__ == "__main__":
    count = prefix_replay()
    tails, pairs, outcomes = residue_replay()
    falsifiers()
    general = general_weight_replay()
    print(f"PASS: {count} exact prefix checks; {tails} complete-period tails; "
          f"{pairs} exact joint counts; {outcomes} residue assignments; "
          "parity, empty-boundary, sparse-weight, overlapping-modulus, "
          f"increasing-weight and negative-weight falsifiers; {general} general-weight interval tests.")
