"""Independent exact replay of the clean-room quarter-rough fanout construction."""
from fractions import Fraction
from math import gcd, isqrt, prod


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def prime(x):
    return x >= 2 and all(x % j for j in range(2, isqrt(x) + 1))


def primes(D):
    return [p for p in range(2, D + 1) if prime(p)]


def crt(ps, residues):
    x, M = 0, 1
    for p, r in zip(ps, residues):
        x += M * ((r - x) * pow(M, -1, p) % p)
        M *= p
    return x + M, M


def scan(n, D):
    B = [0]
    for a in range(1, D + 1):
        if all(gcd(n - a, n - b) == 1 for b in B):
            B.append(a)
    return B


def event_scan(n, D, ps):
    rows = [set() for _ in range(D + 1)]
    for p in ps:
        for a in range(n % p, D + 1, p):
            rows[a].add(p)
    used, B = set(), []
    for a, row in enumerate(rows):
        if not used.intersection(row):
            B.append(a)
            used.update(row)
    return B


def construct(b, Q, D):
    ps = primes(D)
    A = [b + 2*q for q in Q]
    check(prime(b) and 2 < b and D < 3*b, "edit prime")
    check(len(set(Q)) == len(Q), "distinct witness primes")
    check(all(prime(q) and b < 2*q and q < b for q in Q), "quarter range")
    check(max(A) <= D, "strict prefix")
    rs = []
    for p in ps:
        if p in Q:
            r = b % p
        elif p == b:
            r = 2
        else:
            r = next(r for r in range(p) if all(a % p != r for a in [b] + A))
        rs.append(r)
    new = rs.copy()
    new[ps.index(b)] = 0
    n, M = crt(ps, rs)
    m, M2 = crt(ps, new)
    check(M == M2 and M <= n < 2*M and M <= m < 2*M, "CRT height")
    check(D*D < min(n, m), "strict middle")
    check(n % 6 == m % 6 == 0, "wheel")
    check(all(n % p == m % p for p in ps if p != b), "single residue edit")
    C = {a for a in range(1, D + 1) if gcd(n, a) == 1}
    C2 = {a for a in range(1, D + 1) if gcd(m, a) == 1}
    check(C2 == C - {b}, "pure candidate deletion")
    for endpoint in (n, m):
        check(sum(a % b == endpoint % b for a in range(1, D + 1, 2)) <= 1,
              "edited prime has no positive odd collision")
    B, B2 = scan(n, D), scan(m, D)
    check(B == event_scan(n, D, ps) and B2 == event_scan(m, D, ps), "independent scans")
    check(b in B and b not in B2, "owner selected/deleted")
    check(all(a not in B and a in B2 for a in A), "actual target switch")
    for a, q in zip(A, Q):
        for endpoint in (n, m):
            check([p for p in ps if (endpoint-a) % p == 0] == [q], "only small factor")
        check(a < 4*q and 2*b < a, "quarter geometry")
        witnesses = [(c, gcd(n-a, n-c)) for c in B if c < a and gcd(n-a, n-c) > 1]
        check([c for c, g in witnesses] == [b], "unique actual blocker")
        check(witnesses[0][1] % q == 0, "witness prime")
    gain = sum((Fraction(1, a) for a in A), Fraction())
    check(3*b*gain > len(Q), "unbounded reciprocal amplification inequality")
    return n, m, B, B2, gain, M


def find(K):
    W = prod(primes(max(3, K+1)))
    b = W + 1
    while True:
        if prime(b):
            Q = [q for q in range(b//2+1, b) if q % 3 == 2 and prime(q)
                 and all(q % p == 1 for p in primes(max(3, K+1)) if p != 3)]
            if len(Q) >= K:
                return b, Q[:K]
        b += W


def main():
    b, Q, D = 31, [17, 23, 29], 89
    n, m, B, B2, gain, M = construct(b, Q, D)
    check(n == 39666130019598707786841932134385868, "old endpoint")
    check(m == 25098191437967563766120634894843678, "new endpoint")
    check(B == [0,1,5,7,11,13,17,25,31,49,55], "old trace")
    check(B2 == [0,1,5,7,11,13,17,25,49,55,65,77,89], "new trace")
    check(gain-Fraction(1,31) == Fraction(101488,13808795), "net prefix gain")
    print("fixed witness:", b, Q, D, "gain/deleted =", gain*b)
    for K in range(1, 6):
        b, Q = find(K)
        D = 3*b-1
        n, m, B, B2, gain, M = construct(b, Q, D)
        print("K =", K, "b =", b, "Q =", Q, "D =", D, "height bits =", M.bit_length(),
              "gain/deleted >=", float(gain*b), "added =", len(set(B2)-set(B)))
    print("PASS")


if __name__ == "__main__":
    main()
