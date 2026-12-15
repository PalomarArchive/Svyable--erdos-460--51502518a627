"""Independent exact CRT fibre controls for simultaneous terminal elimination."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def primes(D):
    return [p for p in range(2, D+1)
            if all(p % q for q in range(2, isqrt(p)+1))]


def selected(n, D):
    out = [0]
    for d in range(1, D+1):
        if all(gcd(n-d, n-a) == 1 for a in out):
            out.append(d)
    return set(out[1:])


def representative(ps, residues, D):
    a, M = 0, 1
    for p in ps:
        a += M*((residues[p]-a)*pow(M, -1, p) % p)
        M *= p
    return a + M*((D-a)//M+1)


def weight(S):
    return sum((Fraction(1, d) for d in S), Fraction(0))


def run():
    fibres = cases = changes = multi = active = 0
    for D in range(3, 42):
        ps = primes(D)
        for q in (3, 5, 7, 11):
            if q>D+1:
                continue
            T = {p for p in ps if p%2 and 2*p>D and D<p+2*q}
            if not T:
                continue
            free = sorted(p for p in T if p>=q)
            P = prod(p for p in ps if p<q)
            for i in range(1, 7):
                seed = P*(D+i)
                fixed = {p: seed%p for p in ps}
                base = fixed | {p: 0 for p in T}
                ref = base | {p: 1 for p in free}
                b = representative(ps, base, D)
                m = representative(ps, ref, D)
                B = selected(b, D)
                C = selected(m, D)
                require(B==C-T, ("zero reference",D,q,seed,B,C))
                require(not (B&T), ("zero terminal",D,q,B))
                fibres += 1
                active += len(C&T)
                for vals in product(range(3), repeat=len(free)):
                    r = base | dict(zip(free, vals))
                    n = representative(ps,r,D)
                    S = selected(n,D)
                    expected = B | {p for p in C&T if r[p]!=0}
                    require(n>D and n%2==0 and n%P==0,
                            ("endpoint",D,q,n))
                    require(S==expected, ("factorization",D,q,n,S,expected))
                    require(B<=S<=C, ("inclusion",D,q,n))
                    require(weight(S)==weight(B)+sum((Fraction(1,p) for p in C&T if r[p]), Fraction(0)), ("weight",D,q,n))
                    cases += 1
                    changes += S!=C
                    multi += len(S^C)>=2
    require(multi>0, "must exercise simultaneous changes")
    print(f"PASS {fibres} fixed fibres, {cases} exact endpoint controls, "
          f"{changes} changed prefixes, {multi} multi-bit changes, "
          f"{active} active reference terminal bits")


if __name__ == "__main__":
    run()
