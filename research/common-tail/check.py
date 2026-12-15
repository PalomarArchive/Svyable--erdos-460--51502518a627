"""Independent complete anchored scans and exact arithmetic comparisons."""
from array import array
from fractions import Fraction as F
from math import gcd, isqrt, prod
from functools import lru_cache


def check(cond, *details):
    if not cond:
        raise RuntimeError(details)


@lru_cache(None)
def factors(m):
    return tuple(p for p in range(2, m+1) if m % p == 0 and
                 all(p % d for d in range(2, isqrt(p)+1)))


@lru_cache(None)
def scan(n):
    marks = [n]
    event, taken = [0], set(factors(n))
    for d in range(1, n):
        if all(gcd(n-d, m) == 1 for m in marks):
            marks.append(n-d)
        fs = factors(n-d)
        if taken.isdisjoint(fs):
            event.append(d)
            taken.update(fs)
    check([n-m for m in marks] == event, n)
    return tuple(event[1:])


def budget(A, Y, G, w):
    fees = sum(w(Y if p <= Y else G*p) for p in range(2, A) if factors(p) == (p,))
    rows = 0
    for t in range(1, A):
        f = factors(A-t)
        p = f[0] if f else None
        if t <= Y:
            if p is None or p > Y:
                rows += w(Y)
        elif p is None or p > t+Y:
            rows += w(t)-w(t+Y)
        elif p > Y and t < G*p:
            rows += w(t)
    return rows, fees


def scan_window(M):
    """Each retained mark claims all its primes. Each summand loses < 10^-15."""
    top=M+2
    div=array("I",range(top+1))
    for p in range(2,isqrt(top)+1):
        if div[p]==p:
            for q in range(p*p,top+1,p):
                div[q]=p
    for n in range(M-1,M+3):
        seen=bytearray(top+1)
        sum1=count=0
        for m in range(n,0,-1):
            j=m
            while j>1 and not seen[div[j]]:
                j//=div[j]
            if j>1:
                continue
            if m<n:
                sum1+=10**15//(n-m)
                count+=1
            j=m
            while j>1:
                seen[div[j]]=1
                j//=div[j]
        yield sum1, count


def controls():
    pairs = windows = wheels = 0
    unequal = unpaid = None
    for A in range(2, 151):
        for Y in sorted({1, min(3, A-1), max(A//3, 1), A-1}):
            for K in (None, 31):
                def w(d):
                    return F(1, d) if K is None else K//d
                values = [sum(w(d) for d in scan(A+s) if d > Y) for s in range(Y+1)]
                delta = max(values)-min(values)
                if delta and unequal is None:
                    unequal = (A, Y, delta)
                for G in (1, 2, 7):
                    e, fee = budget(A, Y, G, w)
                    check(delta <= e+fee, A, Y, G, K, values, e, fee)
                    if delta > e and unpaid is None and K is None:
                        unpaid = (A, Y, G, delta, e)
                    windows += 1
                    pairs += len(values)**2
    for Y in (3, 4, 5, 6, 7, 8, 9):
        Q = prod(p for p in range(2, Y+1) if factors(p) == (p,))
        for M in range(Q, 800, Q):
            if M-1 <= Y:
                continue
            A = M-1
            prefixes = [tuple(d for d in scan(A+s) if d <= Y) for s in range(4)]
            expected = [tuple(p-1 for p in range(2, Y+2) if factors(p) == (p,)),
                        (1,), (1, 2),
                        (1, 3)+tuple(p+2 for p in range(3, Y-1) if factors(p) == (p,))]
            check(prefixes == expected, M, Y, prefixes, expected)
            for G in (1, 3, 11):
                w = lambda d: F(1, d)
                B = sum(budget(A, Y, G, w))
                full = [sum(map(w, scan(A+s))) for s in range(4)]
                pre = [sum(map(w, v)) for v in prefixes]
                tail = [x-y for x, y in zip(full, pre)]
                check(max(tail)-min(tail) <= B, M, Y, tail)
                for s in (0, 3):
                    gain = sum(w(d) for d in range(1, Y+1) if 2 < d+1-s <= Y and
                               factors(d+1-s) == (d+1-s,))
                    for r in (1, 2):
                        check(full[r]+gain <= full[s]+F(3, 2)+B, M, Y, s, r)
                wheels += 1
    check(unequal is not None and unpaid is not None)
    print("windows", windows, "ordered pairs", pairs, "wheel budgets", wheels)
    print("nonidentical tails", unequal, "fees necessary in this bound", unpaid)
    for n in (30, 210):
        v = [sum(F(1, d) for d in scan(n+s)) for s in (-1, 0, 1, 2)]
        print("M", n, "full", [round(float(x), 7) for x in v])
        for i, (lower, count) in enumerate(scan_window(n)):
            exact = v[i]*10**15
            check(lower <= exact < lower + count, n, i)
    bounds = list(scan_window(510510))
    check(bounds == [(3348043505740387,42211), (2198951400490227,42209),
                     (2656418145976184,42209), (3125796735265812,42211)])
    check(bounds[0][0] - sum(bounds[1]) > 1149*10**12)
    check(bounds[3][0] - sum(bounds[2]) > 469*10**12)
    print("M 510510 scaled lower numerators and rounding allowances", bounds)
    print("PASS")


if __name__ == "__main__":
    controls()
