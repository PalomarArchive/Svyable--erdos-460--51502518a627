"""Exact independent replay of the distinct-cover bridge; not a Lean check."""
from fractions import Fraction
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def greedy(n):
    out = [0]
    for a in range(1,n):
        if all(gcd(n-a,n-b) == 1 for b in out):
            out.append(a)
    return out


def weight(xs):
    return sum((Fraction(1,a) for a in xs), Fraction())


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    cases = overlaps = 0
    for n in range(2,151):
        B = greedy(n)
        owners = {p: next(b for b in B if (n-b)%p == 0)
                  for p in range(2,n+1) if prime(p)}
        for D in sorted({0,1,min(2,n-1),(n-1)//2,n-1}):
            for V,R,P in [(1,0,2),(1,1,2),(2,2,3),(3,4,5)]:
                if R >= n:
                    continue
                S = [p for p in owners if P <= p < 2*P and any(
                    (v*n+s)%p == 0 or (v*n-s)%p == 0
                    for v in range(1,V+1) for s in range(R+1))]
                T = {a for a in range(1,D+1) if any(
                    owners[p] < a and (n-a)%p == 0 for p in S)}
                assert not T.intersection(B)
                hits = [owners[p]+k*p for p in S for k in range(1,D+1)]
                assert T.issubset(hits)
                assert weight(T) <= weight(hits)
                assert weight(hits) <= weight(range(1,D+1))*weight(S)
                if len(hits) > len(set(hits)):
                    overlaps += 1
                cases += 1
    # Boundary and null: p>D cannot hit a positive offset <=D.
    assert weight([]) == 0
    assert not any(b+k*11 <= 10 for b in (0,1,5) for k in range(1,11))
    # Falsifier: the later actual owner of 3 at n=8 is offset 5.
    # Offset 2 is rejected by the anchor, not by that later owner.
    assert 5 in greedy(8) and 2 not in greedy(8) and gcd(6,3) == 3
    assert 2 not in [5+k*3 for k in range(1,8)]
    # Perturbation: same selected prefix, different rough mask.
    def rough(n,a):
        return all((n-a)%p for p in range(2,a+1) if prime(p))
    assert [a for a in greedy(8) if 0<a<=5] == [1,3,5]
    assert [a for a in greedy(16) if 0<a<=5] == [1,3,5]
    assert rough(8,5) is False and rough(16,5) is True
    assert (cases,overlaps) == (2937,1090)
    print(f"PASS {cases} cover instances; {overlaps} overlapping instances; boundary, null, falsifier, perturbation")


if __name__ == "__main__":
    check()
