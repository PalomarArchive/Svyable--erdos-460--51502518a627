"""Exact finite falsifier/regression checks for CenteredRoughPrefixLimit.md.
Run: python3 research/check_centered_rough_prefix.py
Tests are not a proof or Lean certification.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod

def test_interval_variance():
    cases = 0
    for r in range(6):
        for ps in combinations([2, 3, 5, 7, 11], r):
            q = prod(ps)
            v = F(prod(p - 1 for p in ps), q)
            pref = [0]
            for i in range(q):
                pref.append(pref[-1] + (gcd(i, q) == 1))
            for L in sorted({0, 1, 2, 3, 5, 8, 13, q, max(1, q-1), q+1, 2*q+3}):
                t, b = divmod(L, q)
                def count(a):
                    end = a+b
                    rem = pref[end]-pref[a] if end <= q else pref[-1]-pref[a]+pref[end-q]
                    return t*pref[-1]+rem
                x = [count(a) for a in range(q)]
                assert F(sum(x),q) == L*v
                variance = F(sum(i*i for i in x),q)-(L*v)**2
                assert variance <= L*v*(1-v), (ps,L,variance)
                cases += 1
    print("exact interval variance cases:", cases)

def test_nonconsecutive_falsifier():
    values = [sum(gcd(x-a,2)==1 for a in (0,2)) for x in range(2)]
    variance = F(sum(v*v for v in values),2)-F(sum(values),2)**2
    assert variance == 1 and variance > F(1,2)
    print("nonconsecutive falsifier:", values, "variance", variance)

def test_parity_contrast():
    v, contrast = F(1), F(0)
    for a in range(2,101):
        if all(a%d for d in range(2,int(a**0.5)+1)):
            v *= F(a-1,a)
        contrast += 2*(-1)**a*v/a
        if a>=3:
            assert contrast >= F(5,18), (a,contrast)
    print("parity contrast checked: D=3..100")

if __name__ == "__main__":
    test_interval_variance()
    test_nonconsecutive_falsifier()
    test_parity_contrast()
