"""Exact inactive-residue/CRT controls; NO pointwise asymptotic claim.

Runs separate strict anchored/unanchored scans at identical n. The
finite scaled n^1/4 split is NOT PR95's asymptotic cutoff L(n).
"""
from fractions import Fraction
from math import gcd, isqrt, log


def prime_factors(m):
    assert m >= 1
    fs = []
    d = 2
    while d * d <= m:
        while m % d == 0:
            fs.append(d)
            m //= d
        d += 1
    if m > 1:
        fs.append(m)
    return fs


def prime(m):
    return m >= 2 and prime_factors(m) == [m]


def deep(n, F, q):
    assert 0 < q < n
    ps = prime_factors(n-q)
    return not ps or min(ps) > F*q


def hit(n, F, q, p):
    assert 0 < q < n
    return (prime(p) and p <= F*q and (n-q) % p == 0
            and n % p != 0 and p != q)


def exact_cover_check():
    cases = small = high = parity = 0
    for n in list(range(3, 450)) + [210, 2310, 30030, 510510]:
        D = isqrt(n-1)
        for F in {1, 2, max(1, int(log(n))), 7}:
            for Q in {2, 3, 5, max(2, D//4), max(2, D//2)}:
                high_owner = {}
                for q in range(Q+1, min(2*Q, n-1)+1):
                    if not prime(q) or n % q == 0:
                        continue
                    witnesses = [p for p in set(prime_factors(n-q))
                                 if hit(n,F,q,p)]
                    require = not deep(n,F,q)
                    assert require == bool(witnesses), (
                        'iff-inactive-hit',n,F,Q,q,witnesses)
                    if not require:
                        continue
                    cases += 1
                    if any(p < Q for p in witnesses):
                        small += 1
                    if any(p >= Q for p in witnesses):
                        high += 1
                    for p in witnesses:
                        assert n % p == q % p, ('same-residue',n,F,Q,q,p)
                        if q < p:
                            assert n % p == q, ('least-positive-residue',n,F,Q,q,p)
                        if p >= Q:
                            prev = high_owner.get(p)
                            assert prev is None or prev == q, (
                                'large-factor-reuse',n,F,Q,q,p,prev)
                            high_owner[p] = q
                    if n % 2 == 1 and q >= 3 and q % 2 == 1:
                        parity += 1
                        assert not deep(n,F,q)
    assert cases > 150 and small > 100 and high > 50 and parity > 30
    print('PASS exact prime-offset inactive hits:',cases,
          'small:',small,'high:',high,'odd-anchor parity:',parity)


def adversarial_falsifiers():
    # A small inactive p=3 covers two different PRIME offsets in (10,20].
    assert prime(11) and prime(17) and hit(20,1,11,3) and hit(20,1,17,3)
    assert 3 < 10 and 10 < 11 < 17 <= 20
    # Q = 17*19*23 exceeds n=30, even though the congruences are
    # genuine prime-to-prime hits with q<p at the SAME n.
    pairs = [(13,17),(11,19),(7,23)]
    assert all(prime(q) and prime(p) and hit(30,4,q,p) and q<p
               for q,p in pairs)
    assert 17*19*23 > 30 and len({30%p for _,p in pairs}) == 3
    # Sharp boundary: an exact p=F*q is *not* deep.
    assert not deep(8,7,1) and deep(8,6,1)
    # n-a=1 is always deep and a=n is never a legal offset.
    assert deep(2,100,1)
    # p=q cannot be an inactive hit under q∤n.
    assert all(not hit(20,1,q,q) for q in (3,5,7,11,17))
    # Parity is a genuine obstacle to a uniform prime-AP lower bound.
    assert all(not deep(31,1,q) for q in range(3,31,2))
    print('PASS CRT-height>n, small-factor reuse, cutoff, unit and parity falsifiers')


def selected_prefix(n,A,anchored):
    marks=[n] if anchored else []
    selected=set()
    for a in range(1,A):
        m=n-a
        if m < 1:
            continue
        if all(gcd(m,t)==1 for t in marks):
            marks.append(m)
            selected.add(a)
    return selected


def joint_scaled(n,anchored):
    D=isqrt(n-1)
    A=isqrt(D)+1
    F=max(1,int(log(n)))
    s=selected_prefix(n,A,anchored)
    low=sum((Fraction(1,a) for a in s if 2<=a<A), Fraction())
    deepmass=sum((Fraction(1,a) for a in range(A,D+1)
                  if deep(n,F,a)), Fraction())
    return low, deepmass,low+deepmass


def check_minima():
    assert selected_prefix(4,3,True) != selected_prefix(4,3,False)
    for n in (30,210,2310,30030,510510):
        for anchored in (True,False):
            l,d,j=joint_scaled(n,anchored)
            assert j==l+d and l>=0 and d>=0
        print('scaled witness',n,'anchored joint:',
              round(float(joint_scaled(n,True)[2]),6),
              'unanchored joint:',round(float(joint_scaled(n,False)[2]),6))
    cases=range(30030,31030)
    vals=[(joint_scaled(n,True)[2], n) for n in cases]
    minimum=min(vals)
    assert minimum[1]==30030, ('scaled-window-minimum',minimum)
    assert minimum[0]==joint_scaled(minimum[1],True)[2]
    # Minima of the two components need not occur at the same n.
    low_min=min((joint_scaled(n,True)[0],n) for n in cases)
    deep_min=min((joint_scaled(n,True)[1],n) for n in cases)
    assert minimum[0]>=min(x[0] for x in vals)
    tradeoff=joint_scaled(deep_min[1],True)
    assert tradeoff[2] == tradeoff[0]+tradeoff[1]
    print('PASS exact scaled window [30030,31030): joint min',
          minimum[1],round(float(minimum[0]),6),
          'low min',low_min[1],round(float(low_min[0]),6),
          'deep min',deep_min[1],round(float(deep_min[0]),6),
          'low paid at deep min',round(float(tradeoff[0]),6),
          'joint at deep min',round(float(tradeoff[2]),6))
    print('WARNING scaled cutoff A=isqrt(D)+1 is NOT the PR95 asymptotic cutoff L')


def main():
    exact_cover_check()
    adversarial_falsifiers()
    check_minima()


if __name__=='__main__':
    main()
