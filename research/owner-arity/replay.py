#!/usr/bin/env python3
"""Independent exact replay: strict anchored scan; only fake scan skips offset 2."""
from fractions import Fraction
from math import gcd, prod, isqrt

def primes_to(B):
    return [p for p in range(2,B+1) if all(p%d for d in range(2,isqrt(p)+1))]

def scan_prefix(n,D,skip=False):
    assert 0 <= D < n
    selected=[0]
    for a in range(1,D+1):
        if skip and a==2:
            continue
        if all(gcd(n-a,a-b)==1 for b in selected):
            selected.append(a)
    return selected

def prime_factors(m):
    out=set()
    d=2
    while d*d<=m:
        if m%d==0:
            out.add(d)
            while m%d==0:
                m//=d
        d+=1
    if m>1:
        out.add(m)
    return out

def scan_by_primes(n,skip=False):
    owner={}
    selected=[]
    for m in range(n,0,-1):
        if skip and m==n-2:
            continue
        fs=prime_factors(m)
        if not any(p in owner for p in fs):
            selected.append(m)
            owner.update((p,m) for p in fs)
    return selected,owner

def full_replay(P,k):
    n=P+2
    actual,ao=scan_by_primes(n)
    fake,fo=scan_by_primes(n,True)
    assert actual==[n-a for a in scan_prefix(n,n-1)]
    assert fake==[n-a for a in scan_prefix(n,n-1,True)]
    assert P in actual and P not in fake
    assert fake[:2]==[n,n-1] and fake[-1]==1
    assert all(p in fo and p in ao for p in primes_to(n))
    violations=[]
    for m in range(2,n):
        if gcd(m,n)!=1:
            continue
        o={fo[p] for p in prime_factors(m)}
        if max(o)<m:
            violations.append((m,sorted(o,reverse=True)))
            assert len(o)>k
    assert len(violations)==1 and violations[0][0]==P
    assert len(violations[0][1])==k+1
    print(f'full n={n}: {k}-local passes; ({k+1})-local fails; hole and owners={violations[0]}')
    return actual,fake

def family_replay(B):
    ps=[p for p in primes_to(B) if p!=2]
    P=prod(ps)
    n=P+2
    assert B+2<n
    true=scan_prefix(n,B+2)
    fake=scan_prefix(n,B+2,True)
    assert true[:3]==[0,1,2] and fake[:2]==[0,1]
    for a in true[3:]:
        d=a-2
        assert d>=2 and d&(d-1)==0
    F=[p for p in ps if 2*p+2<=B]
    assert {2+2*p for p in F}<=set(fake)
    assert all((n-2-2*p)%p==0 for p in F)
    wt=sum((Fraction(1,a) for a in true if a),Fraction())
    wf=sum((Fraction(1,a) for a in fake if a),Fraction())
    forced=sum((Fraction(1,2+2*p) for p in F),Fraction())
    assert wt<=Fraction(5,2) and wf>=forced
    print(f'prefix B={B}: n_bits={n.bit_length()}, forced owners={len(F)}, true={float(wt):.9f}, fake={float(wf):.9f}, lower={float(forced):.9f}')

if __name__=='__main__':
    assert all(len(prime_factors(m))<=2 for m in range(3,105,2))
    assert prime_factors(105)=={3,5,7}
    full_replay(15,1)
    actual,fake=full_replay(105,2)
    assert actual==[107,106,105,103,101,97,89,83,79,73,71,67,61,59,47,43,41,37,31,29,23,19,17,13,11,1]
    assert fake==[107,106,103,101,99,97,95,91,89,83,79,73,71,67,61,59,47,43,41,37,31,29,23,17,1]
    full_replay(1155,3)
    for B in (10,14,24,40,100,200,500,1000,5000):
        family_replay(B)
    print('all exact assertions passed; prefix tests are NOT full-tail tests')
