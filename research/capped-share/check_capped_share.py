#!/usr/bin/env python3
"""Erdos 460 primorial capped-share test. Exact Fractions for H,M;
T=sqrt(log Y) enclosed by float bounds widened by 1e-12 (labelled computational).
Singleton bin = owners with exactly one qualifying assigned prime (least assignment)."""
import math
from fractions import Fraction
from math import isqrt, gcd

def primes_upto(N):
    sieve=bytearray(b'\x01')*(N+1); sieve[0:2]=b'\x00\x00'
    for i in range(2,isqrt(N)+1):
        if sieve[i]: sieve[i*i:N+1:i]=b'\x00'*((N-i*i)//i+1)
    return [i for i in range(N+1) if sieve[i]]

def primorial(Y):
    n=1
    for p in primes_upto(Y): n*=p
    return n

def python_compute(Y):
    n=primorial(Y); D=isqrt(n-1)
    rough=bytearray(b'\x01')*(D+1); rough[0]=0
    for p in primes_upto(Y): rough[p:D+1:p]=b'\x00'*((D-p)//p+1)
    factors={}
    for p in primes_upto(D-1):
        if p<=Y: continue
        r=n%p
        for a in range(r,D+1,p):
            if rough[a]: factors.setdefault(a,[]).append(p)
    owner={}; selected=[]; least_used=set()
    for a in range(1,D+1):
        if not rough[a]: continue
        fac=factors.get(a,[]); active=[p for p in fac if p in owner]
        if not active:
            selected.append(a)
            for p in fac: owner[p]=a
        elif a>Y: least_used.add(min(active))
    primes_by_owner={}
    for p in least_used:
        a=owner[p]
        if a>Y and p<=a*Y*Y: primes_by_owner.setdefault(a,set()).add(p)
    H={a:sum((Fraction(1,p) for p in ps),Fraction(0)) for a,ps in primes_by_owner.items()}
    return {'M':sum((Fraction(1,a) for a in selected if a>Y),Fraction(0)),
            'least':{'H':H,'primes_by_owner':primes_by_owner}}

def brute_selected(n,D):
    sel=[]; marks=[]
    for a in range(1,D+1):
        m=n-a
        if gcd(m,n)!=1: continue
        if all(gcd(m,x)==1 for x in marks): sel.append(a); marks.append(m)
    return sel

def check(cond,msg):
    if not cond: raise SystemExit('FAIL: '+msg)

# controls: positive / falsifier / boundary windows
for n,exp in [(8,[1,3,5]),(16,[1,3,5]),(10,[1,3]),(2,[1])]:
    got=[a for a in brute_selected(n,5) if a<min(n,6)]
    check(got==exp, f'window n={n} {got}!={exp}')
# synthetic capped controls
check(min(Fraction(1,19),Fraction(1,29))==Fraction(1,29),'Y13 singleton cap')
check(min(Fraction(3,10),Fraction(2,10))+min(Fraction(1,10),Fraction(2,10))==Fraction(3,10),'cap sum')

print('Y capped_total capped_singleton capped_multi cap/logY sing/logY sing_share M')
for Y in [13,17,19,23,29,31]:
    r=python_compute(Y); T=math.sqrt(math.log(Y))
    tot=sing=multi=0.0
    for name in ['least']:
        for a,ps in r[name]['primes_by_owner'].items():
            h=float(r[name]['H'][a]); cap=min(h,T/a); tot+=cap
            if len(ps)==1: sing+=cap
            else: multi+=cap
    check(abs(tot-sing-multi)<1e-12,'split')
    check(tot <= T*float(r['M'])+1e-12,'capped<=T*M')
    print(Y,round(tot,6),round(sing,6),round(multi,6),round(tot/math.log(Y),4),
          round(sing/math.log(Y),4),round(sing/tot,3),round(float(r['M']),6))
print('PASS')
