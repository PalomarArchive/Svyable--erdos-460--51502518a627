#!/usr/bin/env python3
"""Exact regression, no floating point, checks survive python -O."""
from fractions import Fraction
from math import gcd, isqrt, prod
from itertools import product

def check(condition, message):
    if not condition:
        raise AssertionError(message)

def primes_upto(x):
    return [i for i in range(2,x+1) if all(i%j for j in range(2,isqrt(i)+1))]

def q_of(n):
    p=2
    while True:
        if all(p%j for j in range(2,isqrt(p)+1)) and n%p:
            return p
        p+=1

def gcd_scan(n,D):
    out=[]
    for a in range(1,min(D,n-1)+1):
        if gcd(n,a)==1 and all(gcd(n-a,n-b)==1 for b in out):
            out.append(a)
    return out

def prime_scan(n,D):
    ps=primes_upto(D)
    used={p for p in ps if n%p==0}
    out=[]
    for a in range(1,min(D,n-1)+1):
        factors={p for p in ps if (n-a)%p==0}
        if not used.intersection(factors):
            out.append(a)
            used.update(factors)
    return out

def window(n,q):
    ps=primes_upto(3*q)
    P=[p for p in ps if q<=p<2*q and n%p]
    T=[p for p in ps if 2*q<p<3*q and n%p]
    R=[(p-1)//2 for p in T if (p-1)%2==0 and
       (p-1)//2 in ps and (p-1)//2>=q and (n-1)%((p-1)//2)==0]
    S={2*r+1 for r in R}
    B=[1]+P+[p for p in T if p not in S]
    if q==3:
        B.append(9)
    proper=[p for p in P if any((n-p)%r==0 for r in ps if r<=p)]
    choices={p:[r for r in P if r<p and (n-p)%r==0] for p in proper}
    check(all(choices.values()), (n,q,choices))
    rs=[v[0] for v in choices.values()]
    check(len(set(rs))==len(rs) and not set(rs).intersection(R),(n,q,rs,R))
    check(len(proper)+len(R)<=len(P),(n,q,proper,R))
    check(len(proper)+sum(r!=P[-1] for r in R)<=len(P)-1,(n,q,proper,R))
    return B,proper,S

def crt(residues):
    n,m=0,1
    for p,v in residues.items():
        n+=m*((v-n)*pow(m,-1,p)%p)
        m*=p
    return n,m

cases=0
primorial_cases=0
overlap=None
for n in range(4,4097,2):
    q=q_of(n)
    if n<=3*q:
        continue
    D=3*q
    B,_,_=window(n,q)
    check(B==gcd_scan(n,D)==prime_scan(n,D),(n,q,B))
    cases+=1
    # Exact union over actual positive owners; only anchor-eligible demands.
    D=min(isqrt(n-1),100)
    S=gcd_scan(n,D)
    check(S==prime_scan(n,D),(n,D))
    eligible={a for a in range(1,D+1) if gcd(a,n)==1}
    fibers={b:{a for a in eligible if b<a and gcd(n-a,n-b)>1} for b in S}
    union=set().union(*fibers.values())
    check(union==eligible-set(S),(n,D,S,union))
    exact=sum((Fraction(1,a) for a in union),Fraction(0))
    raw=sum((Fraction(1,a) for F in fibers.values() for a in F),Fraction(0))
    check(exact<=raw,(n,D,exact,raw))
    if overlap is None and raw>exact:
        d=next(a for a in sorted(union) if sum(a in F for F in fibers.values())>1)
        overlap=(n,D,d,[b for b,F in fibers.items() if d in F],str(raw-exact))

for Y in primes_upto(47):
    n=prod(primes_upto(Y))
    q=q_of(n)
    if n<=3*q:
        continue
    B,_,_=window(n,q)
    check(B==gcd_scan(n,3*q)==prime_scan(n,3*q),(Y,n,q,B))
    primorial_cases+=1

# Arbitrary acceptance masks of the safe primes in the second window,
# with every prime offset in [q,3q) anchor-eligible.
masks=0
for q in primes_upto(43):
    if q<3:
        continue
    ps=primes_upto(3*q)
    safe=[r for r in ps if q<=r and 2*q<2*r+1<3*q and 2*r+1 in ps]
    for bits in product([0,1],repeat=len(safe)):
        residues={p:0 if p<q else 2 for p in ps}
        for r,bit in zip(safe,bits):
            residues[r]=1 if bit else 2
        n,m=crt(residues)
        n+=m*(1+3*q//m)
        target={2*r+1 for r,bit in zip(safe,bits) if bit}
        B,_,S=window(n,q)
        check(S==target and B==gcd_scan(n,3*q)==prime_scan(n,3*q),(q,bits,n))
        masks+=1

# Growing anchor prefix; progression in each construction consists solely
# of anchor-eligible later targets blocked by the first positive owner q.
# A large exact endpoint is not a full scan or a bounded-W witness.
progression_checks=0
for Y in [2,3,5,7,11,13,17,19,23]:
    P=prod(primes_upto(Y))
    q=next(p for p in primes_upto(100) if p>Y)
    r=next(p for p in primes_upto(100) if p>q)
    c=(q*pow(P,-1,r))%r
    while c%q==0 or P*c<=q:
        c+=r
    n0=P*c
    t=1+q*r
    n1=n0*t
    step=n1*r
    n=n0*t**8
    check(q_of(n)==q and gcd_scan(n,q)==[1,q],(Y,q,n))
    check((n-q)%r==0 and (n-1)%r!=0 and n%r!=0,(Y,q,r,n))
    for j in range(1,min(100,(isqrt(n-1)-q)//step)+1):
        a=q+j*step
        check(Y<a and a*a<n and gcd(a,n)==1 and gcd(n-a,n-q)>=r,(Y,q,r,a))
        progression_checks+=1

# Explicit family n=2*5^(6j+1), q=3, r=7, offsets 3+70k.
explicit=0
for j in range(1,6):
    n=2*5**(6*j+1)
    check(q_of(n)==3 and gcd_scan(n,3)==[1,3],(j,n))
    for k in range(1,min(1000,(isqrt(n-1)-3)//70)+1):
        a=3+70*k
        check(gcd(a,n)==1 and gcd(n-3,n-a)%7==0 and a*a<n,(j,k))
        explicit+=1
check(overlap is not None,"overlap control missing")
print("PASS",cases,"even windows,",primorial_cases,"primorial windows,",masks,"CRT masks")
print("PASS",progression_checks,"growing-prefix progression hits,",explicit,"explicit-family hits")
print("first positive-owner overlap (n,D,d,owners,excess):",overlap)
