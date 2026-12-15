#!/usr/bin/env python3
"""Exact finite replays for root-fibre certificates; works under -O."""
from math import gcd, isqrt, prod
from fractions import Fraction
import json

def require(v, msg):
    if not v:
        raise AssertionError(msg)

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def primes_to(D):
    bits=bytearray(b'\x01')*(D+1)
    bits[:2]=b'\0\0'
    for p in range(2,isqrt(D)+1):
        if bits[p]:
            bits[p*p:D+1:p]=b'\0'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if bits[p]]

def next_prime(v):
    p=v+1
    while not prime(p): p+=1
    return p

def crt(pairs):
    n,M=0,1
    for r,s in pairs:
        n+=M*((s-n)*pow(M,-1,r)%r)
        M*=r
    return n,M

def events(n,D):
    hits=[[] for _ in range(D+1)]
    for p in primes_to(D):
        for a in range(n%p,D+1,p): hits[a].append(p)
    owner={p:0 for p in hits[0]}
    selected=[]
    for a in range(1,D+1):
        if not any(p in owner for p in hits[a]):
            selected.append(a)
            owner.update((p,a) for p in hits[a])
    return selected,owner,hits

def direct(n,D):
    selected=[]
    for a in range(1,D+1):
        if gcd(n,a)==1 and all(gcd(n-a,a-b)==1 for b in selected):
            selected.append(a)
    return selected

def fixture(Y,K):
    c=next_prime(Y)
    q=next_prime(c)
    d=next_prime(q)
    while not (d%q==c and d%c!=2):
        d=next_prime(d)
    P=[]
    p=d
    for _ in range(K):
        p=next_prime(p)
        P.append(p)
    bs=[]
    for p in P:
        b=d+p
        while b<=max(P) or not prime(b) or b%c==2 or b%q==c or b%d==2 or any(b%r==d for r in P if r!=p):
            b+=p
        bs.append(b)
    require(len(set(bs))==K,'candidate distinct')
    D=max(bs)
    fixed={c:2,q:c,d:2,**{p:d for p in P}}
    for b in bs:
        seen={x%b for x in bs}|{0}
        fixed[b]=next(s for s in range(1,b) if s not in seen)
    n,M=crt([(r,fixed.get(r,0)) for r in primes_to(D)])
    n+=M*((D*D-n)//M+1 if n<=D*D else 1)
    require(n>D*D and all(n%r==0 for r in primes_to(Y)),'strict middle/anchor')
    require(gcd(n,d)==1 and gcd(n-c,n-d)%q==0,'eligible first hit')
    require([r for r in primes_to(d) if (n-d)%r==0]==[q],'unique blocker at d')
    S,owners,hits=events(n,D)
    require(c in S and d not in S and owners[q]==c and n%q==c,'root')
    if D<=5000:
        require(direct(n,D)==S,'direct scan differs')
    for p,b in zip(P,bs):
        require(gcd(n,b)==1 and (n-b)%p==0 and n%p==d,'candidate')
        require([r for r in primes_to(b-1) if (n-b)%r==0]==[p],'isolated factor')
        require(d<owners[p]<=b and owners[p] in S and owners[p]**2<n,'middle acquired')
    require(q*prod(P)<=n-d and (n-d)%(q*prod(P))==0,'cofactor')
    w=sum((Fraction(1,p) for p in P),Fraction(0))
    return dict(Y=Y,root_owner=c,root_prime=q,common_first_hit=d,children=P,
                deadlines=bs,actual_owners=[owners[p] for p in P],D=D,
                n_bits=n.bit_length(),scan_count=len(S),direct_replay=D<=5000,
                child_mass=str(w),mass_times_root_owner=str(c*w))

def primorial_tests():
    total_edges=0
    root_hits={}
    for Y in [3,5,7,11,13,17,19,23,29,31]:
        n=prod(primes_to(Y))
        D=isqrt(n-1)
        S,owner,hits=events(n,D)
        if D<=14936:
            require(direct(n,D)==S,'primorial scan mismatch')
        expected={7:2,11:10,13:29,17:93,19:328,23:1289,29:5691,31:26562}
        if Y in expected:
            require(sum(a>Y for a in S)==expected[Y],'PR43 middle count mismatch')
        groups={}
        for p,b in owner.items():
            if b==0 or p<=Y: continue
            d=n%p
            if d==0 or d>=b or gcd(n,d)!=1: continue
            require(d not in S and d<p,'first hit')
            parents=[q for q in hits[d] if q in owner and 0<owner[q]<d]
            require(parents,'actual parent')
            for q in parents:
                c=owner[q]
                require(2*q<p and 3*(n%q)<d and (d-c)%(2*q)==0,'parent contraction')
                groups.setdefault((q,d),[]).append(p)
                total_edges+=1
        for (q,d),P in groups.items():
            require(len(P)==len(set(P)) and (n-d)%(q*prod(P))==0,'common hit cofactor')
        root_hits[str(Y)]=dict(n=n,D=D,groups=len(groups),max_children=max(map(len,groups.values()),default=0),
                               direct_replay=D<=14936, middle_count=sum(a>Y for a in S))
    return dict(parent_edges=total_edges,primorials=root_hits)

if __name__=='__main__':
    print(json.dumps(dict(fixtures=[fixture(2,3),fixture(5,6),fixture(11,8),fixture(2,20)],
                          primorial_checks=primorial_tests()),indent=2,sort_keys=True))
