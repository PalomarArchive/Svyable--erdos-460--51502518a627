#!/usr/bin/env python3
"""Exact arithmetic replays for the second-window and delay certificates."""
from math import gcd, isqrt, prod, lcm
import json

def require(x, msg):
    if not x:
        raise AssertionError(msg)

def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))

def primes_to(n):
    bits=bytearray(b'\x01')*(n+1)
    bits[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if bits[p]:
            bits[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if bits[p]]

def direct(n,D):
    out=[]
    for a in range(1,min(n,D+1)):
        if gcd(n-a,n)==1 and all(gcd(n-a,n-b)==1 for b in out):
            out.append(a)
    return out

def crt(pairs):
    x,m=0,1
    for p,r in pairs:
        x+=m*((r-x)*pow(m,-1,p)%p)
        m*=p
    return x,m

def residue_scan(n,D):
    # Only primes <=D can cause an actual collision in the prefix.
    hits=[[] for _ in range(D+1)]
    for p in primes_to(D):
        for a in range(n%p,D+1,p):
            hits[a].append(p)
    used=set(hits[0])
    out=[]
    for a in range(1,D+1):
        if used.isdisjoint(hits[a]):
            out.append(a)
            used.update(hits[a])
    return out

def windows():
    tests=0
    for n in range(2,10001):
        q=2
        while not prime(q) or n%q==0:
            q+=1
        if q<3: continue
        D=min(n-1,3*q-1)
        expect=[1]+[a for a in range(2,D+1) if gcd(n,a)==1 and
                     not (a%2==1 and (a-1)//2>=q and prime((a-1)//2)
                          and (n-1)%((a-1)//2)==0)]
        require(direct(n,D)==expect, f'window {n}')
        tests+=1
    masks=0
    for q in [3,5,7,11,13,17,19,23]:
        first=[p for p in primes_to(3*q) if q<=p<2*q]
        second=[p for p in primes_to(3*q) if 2*q<p<3*q]
        for mask in range(1<<len(second)):
            pairs=[(p,0) for p in primes_to(q-1)]
            pairs += [(p,2 if 2*p+1<3*q else 1) for p in first]
            pairs += [(p,1 if mask>>i&1 else 0) for i,p in enumerate(second)]
            x,m=crt(pairs)
            n=x+m
            expected=[1]+first+[p for i,p in enumerate(second) if mask>>i&1]
            require(direct(n,3*q-1)==expected,f'mask {q} {mask}')
            masks+=1
    return tests,masks

def delay(K):
    qs=[]
    p=K+1
    while len(qs)<K:
        if prime(p): qs.append(p)
        p+=1
    Y=max(2,qs[-1])
    P=prod(primes_to(Y))
    x,M=crt([(r,-j%r) for j,r in enumerate(qs,1)])
    p=x+((P-x)//M+1)*M
    while not prime(p):
        p+=M
    r=(-(p*p+K*p))%P or P
    b=K*p+r
    s=2+lcm(*(r-1 for r in primes_to(Y)))
    n=b+p**s
    require(P<p and K*p<b<(K+1)*p,'delay interval')
    require(n%P==0 and b*b<n and gcd(n,b)==1,'anchor / middle')
    require(all((b-j*p)%r==0 for j,r in enumerate(qs,1)),'anchor cover')
    require(all(gcd(n,b-j*p)>1 for j in range(1,K+1)),'all earlier hits')
    # n-b=p**s has exactly one distinct prime divisor. The full scan
    # using the relevant residue lists verifies acceptance independently.
    selected=residue_scan(n,b)
    require(b in selected,'owner not selected')
    if K<=2:
        require(direct(n,b)==selected,'direct scan mismatch')
    require(all(a not in selected for a in range(b-p,0,-p)),'earlier hit selected')
    return dict(K=K,Y=Y,P=P,p=p,b=b,exponent=s,n_digits=len(str(n)),
                prior_hits=K,eligible_prior_hits=0,selected_count=len(selected),
                anchor_primes=qs)

if __name__=='__main__':
    t,m=windows()
    print(json.dumps(dict(extended_window_cases=t,second_window_masks=m,
                          delays=[delay(k) for k in range(1,5)]),indent=2))
