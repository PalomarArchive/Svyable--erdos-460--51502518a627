#!/usr/bin/env python3
"""Exact finite rank-budget replay; no native evaluation or floating proof."""
from fractions import Fraction
from math import gcd, prod

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def factor(m):
    ps=[]
    p=2
    while p*p<=m:
        while m%p==0:
            ps.append(p)
            m//=p
        p+=1
    if m>1:
        ps.append(m)
    return ps

def main():
    N=256
    F={m:factor(m) for m in range(1,N+1)}
    require(all(prod(ps)==m for m,ps in F.items()),"factorization")
    w=lambda d: 10**12//d
    endpoint_checks=0
    high_checks=0
    greedy={n:[] for n in range(2,N+1)}
    rough={}
    for n in range(2,N+1):
        s=[0]
        for d in range(1,n):
            if all(gcd(n-d,n-a)==1 for a in s):
                s.append(d)
        greedy[n]=s[1:]
        rough[n]=[d for d in range(1,n)
                  if not F[n-d] or d<F[n-d][0]]
        require(set(rough[n])<=set(greedy[n]),("rough forced",n))
    for K in range(7):
        low_tot=0
        for n in range(2,N+1):
            low=[d for d in rough[n] if len(F[n-d])<=K]
            high=[d for d in rough[n] if len(F[n-d])>K]
            proper=set(greedy[n])-set(rough[n])
            cost=lambda ds:sum(w(d) for d in ds)
            require(cost(low)+cost(high)+cost(proper)==cost(greedy[n]),
                    ("actual greedy partition",K,n))
            for d in high:
                require((d+1)**(K+1)<=n-d,("rank height",K,n,d))
                high_checks+=1
            low_tot+=cost(low)
            mark_sum=0
            budget=sum(w(d) for d in range(1,n))
            for m in range(1,n):
                ps=F[m]
                if len(ps)>K:
                    continue
                cap=n-m if m==1 else min(n-m,ps[0]-1)
                mark_sum+=sum(w(d) for d in range(1,cap+1))
                if m>1:
                    budget+=sum(w(d) for d in range(1,ps[0]))
            require(low_tot==mark_sum,("triangle",K,n))
            require(low_tot<=budget,("least-prime budget",K,n))
            endpoint_checks+=1
    # Independent exact reciprocal transposition, no scaling:
    for K in range(3):
        for n in (2,13,31,63,127):
            x=sum((Fraction(1,d) for t in range(2,n+1)
                   for d in rough[t] if len(F[t-d])<=K),Fraction())
            y=sum((Fraction(1,d) for m in range(1,n)
                   if len(F[m])<=K
                   for d in range(1,n-m+1)
                   if not F[m] or d<F[m][0]),Fraction())
            require(x==y,("fraction exact",K,n))
    print("anchors",N-1,"endpoint/rank checks",endpoint_checks,
          "high-rank height checks",high_checks,"exact rational checks",15)
    print("prime powers are counted with multiplicity:",F[16],F[27],F[49])

if __name__=="__main__":
    main()
