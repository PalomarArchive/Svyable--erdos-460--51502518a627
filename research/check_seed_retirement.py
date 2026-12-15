#!/usr/bin/env python3
"""Exact regression for the strict anchored acquisition ledger.
No floating point and no assumptions about prime distribution.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from collections import defaultdict
from functools import lru_cache

def need(ok, label):
    if not ok:
        raise AssertionError(label)

@lru_cache(maxsize=None)
def factors(m):
    out=[]
    q=2
    while q*q<=m:
        if m%q==0:
            out.append(q)
            while m%q==0: m//=q
        q+=1
    if m>1: out.append(m)
    return tuple(out)

def trace(n):
    D=isqrt(n-1)
    B=[0]; tau={q:0 for q in factors(n)}
    marks={}
    for d in range(1,D+1):
        ps=factors(n-d); marks[d]=ps
        by_factor=not any(q in tau for q in ps)
        by_gcd=all(gcd(n-d,n-b)==1 for b in B)
        need(by_factor==by_gcd,('independent greedy scan',n,d))
        if by_gcd:
            B.append(d)
            for q in ps:
                need(q not in tau,('owner uniqueness',n,d,q))
                tau[q]=d
    return D,B,tau,marks

def run(n):
    D,B,tau,marks=trace(n)
    owner=lambda q:tau.get(q,n) # exact for comparisons with offsets <= D
    counts=defaultdict(int)
    P=2
    while 2*P<=D:
        ps=[p for p in range(P+1,2*P+1) if factors(p)==(p,)]
        K=0; power=1
        while power*P<n: power*=P; K+=1
        for J in (1,2,3,4,8):
            H=2*P*J
            if H>D: continue
            rows=defaultdict(dict)
            for p in ps:
                perq=defaultdict(list)
                slot_data=[]
                for j in range(J):
                    d=n%p+j*p
                    if d==0: continue
                    c=n//p-j
                    need(0<d<H<n and c>0 and n-d==p*c,('strict hit',n,p,j))
                    blockers=[q for q in factors(c) if q!=p and owner(q)<d]
                    for q in factors(c):
                        if q in tau:
                            need((tau[q]==0)==(n%q==0),('anchor equivalence',n,q))
                        if n%q==0:
                            need(d%q==0,('seed progression',n,d,q))
                            rows[q].setdefault(d,set()).add(p)
                    for q in blockers:
                        b=owner(q)
                        need(b//(2*P)<=j,('chronological floor',n,p,j,q))
                        need((b==0 and n%q==0 and d%q==0) or (b>0 and n%q!=0),
                             ('seed or positive',n,p,j,q))
                        perq[q].append(j)
                        counts['blocker_incidence']+=1
                    if d<owner(p):
                        need(bool(blockers),('actual late predecessor',n,p,j))
                        counts['late_slots']+=1
                        if any(owner(q)==0 for q in blockers): counts['seed_late']+=1
                        if any(owner(q)>0 for q in blockers): counts['positive_late']+=1
                    slot_data.append((j,d,c,blockers))
                for q,js in perq.items():
                    b=owner(q)
                    need(len(js)<=max(0,J-b//(2*P)),('suffix cardinality',n,p,q,J))
                    if q>=J: need(len(js)<=1,('distinct quotient slots',n,p,q,J))
                    counts['suffix_checks']+=1
                for R in (1,2,4):
                    for Z in (J,max(J,2),max(J,5)):
                        # Positive owner family on a seed-free rough window;
                        # choose one actual blocker, never invent an owner.
                        f=[]
                        if n%p and owner(p)>H:
                            for j,d,c,qs in slot_data:
                                cf=factors(c)
                                if not all(q>Z and n%q for q in cf): continue
                                need(bool(qs),('late seed-free',n,p,j))
                                if not all(owner(q)>0 and R*q<p for q in qs): continue
                                q=min(qs); f.append(q)
                                need(q!=p and c%q==0 and Z<q and 0<owner(q)<d and R*q<p,
                                     ('family witness',n,p,j,q))
                        need(len(set(f))==len(f),('distinct positive family',n,p,J,R,Z))
                        counts['family_slots']+=len(f)
                        if len(f)>=2: counts['multi_slot_families']+=1
                        counts['family_checks']+=1
            # Count target multiplicity at a single offset, then rows;
            # never assume a distinct q for each target prime p.
            for q,ds in rows.items():
                need(len(ds)<=H//q,('seed count',n,q,H))
                mass=Q(0)
                for d,labels in ds.items():
                    need(len(labels)<=K and (n-d)%prod(labels)==0,('product cap',n,d))
                    mass+=sum((Q(1,p) for p in labels),Q(0))
                need(mass<=Q((H//q)*K,P),('weighted seed capacity',n,q,H))
                counts['seed_budget_checks']+=1
            counts['blocks']+=1
        P*=2
    return counts

total=defaultdict(int)
for n in list(range(2,513))+[2310,30030,510510,9699690]:
    for k,v in run(n).items(): total[k]+=v
need(total['seed_late']>0 and total['positive_late']>0 and total['family_slots']>0,
     'nonvacuity')
# Seed progression is tight, including H=q; zero is not a billable hit.
need([d for d in range(1,11) if (30-d)%5==0]==[5,10],'tight seed capacity')
need([d for d in range(1,5) if (30-d)%5==0]==[],'strict boundary')
# Distinct target labels on a common row are real: owner 1 holds 11.
D,B,tau,marks=trace(397)
need(tau[11]==1 and {5,7,11}<=set(marks[12]),'same-row multi-target fixture')
# At n=30, p=7, a=2, the cofactor 4 is blocked by seed 2.
D,B,tau,marks=trace(30)
need(30%7==2 and 30//7==4 and tau[2]==0 and tau.get(7,30)>2,
     'actual seed witness')
print('PASS',dict(sorted(total.items())))
