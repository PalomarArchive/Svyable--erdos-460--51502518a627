#!/usr/bin/env python3
"""Independent finite replay of acquisition fixed points. Runs with -O."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def primes(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,isqrt(p)+1))]

def greedy(n):
    s=[]
    for d in range(n):
        if all(gcd(n-d,n-a)==1 for a in s):
            s.append(d)
    return s

def factor_scan(n, P):
    t={p:n for p in P}
    s=[]
    for d in range(n):
        fs=[p for p in P if (n-d)%p==0]
        if all(t[p]==n for p in fs):
            s.append(d)
            for p in fs:
                t[p]=d
    return s,t

def conditions(n,P,t):
    inc=all(t[p]==n or (n-t[p])%p==0 for p in P)
    sync=all(t[q]==t[p] for p in P if t[p]<n for q in P if (n-t[p])%q==0)
    cov=all(any((n-d)%p==0 and t[p]<=d for p in P) for d in range(max(0,n-1)))
    return inc,sync,cov

def reconstruct(n,t):
    return sorted(({v for v in t.values() if v<n}|({n-1} if n else set())))

def cost(s):
    return sum((Fraction(1,d) for d in s if d>0),Fraction())

def main():
    checked=0
    delayed=0
    for n in range(501):
        P=primes(n)
        s,t=factor_scan(n,P)
        require(s==greedy(n),("scanner",n))
        require(all(conditions(n,P,t)),("ledger",n,t))
        require(reconstruct(n,t)==s,("support",n))
        require(cost(s)==cost(reconstruct(n,t)),("cost",n))
        if n>=2:
            D=n-1
            owners={a for a in t.values() if 0<a<n}
            C=lambda u:sum(a<=u for a in owners)
            abel=Fraction(1,D)+Fraction(C(D),D)+sum((Fraction(C(u),u*(u+1)) for u in range(1,D)),Fraction())
            require(abel==cost(s),("Abel",n))
        for p in P:
            require(t[p]<=n-p,("deadline",n,p))
            require((t[p]==0)==(n%p==0),("anchor",n,p))
            for d in range(t[p]):
                if (n-d)%p:
                    continue
                require(any(q!=p and (n-d)%q==0 and t[q]<d and q<=d-t[q]
                            for q in P),("predecessor",n,p,d))
                delayed+=1
        checked+=1
    total=0
    mutants={}
    for n in range(13):
        P=primes(n)
        s,t=factor_scan(n,P)
        # Full enumeration, not just schedules respecting incidence.
        legal=[]
        for vals in product(range(n+1),repeat=len(P)):
            u=dict(zip(P,vals))
            flags=conditions(n,P,u)
            total+=1
            if all(flags):
                legal.append(u)
            elif flags.count(False)==1:
                j=flags.index(False)
                mutants.setdefault(j,(n,u,flags))
        require(legal==[t],("unique",n,legal,t))
    require(len(mutants)==3,("missing mutant",mutants))
    print("anchors",checked,"delayed occurrence checks",delayed,"exhaustive assignments",total)
    for j,name in enumerate(("incidence","synchrony","coverage")):
        n,u,flags=mutants[j]
        print("remove",name,"n",n,"tau",u,"flags",flags)

if __name__=="__main__":
    main()
