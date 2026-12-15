"""Exact anchored regressions; no asymptotic inference."""
from fractions import Fraction
from math import gcd, isqrt, factorial
from collections import Counter


def require(ok, data):
    if not ok:
        raise RuntimeError(data)


def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


def gcd_scan(n, B, anchored=True):
    out = [0] if anchored and n else []
    for d in range(1, min(n, B+1)):
        if all(gcd(n-d, n-a) == 1 for a in out):
            out.append(d)
    return set(out) - {0}


def mass(rows):
    return sum((Fraction(1,d) for d in rows), Fraction(0))


def candidate_factors(n,B):
    return {d: factors(n-d) for d in range(1,min(n,B+1)) if gcd(n,d)==1}


def sieve_factors(n,B):
    # Prime factors > B cannot cause a conflict before B+1.
    F = {d: [] for d in range(1,min(n,B+1)) if gcd(n,d)==1}
    prime = bytearray(b'\x01')*(B+1)
    prime[:2] = b'\x00'*min(2,B+1)
    for p in range(2,B+1):
        if prime[p]:
            if p*p <= B:
                prime[p*p::p] = b'\x00'*((B-p*p)//p+1)
            if n%p:
                for d in range(n%p,B+1,p):
                    if d in F:
                        F[d].append(p)
    return F


def first_occ(F,U):
    first = {}
    for d in sorted(U):
        for p in F[d]:
            first.setdefault(p,d)
    return first


def force(F,U):
    first = first_occ(F,U)
    return {d for d,ps in F.items() if all(first.get(p,d)>=d for p in ps)}


def deadlines(F,U):
    first = first_occ(F,U)
    D = {}
    for d,ps in F.items():
        early = [p for p in ps if first.get(p,d)<d]
        if len(early)<=1:
            for p in early if early else ps:
                D.setdefault(p,d)
    return D


def prune(F,U,D):
    return {d for d in U if all(D.get(p,d)>=d for p in F[d])}


def scan_from_factors(F):
    tau={}
    G=set()
    for d,ps in F.items():
        if all(p not in tau for p in ps):
            G.add(d)
            for p in ps:
                tau[p]=d
    return G,tau


def trial(n,B,F,counts,check_direct=True):
    G,tau=scan_from_factors(F)
    if check_direct:
        require(G==gcd_scan(n,B),("direct scan",n,B))
    U=set(F)
    Uordinary=set(F)
    last_lower=set()
    first_upper_gain=set()
    first_lower_gain=set()
    for k in range(4):
        L=force(F,U)
        Lo=force(F,Uordinary)
        require(last_lower<=L<=G<=U,("bracket",n,B,k))
        require(Lo<=L and U<=Uordinary,("dominance",n,B,k))
        require(mass(L)<=mass(G),("weight",n,B,k))
        counts["brackets"]+=1
        D=deadlines(F,U)
        for p,d in D.items():
            require(p in tau and tau[p]<=d,("deadline",n,p,d,k))
            counts["deadlines"]+=1
        # Check every clean row, not only the minimum deadline.
        first=first_occ(F,U)
        for d,ps in F.items():
            early=[p for p in ps if first.get(p,d)<d]
            if len(early)<=1:
                for p in early if early else ps:
                    require((d in G)==(tau[p]>=d),("clean row equivalence",n,d,p,k))
                    require(tau[p]<=d,("clean row deadline",n,d,p,k))
                    counts["local_equivalences"]+=1
        Unew=prune(F,U,D)
        forced_first=first_occ(F,Lo)
        Uordinary={d for d,ps in F.items() if all(forced_first.get(p,d)>=d for p in ps)}
        if k==0:
            first_upper_gain=Uordinary-Unew
            first_lower_gain=force(F,Unew)-force(F,Uordinary)
        last_lower=L
        U=Unew
    return G,tau,first_upper_gain,first_lower_gain


def main():
    counts=Counter()
    first_upper=None
    first_lower=None
    first_even_lower=None
    first_false_selection=None
    first_false_deadline_equality=None
    first_upper_converse=None
    for n in range(2,3001):
        B=isqrt(n-1)
        F=candidate_factors(n,B)
        require(F.keys()==sieve_factors(n,B).keys(),("candidate sieve",n))
        G,tau,ug,lg=trial(n,B,F,counts)
        rough={d for d,ps in F.items() if all(p>d for p in ps)}
        require(rough<=force(F,set(F)),("rough inclusion",n))
        if ug and first_upper is None:
            first_upper=(n,sorted(ug))
        if lg and first_lower is None:
            first_lower=(n,sorted(lg))
        if lg and n%2==0 and first_even_lower is None:
            first_even_lower=(n,sorted(lg))
        counts["strict_prefixes"]+=1
    for n in range(2,151):
        F=candidate_factors(n,n-1)
        G,tau,_,_=trial(n,n-1,F,counts)
        U=set(F)
        D=deadlines(F,U)
        if first_false_deadline_equality is None:
            diffs=[(p,tau[p],D.get(p,n)) for p in sorted(tau) if tau[p]<D.get(p,n)]
            if diffs:
                first_false_deadline_equality=(n,diffs)
        if first_upper_converse is None and prune(F,U,D)-G:
            first_upper_converse=(n,sorted(prune(F,U,D)-G))
        first=first_occ(F,U)
        if first_false_selection is None:
            for d,ps in F.items():
                early=[p for p in ps if first.get(p,d)<d]
                if d not in G and len(early)<=1 and ps:
                    first_false_selection=(n,d,early if early else ps)
                    break
        unanchored=gcd_scan(n+1,n,False)
        require(unanchored=={1}|{d+1 for d in G},("shift",n))
        a,b=mass(G),mass(unanchored)
        require(a<=2*b and b<=1+a,("shift weights",n))
        for L in (1,2,isqrt(n),n):
            for Fmult in (1,2,5):
                Dcut=isqrt(n-1)
                low={d for d in G if d<L}
                deep={d for d,ps in F.items()
                      if L<=d<=Dcut and all(p>Fmult*d for p in ps)}
                require(deep<=G and not low&deep,("joint support",n,L,Fmult))
                require(mass(low)+mass(deep)<=a,("joint weight",n,L,Fmult))
                counts["joint_checks"]+=1
        counts["shift_checks"]+=1
    require(first_upper==(343,[18]),("upper minimum",first_upper))
    require(first_lower==(1243,[32]),("lower minimum",first_lower))
    require(first_even_lower==(1882,[41]),("even lower minimum",first_even_lower))
    require(first_false_selection==(5,3,[2]),("selection falsifier",first_false_selection))
    require(first_false_deadline_equality==(73,[(13,8,60)]),
            ("deadline falsifier",first_false_deadline_equality))
    require(first_upper_converse==(73,[60]),("upper converse",first_upper_converse))
    print("first strict-prefix upper gain",first_upper)
    print("first strict-prefix lower gain",first_lower)
    print("first even strict-prefix lower gain",first_even_lower)
    print("first clean row not selected",first_false_selection)
    print("first deadline equality falsifier",first_false_deadline_equality)
    print("first upper-envelope converse falsifier",first_upper_converse)
    for D in range(1,20):
        for N in (0,1,1000):
            n=factorial(D+1)*(N+1)
            require(n>=N and n>D and gcd_scan(n,D)=={1},("factorial",D,N))
            counts["factorial_endpoints"]+=1
    require(gcd_scan(0,0)==set() and gcd_scan(1,1)==set(), "boundary")
    n=1
    print("primorial Y,n,D,greedy_count,ordinary_L2,deadline_L2,greedy_mass,ordinary_mass,deadline_mass")
    for Y in (2,3,5,7,11,13,17,19,23):
        n*=Y
        B=isqrt(n-1)
        F=sieve_factors(n,B)
        G,tau,_,_=trial(n,B,F,counts,check_direct=Y<=19)
        D=deadlines(F,set(F))
        L1=force(F,set(F))
        L1first=first_occ(F,L1)
        U1={d for d,ps in F.items() if all(L1first.get(p,d)>=d for p in ps)}
        old=force(F,U1)
        new=force(F,prune(F,set(F),D))
        # Strict middle band; comparison uses exact Fraction arithmetic.
        G,old,new=({d for d in rows if d>Y} for rows in (G,old,new))
        require(old<=new<=G,("primorial lower",Y))
        print(f"{Y},{n},{B},{len(G)},{len(old)},{len(new)},"
              f"{float(mass(G)):.9f},{float(mass(old)):.9f},{float(mass(new)):.9f}")
    for key,value in sorted(counts.items()):
        print(key,value)


if __name__=="__main__":
    main()
