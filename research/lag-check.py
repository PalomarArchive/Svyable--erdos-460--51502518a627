"""Independent gcd/residue replay of the exact lag and terminal-prime rule."""
from math import gcd, isqrt, prod
from fractions import Fraction

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def primes(D):
    return [p for p in range(2,D+1) if all(p%r for r in range(2,isqrt(p)+1))]

def scan(n,D):
    B=[]
    for d in range(1,min(D+1,n)):
        if gcd(n-d,n)==1 and all(gcd(n-d,n-a)==1 for a in B):
            B.append(d)
    return B

def lag_scan(n,D,q):
    B=[]
    for d in range(1,min(D+1,n)):
        if gcd(n-d,n)==1 and all(gcd(n-d,n-a)==1 for a in B if a+2*q<=d):
            B.append(d)
    return B

def weight(B):
    return sum((Fraction(1,a) for a in B),Fraction())

def run():
    cases=0
    for n in range(4,1001,2):
        q=next(p for p in primes(n+1) if n%p)
        D=min(n-1,100)
        B=scan(n,D)
        require(B==lag_scan(n,D,q),("lag",n,D,q))
        for d in range(1,D+1):
            if gcd(n-d,n)!=1:
                continue
            for a in B:
                if a>=d:
                    break
                if gcd(n-d,n-a)>1:
                    require(a+2*q<=d,("gap",n,q,a,d))
        cases+=1
    pairs=0
    toggles=0
    nulls=0
    for q in (3,5,7,11):
        for D in range(2*q, min(4*q+6,40)):
            ps=primes(D)
            for p in ps:
                if not (p%2 and 2*p>D and D<p+2*q and p>=q):
                    continue
                P=prod(r for r in ps if r!=p)
                for n in range(D+1,D+301):
                    if n%2 or any(n%r for r in primes(q-1)):
                        continue
                    B=set(scan(n,D))
                    for t in (1,2,(-n*pow(P,-1,p))%p or p):
                        m=n+t*P
                        require(all(n%r==m%r for r in ps if r!=p),"CRT perturbation")
                        C=set(scan(m,D))
                        require((B^C)<={p},("independence",q,D,p,n,m,B,C))
                        require(abs(weight(B)-weight(C)) in (0,Fraction(1,p)),
                                ("harmonic effect",q,D,p,n,m))
                        pairs+=1
                        toggles+=B!=C
                        nulls+=B==C
    # The equality boundary D=p+2q cannot be included.
    n,m,p,q,D=20,92840,11,3,17
    require(all(n%r==m%r for r in primes(D) if r!=p),"boundary residues")
    require(2*p>D and D==p+2*q,"boundary condition")
    require(set(scan(n,D-1))^set(scan(m,D-1))=={p},"strict positive control")
    require(set(scan(n,D))^set(scan(m,D))=={p,D},"boundary falsifier")
    require(gcd(14-11,14-5)==3 and 11-5==2*3 and 5 in scan(14,11),
            "sharp positive owner lag")
    # Nonzero residue change can be null; do not assume every coordinate toggles.
    require(nulls>0 and toggles>0,("null and toggle controls",nulls,toggles))
    print(f"PASS {cases} lag scans, {pairs} perturbation pairs, {toggles} toggles, {nulls} nulls")
    print("Sharp boundary: n=20,m=92840,p=11,q=3,D=17; differences {11,17}; D=16 only {11}")

if __name__=="__main__":
    run()
