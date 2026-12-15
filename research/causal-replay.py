"""Exact replay of the arithmetic recurrence and asymmetric certificate."""
from fractions import Fraction
from math import gcd, isqrt, prod
from itertools import count

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def factors(x):
    out=set()
    for p in range(2,isqrt(x)+1):
        if x%p==0:
            out.add(p)
            while x%p==0:
                x//=p
        if p*p>x:
            break
    if x>1:
        out.add(x)
    return out

def direct(n,D):
    B=[]
    for d in range(1,min(n,D+1)):
        if gcd(n-d,n)==1 and all(gcd(n-d,n-a)==1 for a in B):
            B.append(d)
    return B

def recurrence(n,D):
    B=[]
    accepted=set()
    rejected=[]
    for d in range(1,min(n,D+1)):
        gaps=[d]+[d-a for a in B]
        g=prod(gaps)
        h=gcd(n-d,g)
        if h==1:
            B.append(d)
            for x in gaps:
                accepted |= factors(x)
        else:
            rejected.append(factors(h))
    return B,accepted,rejected

def certificate(accepted,rejected):
    # Feasible, deterministic hitting set; not claimed optimal.
    used=set(accepted)
    for options in sorted(rejected,key=lambda s:(len(s),sorted(s))):
        if not (options & used):
            used.add(min(options))
    return prod(used)

def check(n,D):
    B,A,R=recurrence(n,D)
    require(B==direct(n,D),("recurrence",n,D))
    M=certificate(A,R)
    require(all(M%p==0 for p in A),("accepted support",n,D))
    require(all(any(M%p==0 for p in rs) for rs in R),("witness",n,D))
    for t in (1,2,7):
        require(direct(n+t*M,D)==B,("replay",n,D,M,t))
    require(len(B)==len(set(B)),("duplicates",n,D))
    # Count the uncovered marks exactly. All must be accepted.
    survivors=[d for d in range(1,min(n,D+1)) if gcd(n-d,M)==1]
    require(set(survivors)<=set(B),("forced survivors",n,D,M))
    q=next(q for q in count(2) if gcd(q,M)==1)
    require(len({a%q for a in [0]+B})==len(B)+1<=q,
            ("residue injection",n,D,M,q))
    k=sum(M%p==0 for p in range(2,D+1) if factors(p)=={p})
    require(D <= (k+1)*(len(survivors)+2**k),("sieve",n,D,M))
    require(q <= (k+1)*(2**k+1)+1,("small omitted",n,D,M,q))
    require(D <= (k+1)*((k+1)*(2**k+1)+2**k),("length",n,D,M))
    return B,M

def run():
    tests=0
    reduced=0
    strongest=None
    for n in range(2,513):
        for D in sorted({1,min(n-1,10),min(n-1,20),min(n-1,32),min(n-1,64)}):
            B,M=check(n,D)
            P=prod(p for p in range(2,D+1) if factors(p)=={p})
            require(P%M==0,("global prime support",n,D,M,P))
            tests+=1
            if M<P:
                reduced+=1
                ratio=P//M
                if strongest is None or ratio>strongest[0]:
                    strongest=(ratio,n,D,M,B)
    for n,D in [(14,11),(72,17),(30030,64),(2,1),(3,2)]:
        check(n,D)
    require(direct(14,11)==[1,3,5,9],"window control")
    require(sum((Fraction(1,d) for d in direct(8,7)),Fraction())==Fraction(176,105),
            "weight control")
    # Exhaustive necessity test for whole arithmetic progressions.
    # Testing t modulo P/gcd(P,M) exhausts the residue patterns.
    cases=0
    for n in range(2,81):
        D=min(n-1,10)
        B,A,R=recurrence(n,D)
        ps=[p for p in range(2,D+1) if factors(p)=={p}]
        P=prod(ps)
        for mask in range(1<<len(ps)):
            S={p for i,p in enumerate(ps) if mask>>i&1}
            M=prod(S)
            cert=A<=S and all(rs&S for rs in R)
            periodic=all(direct(n+t*M,D)==B for t in range(P//gcd(P,M)))
            require(cert==periodic,("necessity",n,D,M,cert,periodic))
            cases+=1
    # Independent checks of both elementary sieve inequalities, including
    # intervals not arising from greedy trajectories.
    from itertools import combinations
    ps=[2,3,5,7,11,13,17]
    sieve_cases=0
    for k in range(len(ps)+1):
        for subset in combinations(ps,k):
            m=prod(subset)
            q=next(q for q in count(2) if gcd(q,m)==1)
            require(q <= (k+1)*(2**k+1)+1,("q bound",subset,q))
            for start in (1,2,11,29,101):
                for D in (0,1,2,7,32,101):
                    count_coprime=sum(gcd(x,m)==1 for x in range(start,start+D))
                    require(D <= (k+1)*(count_coprime+2**k),
                            ("interval bound",subset,start,D))
                    sieve_cases+=1
    print("PASS elementary sieve controls:",sieve_cases)
    print("PASS exact all-shift necessity controls:",cases)
    print(f"PASS {tests+5} prefixes, 3 shifts each; {reduced} strict support reductions")
    print("largest finite ratio P(D)/M, n, D, M, B:",strongest)

if __name__=="__main__":
    run()
