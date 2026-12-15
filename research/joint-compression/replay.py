"""Exact same-endpoint certificate and finite proxy minima; no asymptotic inference."""
from math import gcd, isqrt, prod
from fractions import Fraction
from collections import defaultdict
from functools import lru_cache

def check(c, msg):
    if not c: raise AssertionError(msg)

@lru_cache(None)
def primes_to(bound):
    s=bytearray(b'\1')*(bound+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(bound)+1):
        if s[p]: s[p*p::p]=b'\0'*((bound-p*p)//p+1)
    return [p for p in range(2,bound+1) if s[p]]

def ps_up_to(n):
    return primes_to(1 << (max(2,n)-1).bit_length())

def certify_signature(n, labels, own):
    # Independent incremental CRT, not the shortcut n % product.
    r=0; Q=1
    for p in sorted(labels):
        r += Q * (((own[p]-r)*pow(Q,-1,p))%p)
        Q *= p
    check(r==n%Q,("CRT",n))
    owner_product=prod(n-a for a in {own[p] for p in labels})
    check(owner_product%Q==0,("owner height",n))
    if Q>n: check(r==n,("compressed",n))
    return Q

def scan(n,L,F,Plo,Phi,J,independent=False):
    D=isqrt(n-1)
    # Prime-event scan. Small factors of the translated mark only.
    # p>D cannot conflict with an earlier offset in [0,D].
    hits=[[] for _ in range(D+1)]
    bound=max(D,F*D)
    ps=ps_up_to(bound)
    for p in ps:
        if p>bound:break
        r=n%p
        for d in range(r or p,D+1,p):
            hits[d].append(p)
    own={p:0 for p in ps if p<=D and n%p==0}
    S=set()
    low=set();high=set();near=set()
    for d in range(1,D+1):
        blockers=[p for p in hits[d] if p in own]
        if independent:
            check(bool(blockers)==(any(gcd(n-d,n-a)>1 for a in S|{0})),("gcd",n,d))
        if not blockers:
            S.add(d)
            for p in hits[d]:
                if p<=D: own[p]=d
            continue
        # Every rejection uses a real earlier prime label; one fixed assignment.
        p=blockers[0]; a=own[p]
        check(0<=a<d and p<=d-a and (n-a)%p==0 and (n-d)%p==0,("witness",n,d))
        if d<L and p>=Plo and a>0:low.add(p)
        if p>=Phi:
            if a>J*p:high.add(p)
            else:near.add(p)
    deep={d for d in range(L,D+1) if not hits[d] or hits[d][0]>F*d}
    check(deep<=S,("forced",n))
    check(not(low&high) and not ({own[p] for p in low}&{own[p] for p in high}),("separation",n))
    for p in low:
        check(p<n and n%p!=0 and own[p]<L and own[p] in S,("low",n,p))
    for p in high:
        a=own[p]
        check(n%p!=0 and L<=a<=D and a in S and a not in deep,("late",n,p))
        check(p<=a and p in hits[a],("proper",n,p))
    for p in near:
        a=own[p];k=(n-a)//p;j=a//p
        check(j<=J and n-a==p*k and k==n//p-j,("cell",n,p))
    qlo=certify_signature(n,low,own)
    qhi=certify_signature(n,high,own)
    # Factor-height cap for each actual owner, once per distinct label.
    fs=defaultdict(list)
    for p in low|high:fs[own[p]].append(p)
    for a,pp in fs.items():
        check((n-a)%prod(pp)==0,("fibre",n,a))
    w=lambda U:sum((Fraction(1,d) for d in U if d),Fraction())
    # Offset 1 is omitted only from the finite-proxy objective, a constant.
    lower=w(d for d in S if 2<=d<L)
    upper=w(deep)
    fringe=w(d for d in S if d>=L and d not in deep)
    check(1+lower+upper+fringe==w(S),("joint",n))
    return (lower+upper,lower,upper,len(low),len(high),qlo,qhi,
            w(low),w(high),fringe)

def main():
    # Boundary/perturbation: independent gcd on every small input.
    for n in range(3,801):
        D=isqrt(n-1);L=max(2,isqrt(D)+1)
        scan(n,L,max(1,n.bit_length()),2,2*L,1,True)
    print("798 direct-gcd controls passed")
    n=1;both=0
    for Y in (2,3,5,7,11,13,17,19,23,29):
        n*=Y
        if Y<13:continue
        # Sparse windows plus anchor multiples. These are proxy minima only.
        offsets=list(range(-8,9)) if Y<=23 else [-2,-1,0,1,2]
        candidates=sorted(set([n+h for h in offsets]+[2*n,3*n]))
        rows=[]
        for m in candidates:
            D=isqrt(m-1)
            L=min(D+1,max(4*Y+1,isqrt(D)+1))
            F=max(1,m.bit_length())  # exact finite surrogate, not floor(log n)
            row=scan(m,L,F,2,2*L,1,False)
            rows.append((m,L,F,row))
            if row[5]>m and row[6]>m:
                both+=1
                if both==1:
                    # Explicit falsifier to "Q>n is impossible" in both bands.
                    scan(m,L,F,2,2*L,1,True)
                    print(f"first simultaneous CRT compression n={m} L={L} F={F} "
                          f"joint={float(row[0]):.9f} Qlo_bits={row[5].bit_length()} Qhi_bits={row[6].bit_length()}")

        best=min(rows,key=lambda r:r[3][0])
        bd=min(rows,key=lambda r:r[3][2])
        bl=min(rows,key=lambda r:r[3][1])
        m,L,F,(v,lo,de,nlo,nhi,qlo,qhi,ml,mh,fr)=best
        print(f"Y={Y} tested={len(rows)} joint_min_n={m} L={L} F={F} "
              f"joint={float(v):.9f} lower={float(lo):.9f} deep={float(de):.9f} "
              f"labels={nlo},{nhi} log2_moduli={qlo.bit_length()},{qhi.bit_length()} "
              f"fringe={float(fr):.9f} low_only_n={bl[0]} deep_only_n={bd[0]} "
              f"joint_at_deep_min={float(bd[3][0]):.9f}")
        if qlo>m and qhi>m:
            print(f"  actual simultaneous compressed modulus control n={m}")
    print(f"simultaneously compressed signatures among tested candidates={both}")
if __name__=="__main__":main()
