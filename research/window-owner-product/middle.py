"""Disjoint-window weighted lower bounds on actual primorial middle prefixes."""
from fractions import Fraction
from math import gcd, isqrt, prod
from replay import capacity, require


def prime_list(limit):
    sieve = bytearray(b"\x01")*(limit+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00"*((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if sieve[p]]


def middle(n,Y):
    D=isqrt(n-1)
    # Direct anchored gcd scan of the relevant prefix.
    selected=[]
    for d in range(D+1):
        if all(gcd(n-d,n-a)==1 for a in selected):
            selected.append(d)
    # Independent reservation sieve: only factors <= D can block a later
    # offset in this prefix, since any blocker divides the difference.
    blocked=bytearray(D+1)
    replay=[]
    ps=prime_list(D)
    for d in range(D+1):
        if not blocked[d]:
            replay.append(d)
            for p in ps:
                if p>D-d:
                    break
                if (n-d)%p==0:
                    blocked[d+p::p]=b"\x01"*((D-d-p)//p+1)
    require(replay==selected,("prefix disagreement",n,Y))
    S=set(selected)
    actual=Fraction(0)
    lower=Fraction(0)
    positive=0
    windows=0
    for L in range(Y+1,D+1,Y+1):
        U=min(L+Y,D)
        rows=[d for d in range(L,U+1) if gcd(n-d,n)==1]
        owners=[a for a in selected if 0<a<L]
        C=prod(capacity(n,rows,owners).values())
        K=0
        power=Y+1
        while power<=C:
            power*=Y+1
            K+=1
        accepted=[d for d in rows if d in S]
        floor=max(0,len(rows)-K)
        require(floor<=len(accepted),("count",n,Y,L))
        lower+=Fraction(floor,U)
        actual+=sum((Fraction(1,d) for d in accepted),Fraction(0))
        positive+=floor>0
        windows+=1
    require(lower<=actual,("weight",n,Y))
    return D,windows,positive,lower,actual


if __name__=="__main__":
    n=1
    print("Y,D,windows,positive_windows,lower,actual,ratio")
    for Y in (2,3,5,7,11,13,17,19,23):
        n*=Y
        if Y<5:
            continue
        D,w,p,low,actual=middle(n,Y)
        print(f"{Y},{D},{w},{p},{float(low):.9f},{float(actual):.9f},"
              f"{float(low/actual) if actual else 0:.6f}")
