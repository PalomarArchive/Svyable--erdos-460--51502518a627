"""Exact rational checks of maximum-height amplification on actual scans."""
from fractions import Fraction as Q
from replay_late_cuts import graph, subsets, mass
from replay_scale_reuse import check

def cap(U,L,A,f):
    return sum((Q(max((f[a] for a in L[d]&A),default=0),d) for d in U),Q())

def layered(U,L,A,f):
    return sum((mass({d for d in U if any(f[a]>i for a in L[d]&A)})
                for i in range(max((f[a] for a in A),default=0))),Q())

def candidate(n,stop,B):
    _,P,_,L=graph(n,stop)
    T=set(L)
    owners=lambda U:set().union(*(L[d] for d in U))
    def score(A):
        U={d for d in T if L[d]<=A}
        return mass(U)-B*sum((P[a] for a in owners(U)),Q()),U
    _,U=max(map(score,subsets(owners(T))),key=lambda x:x[0])
    count=0
    for A in subsets(owners(U)):
        for f in ({a:1 for a in A},{a:a for a in A},
                  {a:(a*a+3*n)%23 for a in A},{a:a%7 for a in A}):
            rhs=cap(U,L,A,f)
            check(rhs==layered(U,L,A,f),n,B,A,f)
            check(B*sum((f[a]*P[a] for a in A),Q())<=rhs,n,B,A,f)
            count+=1
    return count

def strict_examples(n,stop,rows):
    _,P,_,L=graph(n,stop)
    U=set(L) if rows is None else rows
    O=set().union(*(L[d] for d in U))
    bad=[]
    for A in subsets(O):
        D={d for d in U if L[d]&A}
        lhs=sum((a*P[a] for a in A),Q())
        check(lhs+mass(D)<=len(D),n,A)
        rhs=cap(U,L,A,{a:a for a in A})
        if lhs>rhs: bad.append((A,lhs-rhs))
    check(bad,n)
    print(n,"all old group tests pass; maximum-height failures",bad)
    return {frozenset(a) for a,_ in bad}

if __name__=="__main__":
    tests=sum(candidate(n,n-1,B) for n in range(2,121) for B in (1,2))
    tests+=candidate(234,233,1)
    tests+=candidate(17209,130,1)
    check(strict_examples(17209,130,{24,44,54,60,66,74,80,84,104,108,122,126})
          =={frozenset({14,38})},17209)
    check(strict_examples(234,233,None)
          =={frozenset({17,25}),frozenset({17,19,25})},234)
    print("AMPLIFICATION_REPLAY=0",tests,"exact potential tests")

