from collections import defaultdict
from fractions import Fraction as Q
from math import gcd, isqrt

def check(ok, msg):
    if not ok: raise AssertionError(msg)

def factors(x):
    p=2
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0: x//=p
        p+=1
    if x>1: yield x

def trace(n):
    B=[0]; E={}; O={}
    for d in range(1,isqrt(n-1)+1):
        if gcd(d,n)>1: continue
        W=tuple(sorted({p for a in B[1:] for p in factors(gcd(n-d,n-a))}))
        if W:
            check(all(O[p]<d and (d-O[p])%p==0 for p in W),'owner')
            E[d]=W
        else:
            B.append(d)
            for p in factors(n-d):
                check(p not in O,'owner uniqueness')
                O[p]=d
    return B,E,O

def excess(S,O,T):
    h=defaultdict(Q)
    for p in S:
        if O[p]>1: h[O[p]]+=Q(1,p)
    return sum((max(v-T/a,0) for a,v in h.items()),Q(0))

def covers(S,E): return all(S.intersection(w) for w in E.values())
def delta(p,a,T): return max(Q(1,p)-T/a,0)

n=1
for y in (2,3,5,7,11,13,17,19,23):
    n*=y; B,E,O=trace(n)
    F={w[0] for w in E.values() if len(w)==1}; L={w[0] for w in E.values()}
    Z={p for p in O if O[p]==1}; C=F|Z
    R={d:w for d,w in E.items() if not C.intersection(w)}
    check(covers(L,E) and F<=L,'positive: least covers')
    if y<=17: check(not R and not (L-F-Z),'early exact optimum')
    if y<=5: check(B==[0,1] and not E,'boundary')
    if y==19:
        check(L-F-Z=={149} and not R,'19 optional and residual')
        check(E[2621]==(149,151,431) and O[149]==1429 and 151 in F,'19 witness')
        check([d for d,w in E.items() if w[0]==149]==[2621],'19 all uses')
        check(not any(O[q]==1429 for q in F),'19 empty forced owner')
        check(covers(L-{149},E),'19 deletion')
        check(excess(L,O,Q(2))-excess(C,O,Q(2))==Q(1131,212921),'19 strict falsifier')
        check(not covers(C-{151},E),'mandatory perturbation')
        for T in (Q(0),Q(2),Q(1429,149),Q(10)):
            check(excess(L,O,T)==excess(C,O,T)+delta(149,1429,T),'19 formula samples')
    if y==23:
        check(R=={8849:(659,673)} and L-F-Z=={659},'23 residual')
        check(O[659]==941 and O[673]==773,'23 owners')
        check(not any(O[q] in (941,773) for q in F),'23 empty forced owners')
        check(not covers(C,E) and covers(C|{659},E) and covers(C|{673},E),'23 perturbation pair')
        for T in (Q(0),Q(1),Q(773,673),Q(941,659),Q(2)):
            a,b=delta(659,941,T),delta(673,773,T)
            check(b<=a and excess(C|{673},O,T)==excess(C,O,T)+b,'23 optimum formula samples')
            check(excess(L,O,T)==excess(C,O,T)+a,'23 least formula samples')
    print(y,n,len(B)-2,len(E),len(R))
print('PASS: exact trace, controls, perturbations, least-choice null refuted')
