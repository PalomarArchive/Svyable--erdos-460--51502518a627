"""Finite replay of the exact matching characterization and owner barrier."""
from itertools import product
from math import gcd, isqrt, prod
from fractions import Fraction

def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

def primes(D):
    return [i for i in range(2,D+1) if all(i%j for j in range(2,isqrt(i)+1))]

def crt(rs):
    n,m=0,1
    for p,r in rs:
        n+=m*((r-n)*pow(m,-1,p)%p)
        m*=p
    return n,m

def scan(n,D):
    owners=[n]; out=[]
    for a in range(1,D+1):
        if all(gcd(n-a,b)==1 for b in owners):
            owners.append(n-a); out.append(a)
    return out

def matching(R,adj):
    own={}
    def visit(d,seen):
        for p in adj[d]:
            if p in seen: continue
            seen.add(p)
            if p not in own or visit(own[p],seen):
                own[p]=d; return True
        return False
    return all(visit(d,set()) for d in R)

masks=realized=crt_cases=0
for q in (7,11,13,17,19,23,29,31):
    ps=primes(4*q-1)
    P=[p for p in ps if q<=p<2*q]
    Q=[d for d in ps if 2*q<d<4*q]
    A={1,*P}
    adj={d:[p for p in P if d-2*p in A] for d in Q}
    # Enumerate the distinct effects of nonzero residues at each p,
    # independently of the matching algorithm. Replay one CRT per effect tuple.
    choices=[]
    for p in P:
        effects={}
        for r in range(1,p):
            e=tuple(d for d in Q if d-2*p in A and d%p==r)
            check(len(e)<=1,"one blocker, two targets")
            effects.setdefault(e,r)
        check(() in effects,"no neutral residue")
        choices.append(list(effects.items()))
    possible=set()
    for cs in product(*choices):
        R=frozenset(d for e,r in cs for d in e)
        residues=dict(zip(P,[r for e,r in cs]))
        n,m=crt([(p,0 if p<q else residues.get(p,1)) for p in ps])
        n+=m
        actual=set(scan(n,4*q-1))
        check(actual==A|(set(Q)-R),(q,n,R,actual))
        possible.add(R); crt_cases+=1
    for bits in range(1<<len(Q)):
        R=frozenset(d for i,d in enumerate(Q) if bits>>i&1)
        check(matching(sorted(R),adj)==(R in possible),(q,R))
        masks+=1; realized+=R in possible
    if q==11:
        check(adj[23]==adj[41]==[11],"Hall witness")
        check(frozenset({23}) in possible and frozenset({41}) in possible
              and frozenset({23,41}) not in possible,"Hall witness masks")
    print(f"q={q} candidates={len(Q)} feasible_masks={len(possible)}")
print(f"masks={masks} realized={realized} crt_effect_cases={crt_cases}")

# Construct exact middle blocking examples. D here is small; the
# unbounded weight statement uses the elementary harmonic series.
rows=0
for Y in (2,3,5,7,11):
    ps=primes(3000)
    q,p=[r for r in ps if r>Y][:2]
    M=prod(r for r in ps if r<=Y)
    D=min(3000,q+5*M*p)
    if D<q+M*p: continue
    n,m=crt([(r,0 if r<=Y else q if r==p else 1) for r in ps if r<=D])
    n+=((D*D-n)//m+1)*m if n<=D*D else 0
    check(n>D*D,"middle cutoff")
    chosen=list(range(q+M*p,D+1,M*p))
    # A gcd scan only as far as q establishes the actual owner.
    check(scan(n,q)==[1,q],"owner not acquired")
    for d in chosen:
        check(gcd(d,n)==1 and gcd(n-q,n-d)%p==0,"bad progression")
        rows+=1
    print(f"owner Y={Y} q={q} p={p} D={D} terms={len(chosen)} weight={sum((Fraction(1,d) for d in chosen),Fraction())}")
print(f"owner_progression_checks={rows}")
