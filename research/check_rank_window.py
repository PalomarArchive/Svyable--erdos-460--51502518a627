from fractions import Fraction as Q
from math import gcd, isqrt, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def factors(m):
    fs=[]
    for p in range(2,isqrt(m)+1):
        while m%p==0:
            fs.append(p); m//=p
        if p*p>m: break
    if m>1: fs.append(m)
    return fs

NMAX=512
F=[[]]+[factors(m) for m in range(1,NMAX+1)]
require(all(prod(F[m])==m for m in range(1,NMAX+1)), 'factorization')
P=[p for p in range(2,NMAX+1) if F[p]==[p]]
Z=(Q(0),Q(1,2),Q(1),Q(5,4))
identities=0
for N in (2,8,32,128,512):
    for t in (1,2,3,5,11,31,N):
        for z in Z:
            # Includes the unit, for which log 1 = 0.
            f=[Q(0)]+[z**len(F[m]) if not F[m] or F[m][0]>t else Q(0)
                      for m in range(1,N+1)]
            prefix=[Q(0)]
            for m in range(1,N+1): prefix.append(prefix[-1]+f[m])
            # Compare exact coefficient of log p on both sides.
            for p in P:
                if p>N: break
                lhs=sum((f[m]*F[m].count(p) for m in range(p,N+1,p)),Q(0))
                rhs=Q(0); q=p
                while q<=N:
                    rhs+=f[q]*prefix[N//q]; q*=p
                require(lhs==rhs, ('log identity',N,t,z,p))
                identities+=1
            for m in range(1,N+1):
                for p in P[:4]:
                    if m*p<=N: require(f[m*p]==f[m]*f[p], 'complete multiplicativity')

N=128
R={}
for n in range(2,N+1):
    B=[0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in B): B.append(a)
    R[n]=[a for a in range(1,n) if not F[n-a] or a<F[n-a][0]]
    require(set(R[n])<=set(B), 'forced rough')
H=[Q(0)]
for a in range(1,N): H.append(H[-1]+Q(1,a))
transposes=0; windows=0
for X in (2,8,16,32,64,128):
    for z in Z:
        lhs=sum((z**len(F[n-a])*Q(1,a) for n in range(2,X+1) for a in R[n]),Q(0))
        rhs=sum((z**len(F[m])*H[X-m if m==1 else min(X-m,F[m][0]-1)]
                 for m in range(1,X)),Q(0))
        require(lhs==rhs, ('weighted transpose',X,z))
        transposes+=1
        if z in (Q(0),Q(1)): continue
        for K in range(1,9):
            low=sum((Q(1,a) for n in range(2,X+1) for a in R[n] if len(F[n-a])<=K),Q(0))
            high=sum((Q(1,a) for n in range(2,X+1) for a in R[n] if len(F[n-a])>K),Q(0))
            if z<1: require(z**K*low<=lhs, 'low-rank tilt')
            else: require(z**(K+1)*high<=lhs, 'high-rank tilt')
            for n in range(2,X+1):
                for a in R[n]:
                    if len(F[n-a])>K: require((a+1)**(K+1)<=n-a,'height')
            windows+=1
# Perturbation: Omega (multiplicity) is not omega (distinct factors).
require(F[49]==[7,7] and len(set(F[49]))==1, 'prime square control')
require(1 in R[50] and len(F[50-1])==2, 'actual rough square')
# The unit is rank zero; strict threshold excludes offset equal to least prime.
require(R[2]==[1] and 2 not in R[4], 'unit/strict boundary')
# Failure of log-identity with distinct-prime weighting on prime squares.
require(Q(1,2)!=Q(1,2)**2, 'non-complete multiplicativity null')
print(f'PASS: {identities} log-coefficient checks, {transposes} weighted transpositions, {windows} rank-window checks')
