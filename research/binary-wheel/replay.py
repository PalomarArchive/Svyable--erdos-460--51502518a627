#!/usr/bin/env python3
from fractions import Fraction
from itertools import product
from math import gcd, prod, isqrt

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def primes(D):
    return [p for p in range(2,D+1)
            if all(p%q for q in range(2,isqrt(p)+1))]

def greedy(n, D):
    s=[0]
    for a in range(1,min(n,D+1)):
        if all(gcd(n-a,n-b)==1 for b in s):
            s.append(a)
    return s

def eligible(n,a):
    return gcd(a,n)==gcd(a-1,n-1)==1

def crt_wheel(D,E):
    ps=primes(D)
    B=prod(ps)
    r=sum((B//p)*pow(B//p,-1,p) for p in ps if p in E)%B
    n=B+r
    require(B<=n<2*B and n>D,("height",n,D))
    require(n*(n-1)%B==0,("product",n,D))
    for p in ps:
        require(n%p==int(p in E),("CRT",n,p))
    return n

def smooth(m,E):
    for p in E:
        while m%p==0:
            m//=p
    return m==1

def wheel_test(n,D,s):
    require(all(n%p==0 or (n-1)%p==0 for p in primes(D)),("wheel",n,D))
    for a in range(2,min(n,2*D+4)):
        require((a in s)==eligible(n,a),("formula",n,D,a,s))

boundary=None
converse=None
scan_count=wheel_count=0
for n in range(2,501):
    s=greedy(n,n-1)
    scan_count+=1
    ps=primes(n)
    for D in range(2,n):
        if all(n%p==0 or (n-1)%p==0 for p in ps if p<=D):
            wheel_test(n,D,s)
            wheel_count+=1
            a=2*D+4
            if boundary is None and a<n and eligible(n,a) and a not in s:
                boundary=(n,D,a,s)
        elif (converse is None and 2*D+3<n
              and all((a in s)==eligible(n,a) for a in range(2,2*D+4))):
            converse=(n,D,s)
require(boundary==(11,2,8,[0,1,2,4,10]),boundary)
require(converse==(14,3,[0,1,3,5,9,13]),converse)
require(7 in greedy(12,7),"inclusive boundary")
fake=[0,1,4,8,10]
require(all(gcd(11-a,11-b)==1 for a in fake for b in fake if a!=b),"fake independent")
require(all(any(gcd(11-a,11-b)>1 for b in fake) for a in range(11) if a not in fake),"fake maximal")
require(2 not in fake and all(gcd(11-2,11-b)==1 for b in fake if b<2),"fake violates chronology")

mask_count=0
for D in (3,5,7,11,13,17,19):
    ps=primes(D)
    for mask in product((0,1),repeat=len(ps)):
        E={p for p,t in zip(ps,mask) if t}
        F=set(ps)-E
        n=crt_wheel(D,E)
        s=greedy(n,2*D+3)
        wheel_test(n,D,s)
        for a in range(2,D+1):
            require((a in s)==(smooth(a,E) and smooth(a-1,F)),("smooth",n,D,a,E,s))
        mask_count+=1

# Toy finite batch: old E={2}, reserve q_1=3 and q_2=5,
# new p=13 satisfies both inverse residues. These are actual CRT
# endpoints, not a simulation of the analytic small-mass constants.
D=29; E={2,3,5,13}; n=crt_wheel(D,E); s=greedy(n,2*D+3)
wheel_test(n,D,s)
require(13%3==1 and (2*13)%5==1,"inverse residues")
require(13 not in s and 26 not in s,"reservation obstruction")
require(gcd(n-1,n-13)%3==0 and gcd(n-1,n-26)%5==0,"actual owner one")
w=sum((Fraction(1,a) for a in s if 0<a<=D),Fraction())
print("PASS",scan_count,"complete scans;",wheel_count,"wheel tests;",
      mask_count,"CRT masks; sharp boundary",boundary[:3],
      "converse",converse[:2],"toy endpoint",n,"prefix mass",w)
