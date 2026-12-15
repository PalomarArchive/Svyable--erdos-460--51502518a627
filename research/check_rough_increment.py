from fractions import Fraction as Q
from math import isqrt

N=1200
prime=[True]*(N+2)
prime[0]=prime[1]=False
for k in range(2,isqrt(N+1)+1):
    if prime[k]:
        prime[k*k::k]=[False]*len(prime[k*k::k])
P=[k for k in range(2,N+2) if prime[k]]
lpf=list(range(N+2))
lpf[1]=N+2
for k in reversed(P):
    for x in range(k,N+2,k):
        lpf[x]=k

def I(n,a):
    return int(0<a<n and lpf[n-a]>a)

def F(n):
    return sum((Q(1,a) for a in range(1,n) if I(n,a)),Q())

prev=F(2)
first_symmetric_failure=None
for n in range(2,N+1):
    nxt=F(n+1)
    j=nxt-prev
    defect=sum((Q(1,p) for p in P if p<=n and (n+1)%p==0 and I(n,p-1)),Q())
    transport=sum((Q(1,a*(a+1)) for a in range(2,n) if I(n,a)),Q())
    if j != Q(1,2)-transport-defect or j>Q(1,2):
        raise AssertionError((n,j))
    if abs(j)>Q(1,2) and first_symmetric_failure is None:
        first_symmetric_failure=n
    prev=nxt
if F(3)-F(2)!=Q(1,2) or F(6)-F(5)!=-Q(11,20) or first_symmetric_failure!=5:
    raise AssertionError("boundary/first failure")
print(f"{N-1} exact rational identity checks; sharp n=2; symmetric false n=5")
