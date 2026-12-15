from math import gcd, isqrt, prod

def require(x, msg):
    if not x:
        raise AssertionError(msg)

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def factors(n):
    out=[]
    for d in range(2,isqrt(n)+1):
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        if d*d>n: break
    if n>1: out.append(n)
    return out

def crt(rows):
    a,m=0,1
    for b,q in rows:
        require(gcd(m,q)==1, ('CRT',m,q))
        a+=m*((b-a)*pow(m,-1,q)%q)
        m*=q
    return a,m

def build(M,qs,K,sign=-1):
    J=len(qs); W=M*prod(qs)
    r,_=crt([(1,M)]+[(1-j*sign,q) for j,q in enumerate(qs)])
    if r<=1: r+=W
    ps=[]; i=1
    while len(ps)<K:
        p=i*W+sign; i+=1
        if p>max(r,J) and prime(p): ps.append(p)
    rows=[(0,M)]+[(1,q) for q in qs]+[(r,p) for p in ps]
    used=set(factors(M)+qs+ps)
    ds={(i,j):r+j*p for i,p in enumerate(ps) for j in range(J)}
    good={(i,j):d for (i,j),d in ds.items() if gcd(d,M)==1}
    for s in sorted(set(s for d in good.values() for s in factors(d))-used):
        rows.append((1,s))
    a,L=crt(rows); D=max(r+J*p for p in ps)
    n=a+L*(1+D*D//L)
    require(D*D<n, 'strict height')
    require(n%M==0, 'wheel')
    require(all((n-1)%q==0 for q in qs), 'owner incidence')
    require(all(n%p==r for p in ps),'first hits')
    require(all(gcd(n,d)==1 for d in good.values()),'eligibility')
    require(all((n-d)%qs[j]==0 and (n-d)%ps[i]==0 for (i,j),d in ds.items()),'rectangular incidences')
    S=[0]
    for d in range(1,D):
        if all(gcd(n-d,n-b)==1 for b in S): S.append(d)
    require(1 in S,'owner 1 selected')
    ss=set(S)
    for (i,j),d in ds.items():
        require(d not in ss,'slot accepted')
        require(all((n-b)%ps[i]!=0 for b in S if b<r+J*ps[i]),'early target acquisition')
    for j in range(1,J):
        require(len({ds[i,j] for i in range(K)})==K,'distinct rows in column')
    return dict(M=M,qs=qs,ps=ps,r=r,n=n,D=D,eligible=len(good),all_slots=len(ds),selected=len(S),eligible_nonzero_slots=sum(j>0 for i,j in good))

if __name__=='__main__':
    for args in [(2,[3,5,7],3),(6,[5,7,11],3),(2,[3,5,7],8)]:
        print(build(*args))
    print('PASS: rectangular reuse in actual anchored greedy scans')
