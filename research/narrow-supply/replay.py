from math import gcd
def factors(x):
    out=[]
    d=2
    while d*d<=x:
        if x%d==0:
            out.append(d)
            while x%d==0: x//=d
        d+=1
    if x>1: out.append(x)
    return out
checks=delayed=tight=0
witness=None
for n in range(3,401):
    fs={d:factors(n-d) for d in range(n-1)}
    owner={}
    for d in range(n-1):
        if all(p not in owner for p in fs[d]):
            for p in fs[d]: owner[p]=d
    for L in sorted({2,3,5,7,11, max(2,int(n**.5)), max(2,int(n**(1/3)))}):
        K=0
        while L**(K+1)<n: K+=1
        for D in range(1,n-1,L):
            B=min(n-2,D+L-1)
            rows=[d for d in range(D,B+1) if gcd(n-d,n)==1 and min(fs[d])>=L]
            paid={}
            for d in rows:
                p=min(fs[d],key=lambda p:owner[p])
                a=owner[p]
                if not 0<a<=d: raise AssertionError((n,L,d,p,a))
                paid.setdefault(a,[]).append(p)
                if a<d:
                    delayed+=1
                    if witness is None: witness=(n,L,D,d,p,a)
            for ps in paid.values():
                if len(ps)!=len(set(ps)) or len(ps)>K: raise AssertionError((n,L,D,ps,K))
            C=len({a for a in owner.values() if 0<a<=B})
            if len(rows)>K*C: raise AssertionError((n,L,D,rows,K,C))
            if rows and len(rows)==K*C: tight+=1
            checks+=1
print(dict(interval_checks=checks, delayed=delayed,tight=tight,first_delayed=witness))
assert gcd(15,22)==gcd(9,22)==1 and min(factors(15))==min(factors(9))==3
# Anchor-coprime hypothesis is indispensable for positive owner payment.
assert gcd(12,18)>1 and min(factors(12))>=2
