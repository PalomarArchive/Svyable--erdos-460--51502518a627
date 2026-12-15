from math import gcd

def factors(x):
    out=[]
    p=2
    while p*p<=x:
        if x%p==0:
            out.append(p)
            while x%p==0:
                x//=p
        p+=1
    if x>1:
        out.append(x)
    return out

counts=dict(quarter=0,rejected=0,wheel=0,wheel_extra=0,mod3_extra=0)
for n in range(4,1001,2):
    owner={}
    for d in range(n):
        ps=factors(n-d)
        selected=all(p not in owner for p in ps)
        if d>0 and gcd(n-d,n)==1 and all(d<4*p for p in ps):
            counts['quarter']+=1
            bad=[p for p in ps if 2*p<d and owner.get(p)==d-2*p]
            if selected==bool(bad):
                raise AssertionError((n,d,ps,bad))
            if not selected:
                counts['rejected']+=1
            wheel=all(2*p>=d or gcd(n-(d-2*p),n)>1 for p in ps)
            if wheel:
                if not selected: raise AssertionError((n,d,'wheel'))
                counts['wheel']+=1
                if any(2*p<=d for p in ps):
                    counts['wheel_extra']+=1
                    if n%3==0 and all(2*p>=d or d%3==(2*p)%3 for p in ps):
                        counts['mod3_extra']+=1
        if selected:
            for p in ps:
                owner[p]=d
    if n==10 and owner[3]!=1: raise AssertionError('two strides')
    if n==16 and owner[3]!=1: raise AssertionError('four strides beyond cutoff')
    if n==18 and owner[5]!=13: raise AssertionError('strict gain')
expected=dict(quarter=37100,rejected=1129,wheel=31721,wheel_extra=2414,mod3_extra=2293)
if counts!=expected: raise AssertionError(counts)
print(counts)
