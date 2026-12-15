from math import gcd, factorial, isqrt

def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
def factors(x):
    out=[]
    p=2
    while p*p<=x:
        if x%p==0:
            out.append(p)
            while x%p==0: x//=p
        p+=1
    if x>1: out.append(x)
    return out

eligible=0
equiv=0
forced=0
gain=0
for n in range(2,161):
    selected=[0]
    for d in range(1,n):
        actual=all(gcd(n-d,d-a)==1 for a in selected)
        if gcd(n-d,n)==1:
            eligible+=1
            all_clear=True
            for p in factors(n-d):
                c=(n-d)//p
                lhs=any(gcd(n-a,n)==1 and (n-a)%p==0 for a in range(1,d))
                rhs=any(gcd(c+j,n)==1 for j in range(1,(d-1)//p+1))
                if lhs!=rhs: raise AssertionError((n,d,p))
                equiv+=1
                all_clear &= not rhs
            if all_clear:
                if not actual: raise AssertionError((n,d))
                forced+=1
                if any(p<d for p in factors(n-d)): gain+=1
        if actual: selected.append(d)
print(dict(eligible=eligible,cofactor_equivalences=equiv,forced=forced,strict_gains=gain))
for K in range(1,5):
    H=K+2
    W=factorial(H)
    p=W+H+1
    while not prime(p): p+=1
    s=W-(H*p)%W
    d=(K+1)*p+s
    c=1+W*factorial(d)
    n=p*c+d
    if not (n%W==0 and gcd(n-d,n)==1 and p<n-d and K*p<d<H*p):
        raise AssertionError(K)
    # independent exact prefix, using gcd(n-a,n-b)=gcd(n-b,b-a)
    selected=[0]
    for a in range(1,d+1):
        if all(gcd(n-a,a-b)==1 for b in selected): selected.append(a)
    if selected[-1]!=d: raise AssertionError((K,d))
    print(dict(K=K,p=p,d=d,n_bits=n.bit_length(),prefix_selected=len(selected)-1))
