from fractions import Fraction
from math import gcd, prod, isqrt

def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))

def check(D, lift):
    n = 1 + prod(range(1, 2*D, 2)) * (2*(D*D+D+lift)+1)
    if not (n % 2 == 0 and D*D < n):
        raise ValueError("height/parity")
    selected = [0]
    for d in range(1, D+1):
        if all(gcd(n-d,n-a)==1 for a in selected):
            selected.append(d)
    expected = [0,1] + [1+2**k for k in range(1,D.bit_length()) if 1+2**k<=D]
    if selected != expected:
        raise ValueError((D,selected,expected))
    cost = sum((Fraction(1,d) for d in selected[1:]),Fraction())
    if cost > 2:
        raise ValueError("prefix weight")
    rejected = []
    for p in range(3,(D-1)//2+1):
        if not prime(p):
            continue
        d=1+2*p
        if d in selected or gcd(n-d,n)!=1 or gcd(n-d,n-1)%p!=0:
            raise ValueError("owner-one row")
        if any((n-d)%q==0 for q in range(2,d//4+1) if prime(q)):
            raise ValueError("quarter roughness")
        rejected.append((d,p))
    W=sum((Fraction(1,d) for d,p in rejected),Fraction())
    H=sum((Fraction(1,p) for d,p in rejected),Fraction())
    if 3*W < H:
        raise ValueError("weighted lower bound")
    return len(rejected)

cases=rows=0
for D in range(2,151):
    for lift in (0,11):
        rows+=check(D,lift)
        cases+=1
for D in (256,512):
    rows+=check(D,0)
    cases+=1
print(f"PASS: {cases} independent gcd prefixes; {rows} single-owner quarter-rough rows")
