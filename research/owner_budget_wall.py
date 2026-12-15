"""Exact CRT replay: unique non-anchor blocker, arbitrarily late owner.
No asserts: works under python3 -O. No claim about strict primorials.
"""
from fractions import Fraction
from math import gcd, isqrt, prod

def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

def primes_through(R):
    s = bytearray(b'\1') * (R+1)
    s[:2] = b'\0\0'
    for p in range(2, isqrt(R)+1):
        if s[p]:
            s[p*p:R+1:p] = b'\0' * ((R-p*p)//p+1)
    return [i for i in range(2,R+1) if s[i]]

def cluster(Y, K, min_delay):
    Q = max(64, 2*Y)
    while True:
        ps = primes_through(2*Q)
        p = next(r for r in ps if r > Y)
        qs = [r for r in ps if Q <= r < 2*Q and r % p == 2]
        if len(qs) >= K+1 and qs[0] >= min_delay*p:
            return p, qs[:K+1]
        Q *= 2

def crt(residues):
    n, M = 0, 1
    for r, v in residues.items():
        n += M*((v-n)*pow(M,-1,r) % r)
        M *= r
    return n + ((max(residues)**2 - n)//M+1)*M if n <= max(residues)**2 else n

def direct(n, R, ps):
    B, witnesses = [], {}
    for a in range(1,R+1):
        if gcd(a,n) != 1:
            continue
        bad = [(b, gcd(n-a,n-b)) for b in B]
        bad = [(b,g) for b,g in bad if g>1]
        if not bad:
            B.append(a)
        else:
            witnesses[a] = {(b,r) for b,g in bad for r in ps if g%r == 0}
    return B,witnesses

def residue_scan(R, residues):
    owners = {p:0 for p,v in residues.items() if v==0}
    hits = [[] for _ in range(R+1)]
    for p,v in residues.items():
        for a in range(v or p,R+1,p):
            hits[a].append(p)
    B,witnesses = [],{}
    for a in range(1,R+1):
        bad = {(owners[p],p) for p in hits[a] if p in owners}
        if any(b==0 for b,p in bad):
            continue
        if bad:
            witnesses[a] = bad
        else:
            B.append(a)
            for p in hits[a]:
                owners[p] = a
    return B,witnesses

def main():
    for Y,K,delay in [(2,4,10),(5,8,20),(11,12,30),(19,16,40),(29,24,50)]:
        p,qs=cluster(Y,K,delay)
        q,R=qs[0],qs[-1]
        ps=primes_through(R)
        residues={r:(2 if r==p else 1 if r in qs else 0) for r in ps}
        n=crt(residues)
        check(n>R*R and all(n%r==v for r,v in residues.items()),"CRT")
        check(n%prod(r for r in ps if r<=Y)==0,"primorial multiple")
        B,W=residue_scan(R,residues)
        B2,W2=direct(n,R,ps)
        check((B,W)==(B2,W2),"scanner disagreement")
        check([a for a in B if a<=Y]==[1] and q in B,"prefix/owner")
        check(all(W.get(d)=={(q,p)} for d in qs[1:]),"unique prime/owner")
        ratio=q*sum((Fraction(1,d) for d in qs[1:]),Fraction(0))
        check(ratio>Fraction(K,2) and q>=delay*p,"charge/delay")
        print(f"Y={Y} p={p} q={q} R={R} K={K} n_bits={n.bit_length()} "
              f"charge_ratio={float(ratio):.6f} delay={q/p:.3f}")
    print("PASS: 5 CRT constructions, two independent exact scans, all witnesses unique")

if __name__=="__main__":
    main()
