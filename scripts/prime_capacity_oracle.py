from fractions import Fraction
from math import gcd, isqrt

def primes(n):
    sieve = bytearray(b'\x01') * n
    sieve[:2] = b'\x00' * min(2, n)
    for p in range(2, isqrt(max(n-1,0))+1):
        if sieve[p]:
            sieve[p*p:n:p] = b'\x00' * len(range(p*p,n,p))
    return [p for p in range(2,n) if sieve[p]]

def run():
    cases = deadlines = interval_checks = strict_pairs = 0
    for n in range(1,401):
        ps = primes(n)
        for b in (False,True):
            A = []
            used = n if b else 1
            for m in range(n-1,0,-1):
                if gcd(m,used)==1:
                    A.append(m)
                    used *= m
            rough = {m for m in A if not any(m%p==0 for p in ps if p<=n-m)}
            proper = set(A)-rough
            W = sum((Fraction(1,n-m) for m in A),Fraction(0))
            P = sum((Fraction(1,n-m) for m in proper),Fraction(0))
            R = W-P
            owners = {}
            ts = {}
            for p in ps:
                if b and n%p==0:
                    continue
                t=p
                while t*p<n:
                    t*=p
                ms=[m for m in A if m%p==0]
                assert len(ms)==1 and ms[0]>=t,(n,b,p,t,ms)
                owners[p]=ms[0]; ts[p]=t; deadlines+=1
            for p in owners:
                for q in owners:
                    if p<q and p*q<n and ((n-1)//(p*q))*(p*q)<max(ts[p],ts[q]):
                        assert owners[p]!=owners[q],(n,b,p,q,ts,owners)
                        assert Fraction(1,n-ts[p])+Fraction(1,n-ts[q])<=W
                        strict_pairs+=1
            Q=[p for p in owners if p*p>=n]
            assert len({owners[p] for p in Q})==len(Q)
            assert sum((Fraction(1,n-ts[p]) for p in Q),Fraction(0))<=W
            assert sum((Fraction(1,n-p) for p in Q),Fraction(0))<=W
            U=[p for p in Q if owners[p] in proper]
            assert R+sum((Fraction(1,n-ts[p]) for p in U),Fraction(0))<=W
            if n>=9:
                I=[p for p in ps if 2*p+2<=n<3*p]
                assert all(p in owners and owners[p] in proper for p in I)
                assert len({owners[p] for p in I})==len(I)
                assert Fraction(len(I),n)<=sum((Fraction(1,n-p) for p in I),Fraction(0))<=P
                interval_checks+=1
            cases+=1
    print(f'PASS: {cases} inputs/conventions, {deadlines} prime-power deadlines, {interval_checks} collective interval bounds, {strict_pairs} strict deadline-separated pairs')

if __name__=='__main__':
    run()
