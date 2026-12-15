#!/usr/bin/env python3
"""Exact CRT and direct-gcd greedy tests for half-rough boundary adversary.
The unbounded-prime argument is a written proof, not tested by finite cases.
All gates use require() and stay enabled under Python -O.
"""
from math import gcd, isqrt


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p:n + 1:p] = bytes(len(sieve[p * p:n + 1:p]))
    return [p for p in range(2, n + 1) if sieve[p]]


def crt(items):
    x = 0
    m = 1
    for mod, residue in items:
        require(gcd(m, mod) == 1, 'pairwise coprime CRT moduli')
        x += ((residue - x) * pow(m, -1, mod) % mod) * m
        m *= mod
        require(x % mod == residue % mod, 'CRT new residue')
    return x, m


def greedy(n, a, anchored):
    chosen = []
    for d in range(1, a + 1):
        if anchored and gcd(d, n) != 1:
            continue
        if all(gcd(n-d, n-b) == 1 for b in chosen):
            chosen.append(d)
    return set(chosen)


def instance(q, lift):
    require(q >= 5 and q in primes_to(q), 'prime q')
    a = 2*q + 1
    targets = [p for p in primes_to(a - 1) if q < p < a-2]
    conditions = [(2,0), (a,1), (q,1)]
    conditions += [(p,a % p) for p in targets]
    conditions += [(ell,(a+1) % ell) for ell in primes_to(q-1)
                   if ell > 2 and a % ell]
    x, modulus = crt(conditions)
    n = x + lift*modulus
    if n <= a*a:
        n += modulus*((a*a-n)//modulus + 1)
    require(n>a*a and n%2==0 and n%a==1 and n%q==1,
            'endpoint CRT and strict height')
    mark = n-a
    require(mark%q == 0, 'least prime candidate')
    require(all(mark % ell for ell in primes_to(q-1)),
            'no prime factors strictly below q')
    require(gcd(n,a)==1, 'anchored target eligibility')
    results=[]
    for anchored in (True,False):
        chosen=greedy(n,a,anchored)
        require(1 in chosen and a not in chosen, 'actual selected first owner/rejection')
        if not anchored:
            require(2 in chosen, 'unanchored positive 2-owner')
        require((n-1)%q==0 and mark%q==0,
                'same selected q-owner blocks a')
        for p in targets:
            b=a-p
            require(4<=b<p and b%2==0 and n%p==b,
                    'single earlier prime occurrence is even')
            require(b not in chosen, 'earlier occurrence not selected')
            require(all((n-c)%p for c in chosen if c<a),
                    'target prime not acquired earlier')
            require(mark%p==0, 'target prime divides common mark')
            if anchored:
                require(gcd(n,b) > 1, 'anchor actually excludes earlier row')
            else:
                require((n-b)%2==0 and (n-2)%2==0,
                        'positive 2-owner rejects earlier row')
        results.append(len(chosen))
    return len(targets), len(str(n)), results


def controls():
    # Terminal prime a-2 must be excluded to get both-convention claim.
    q=19; a=2*q+1; p=a-2
    require(p in primes_to(p), 'terminal prime 37')
    conditions=[(2,0),(a,1),(q,1),(p,a%p)]
    x,m=crt(conditions)
    n=x+m*max(1,(a*a-x)//m+1)
    unanchored=greedy(n,a,False)
    anchored=greedy(n,a,True)
    require(2 in unanchored and (n-2)%p==0,
            'without the exclusion p already acquired at offset 2')
    require(2 not in anchored and gcd(n,2)>1,
            'anchor-specific boundary')
    # At d=a the prime q is smaller than d/2 by exactly 1/2.
    require(2*q==a-1 and 2*q<a and 2*(q+1)>a,
            'strict half-rough boundary')
    # The short wheel Y=2 is real: n even, mark n-a odd.
    require(n%2==0 and (n-a)%2==1, 'parity boundary')


def main():
    controls()
    runs=incidences=0; maximum=0
    for q in primes_to(101):
        if q<5: continue
        for lift in (1,2):
            count, ndigits, owners=instance(q,lift)
            runs+=1; incidences+=count
            maximum=max(maximum,count)
        print(f'q={q:3d} a={2*q+1:3d} targets={count:2d} endpoint_digits={ndigits:3d}')
    print(f'PASS: {runs} exact CRT endpoints, {incidences} repeated delayed-prime incidences, '
          f'maximum={maximum}; both greedy conventions, boundary and perturbation controls')


if __name__=='__main__':
    main()
