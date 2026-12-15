#!/usr/bin/env python3
"""Exact CRT/greedy regression for a same-owner unbounded-delay wall.
No floating point, third-party dependency, or assertion stripped under -O.
"""
from math import gcd, isqrt, lcm, prod


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def primes_to(N):
    sieve = bytearray([1]) * (N+1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(N)+1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b'\x00' * len(sieve[p*p:N+1:p])
    return [p for p in range(2,N+1) if sieve[p]]


def greedy(n, cutoff):
    # Independent direct-gcd anchored scan, no preassigned prime owners.
    selected = []
    for b in range(1,cutoff+1):
        if gcd(b,n)==1 and all(gcd(n-b,n-c)==1 for c in selected):
            selected.append(b)
    return selected


def construct(j, bump=1):
    a = 6*2**j + 4
    P = a//2
    targets = [p for p in primes_to(a-2) if p>P]
    require(bool(targets),'nonempty stage')
    Q=prod(targets)
    M=lcm(6,a)
    require(gcd(M,Q)==1,'CRT coprime moduli')
    t = ((a-1)*pow(M,-1,Q)) % Q
    n=1+M*(t+bump*Q)
    require(n>a*a and n%M==1,'CRT anchor + height')
    require(all(n%p==a%p for p in targets),'CRT target residues')
    return n,a,P,targets,Q,M


def check(j,bump):
    n,a,P,targets,Q,M=construct(j,bump)
    chosen=set(greedy(n,a))
    require(gcd(n,a)==1 and 1 in chosen and a not in chosen,
            'actual anchor-eligible but rejected target')
    require((n-1)%6==0 and (n-a)%3==0,'both actual earlier owners')
    require((n-a)%(3*Q)==0 and n-a>=3*Q,'exact CRT height cost')
    for p in targets:
        b=a-p
        require(1<b<p and b%2==1 and b not in chosen,
                'one earlier occurrence rejected')
        require((n-b)%2==0 and (n-1)%2==0,
                'rejection witnessed by positive owner 2 at offset 1')
        require((n-a)%p==0 and n%p!=0,'unacquired target prime at mark a')
        require(n%p==b and b+p==a,'j=1 exact candidate')
        require((n-a)%3==0 and (n-1)%3==0,
                'same positive blocker 3 at offset 1')
        for c in chosen:
            if c<a:
                require((n-c)%p!=0,'no earlier accepted prime owner')
    return a,len(targets),len(str(n)),len(chosen)


def main():
    total=0
    for j in range(1,9):
        result=check(j,1)
        perturbed=check(j,2)  # independent large CRT lift
        require(result[:2]==perturbed[:2],'CRT perturbation pair')
        total+=result[1]+perturbed[1]
        print('stage',j,'offset',result[0],'delayed primes',result[1],
              'endpoint digits',result[2],'selected prefix',result[3])

    n,a,_,_,_,_=construct(2)
    require((n-1)%3==0 and a%3==1 and (n-a)%3==0,
            'actual 3-blocker')
    require((n-(a+2))%3 !=0,
            'null: shift offset destroys common-3 divisibility')
    require((n+1-1)%2 !=0,
            'null: change endpoint parity destroys earlier 2 block')
    for j in range(1,9):
        a=6*2**j+4
        require((a-1)%3==0 and a-1>3,
                'boundary: offset a-1 is composite, not selected prime')
    print('PASS: 16 CRT endpoints,',total,
          'delayed-prime incidences; direct greedy, perturbation and null checks')


if __name__ == '__main__':
    main()
