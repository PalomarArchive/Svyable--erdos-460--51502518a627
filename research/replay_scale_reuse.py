"""Exact finite checks independent of the Lean proofs."""
from fractions import Fraction as Q
from math import factorial, gcd, isqrt


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def factors(n):
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def scan(n, stop):
    chosen = [0]
    for d in range(1, stop+1):
        if all(gcd(n-d, n-a) == 1 for a in chosen):
            chosen.append(d)
    return set(chosen)


def mass(ds):
    return sum((Q(1, d) for d in ds), Q())


def budget(n):
    G = scan(n, n-1) - {0}
    lg = n.bit_length()-1
    cost = mass(G)
    eligible = {d for d in range(1,n) if gcd(n,d) == 1}
    early = set()
    for d in eligible-G:
        fs = list(factors(n-d))
        if all(d <= p**3 for p in fs):
            owners = [(a,p) for p in fs for a in G if a < d and (n-a)%p == 0]
            check(owners,n,d)
            if any(p >= 4*a*lg for a,p in owners):
                early.add(d)
    seen = 0
    for L in (1, 2, 4):
        paid, late = set(), set()
        for a in G:
            expense = Q()
            for p in factors(n-a):
                width = p*(p.bit_length()-1)//(L*a*lg)
                for j,d in enumerate(range(a+p,n,p),1):
                    if j.bit_length() <= width:
                        paid.add(d)
                        expense += Q(1,d)
                    else:
                        late.add(d)
            check(L*expense <= Q(1,a),n,a,L)
        if L == 1:
            check(early <= paid,n)
        V = eligible-late
        check(G <= V and V-G <= paid and not G & paid,n,L)
        check(L*mass(paid) <= cost and L*mass(V-G) <= cost,n,L)
        seen += len(V-G)
    return seen


def band(p,m):
    F = factorial(p)
    B = F+1
    x = B**m
    n = x**(2*m)
    T = [1+B*(p+F*i) for i in range(x,2*x)]
    G = scan(n,max(T))
    check(1 in G and not G.intersection(T),p,m)
    for d in T:
        check(x <= d < x*x and gcd(n,d) == 1 and gcd(n-1,n-d) % p == 0,p,d)
        check(all((n-d)%q for q in range(2,p)),p,d)
    check(mass(T) >= Q(1,2*(1+B*(p+F))),p,m)
    print('moving band',p,m,len(T),'first-owner hits')


if __name__ == '__main__':
    count = sum(budget(n) for n in range(2,513))
    check(count > 0,count)
    print('511 full scans, three budgets, extra visible hits',count)
    for p,m in [(2,4),(3,3)]:
        band(p,m)
