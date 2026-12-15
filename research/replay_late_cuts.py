"""Independent rational cut optimization and actual prefix scans."""
from fractions import Fraction as Q
from math import gcd, isqrt
from replay_scale_reuse import factors, scan, mass, check


def subsets(xs):
    items = sorted(xs)
    for mask in range(1 << len(items)):
        yield {x for i,x in enumerate(items) if mask >> i & 1}


def toll(p):
    k = p.bit_length()-1
    return Q(1,2**k*k*(k+1))


def graph(n, stop):
    G = scan(n,stop)-{0}
    prices = {a:Q(1,a)+sum(toll(p) for p in factors(n-a)) for a in G}
    rough, late = set(), {}
    for d in range(1,stop+1):
        ps = list(factors(n-d))
        if gcd(n,d) != 1 or any(p**3 < d for p in ps):
            continue
        rough.add(d)
        if d in G:
            continue
        witnesses = [(a,p) for a in G if a < d for p in ps if (n-a)%p == 0]
        check(witnesses,n,d)
        if all(p < 4*a*(n.bit_length()-1) for a,p in witnesses):
            late[d] = {a for a,p in witnesses}
    return G,prices,rough,late


def run(n,stop,B):
    G,prices,rough,late = graph(n,stop)
    fee = lambda A: B*sum((prices[a] for a in A),Q())
    owners = lambda V: set().union(*(late[d] for d in V))
    # For any fixed owner budget include every row with all blockers paid.
    T = set(late)
    def candidate(A):
        U = {d for d in T if late[d] <= A}
        return mass(U)-fee(owners(U)), U
    score,U = max(map(candidate,subsets(owners(T))),key=lambda x:x[0])
    active = owners(U)
    for A in subsets(active):
        D = {d for d in U if late[d] & A}
        check(fee(A) <= mass(D),n,B,A)
        check(B*len(A)+mass(D) <= len(D),n,B,A)
        check(B*sum(a*prices[a] for a in A)+mass(D) <= len(D),n,B,A)
    for A in subsets(owners(T)-active):
        D = {d for d in T-U if late[d]-active <= A}
        check(mass(D) <= fee(A),n,B,A)
    if stop == n-1:
        check(mass(G)-1 <= mass(rough-U) <= (B+2)*mass(G)+B,n,B)
    if n == 17209:
        R = {24,44,54,60,66,74,80,84,104,108,122,126}
        check(R <= T and owners(R) == {14,38},n)
        for a in (14,38):
            check(prices[a] <= mass({d for d in R if a in late[d]}),a)
        check(mass(R) < prices[14]+prices[38],n)
        check({d for d in R if len(late[d]) == 2} == {104},n)
        print('17209 pair deficit',prices[14]+prices[38]-mass(R))
    return bool(U)


if __name__ == '__main__':
    hits = sum(run(n,n-1,B) for n in range(2,121) for B in (1,2))
    check(hits>0,hits)
    print('238 full tests, nonempty optima',hits)
    run(17209,isqrt(17208),1)
