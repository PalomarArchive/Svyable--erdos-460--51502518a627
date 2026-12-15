"""Independent bounded regression, not a proof of an asymptotic claim."""
from functools import lru_cache
from math import gcd
from itertools import combinations

@lru_cache(None)
def factors(m):
    ps = []
    d = 2
    while d*d <= m:
        if m % d == 0:
            ps.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        ps.append(m)
    return tuple(ps)

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

pairs = collisions = coowner = 0
for Y, W in [(5, 30), (7, 210)]:
    for n in range(W, 2101, W):
        # Independent direct gcd scan; derive ledger after selection.
        chosen = []
        for d in range(n):
            if all(gcd(n-d,n-a) == 1 for a in chosen):
                chosen.append(d)
        tau = {p:d for d in chosen for p in factors(n-d)}
        rows = {}
        for d in range(1,n):
            if gcd(n-d,n) != 1:
                continue
            future = [p for p in factors(n-d) if tau[p]>d]
            if future:
                earlier = [r for r in factors(n-d) if tau[r]<d]
                require(bool(earlier), (n,d,"missing blocker"))
                require(all(r>Y and 0<tau[r]<d and r<=d-tau[r] for r in earlier),
                        (n,d,"bad blocker"))
                rows[d] = earlier
        for d, rs in rows.items():
            for e in range(d+1,min(n,d+Y+1)):
                if e not in rows:
                    continue
                pairs += 1
                for r in rs:
                    for s in rows[e]:
                        require(r != s, (n,d,e,"shared prime"))
                        if tau[r]==tau[s]:
                            collisions += 1
                            m=n-tau[r]
                            require(m%(r*s)==0 and m >= (Y+1)**2,
                                    (n,d,e,r,s,"bad shared owner"))
        for t in chosen:
            for p,q in combinations(factors(n-t),2):
                k=2
                if k*(q-p)<=Y and k*q<t and t-k*q in rows and t-k*p in rows:
                    coowner += 1
                    require(tau[p]==tau[q]==t, (n,t,p,q))
require(pairs>0,"vacuous generic row regression")
print(f"PASS: {pairs} close delayed-row pairs; {collisions} shared-blocker-owner cases; {coowner} eligible coowner k=2 cases")
