"""Independent factor-reservation and strict gcd scans.
Replay the full lagged support and arbitrary-cut frozen snapshots.
All checks remain active under python -O.
"""
from math import gcd, isqrt

def need(ok, ctx):
    if not ok:
        raise AssertionError(ctx)

def factors(m):
    result = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            result.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        result.append(m)
    return tuple(result)

def replay(n, stop=None, gcd_control=True):
    if stop is None:
        stop = n-1
    stop = min(stop, n-1)
    tau, selected = {p: 0 for p in factors(n)}, [0]
    expected = []
    factored = {}
    for d in range(1, stop+1):
        ps = factors(n-d)
        factored[d] = ps
        ok = all(p not in tau for p in ps)
        if gcd_control:
            need(ok == all(gcd(n-d, n-a) == 1 for a in selected),
                 ("independent-gcd",n,d,selected))
        if ok:
            expected.append(d)
            selected.append(d)
            tau.update((p,d) for p in ps)

    lagged = []
    snapshot = []
    decisions = snapshots = 0
    expected_set = set(expected)
    for d, ps in factored.items():
        lag = gcd(n-d,n) == 1 and all(d < tau.get(p,n)+2*p for p in ps)
        if lag:
            lagged.append(d)
        need(lag == (d in expected_set),("lag",n,d,ps,tau))
        decisions += 1
        # Use the largest possible roughness, and also a smaller nonzero one.
        # For the unit mark any R works, so use d (a varying cutoff).
        R0 = min(ps) if ps else d
        first = None
        for R in {R0, max(1,R0//2)}:
            low = max(0,d-2*R)
            for H in {low, (low+d-1)//2, d-1}:
                need(H < d <= H+2*R and all(p>=R for p in ps),
                     ("slab-premise", n,H,R,d))
                frozen = all(tau.get(p,n)>H for p in ps)
                need(frozen == (d in expected_set),
                     ("snapshot", n,H,R,d,ps,tau))
                if first is None:
                    first = frozen
                snapshots += 1
        if first:
            snapshot.append(d)
    need(lagged == expected == snapshot,("support",n,stop))
    return decisions, snapshots, tau, expected_set

def main():
    decisions = snapshots = 0
    for n in range(2,1001,2):
        d,s,_,_ = replay(n)
        decisions += d
        snapshots += s
    # Additional large primorials: exact strict prefix, not full sums.
    for n in (30,210,2310,30030,510510,9699690):
        d,s,_,_ = replay(n, min(1000,isqrt(n-1)), True)
        decisions += d
        snapshots += s
    _,_,tau,selected = replay(14)
    need(tau[3]==5 and 11 not in selected and tau[3]>4,
         ("sharp",tau,selected))
    print("PASS:", decisions, "lagged decisions;", snapshots,
          "frozen snapshot decisions; 500 full even endpoints and 6 primorial prefixes")
    print("Sharp boundary: n=14, H=4, R=3, d=11, tau(3)=5.")

if __name__ == "__main__":
    main()
