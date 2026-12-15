#!/usr/bin/env python3
from collections import defaultdict
from math import gcd


def require(cond, msg):
    if not cond:
        raise SystemExit(str(msg))


def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


def scan(n):
    # Independent acceptance algorithms: pairwise gcd and prime reservation.
    chosen = []
    for d in range(1, n):
        if gcd(n-d, n) == 1 and all(gcd(n-d, n-a) == 1 for a in chosen):
            chosen.append(d)
    owner = {}
    selected = []
    for d in range(1, n):
        if gcd(n-d, n) != 1:
            continue
        fs = factors(n-d)
        if all(p not in owner for p in fs):
            selected.append(d)
            for p in fs:
                owner[p] = d
    require(chosen == selected, ('scan mismatch', n))
    hits = defaultdict(list)
    for d in range(1, n):
        if gcd(n-d, n) != 1:
            continue
        fs = factors(n-d)
        for q in fs:
            for p in fs:
                if owner[q] < d < owner[p]:
                    hits[q,p].append(d)
    return owner, hits


def main():
    pairs = rows = repeated = tight = 0
    first = None
    for n in range(2, 1001, 2):
        owner, hits = scan(n)
        for (q,p), ds in hits.items():
            a,t = owner[q],owner[p]
            cap = 2*(q+p)+(len(ds)-1)*2*q*p
            require(cap <= t-a, ('capacity', n,a,t,q,p,ds))
            require(all(a+2*q<=d<=t-2*p for d in ds), ('endpoints', n,a,t,q,p,ds))
            require(all((e-d)%(2*q*p)==0 for d,e in zip(ds,ds[1:])), ('stride', n,q,p,ds))
            pairs += 1
            rows += len(ds)
            tight += cap == t-a
            if len(ds)>1:
                repeated += 1
                if first is None:
                    first = (n,a,t,q,p,ds)
    require(first == (106,1,95,3,11,[7,73]), ('first repeated pair', first))
    require(gcd(106-71,106)==1 and (106-71)%11!=0, 'perturbation')
    require(scan(2)[1] == {}, 'boundary')
    print(f'PASS 500 even anchors; {pairs} pairs; {rows} incidences; {repeated} repeated; {tight} tight; first {first}')


if __name__ == '__main__':
    main()
