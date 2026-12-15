"""Independent gcd and factor-event replay for the owner-transposed wheel."""
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt, prod

def need(pred, *ctx):
    if not pred:
        raise AssertionError(ctx)

@lru_cache(None)
def factors(m):
    out = []
    d = 2
    while d*d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return tuple(out)

def replay(n, stop, verify_gcd, expected_reuse=None):
    cap = max(factors(n), default=1)
    active, used = [0], {p: 0 for p in factors(n)}
    fibres = defaultdict(list)
    candidates = omissions = 0
    for a in range(1, min(n, stop + 1)):
        fp = factors(n-a)
        sel = all(p not in used for p in fp)
        if verify_gcd:
            need(sel == all(gcd(n-a,n-b) == 1 for b in active), n,a)
        if a >= 8 and a > 3*cap and all(a < 4*p for p in fp):
            candidates += 1
            real = {(b,p) for p in fp if (b := used.get(p)) is not None}
            transpose = {(a-2*p,p) for p in fp if 2*p < a and used.get(p) == a-2*p}
            need(real == transpose and bool(real) == (not sel), n,a,real,transpose)
            omissions += bool(real)
            for b,p in real:
                need(0 < 2*b < a and a == b+2*p, n,a,b,p)
                k = (n-a)//p
                need(n-b == p*(k+2),n,a,b,p)
                for q in factors(n):
                    if 4*q <= a:
                        need(p % q and a % q and k % q and (k+2) % q, n,a,b,p,q)
                if n % 3 == 0 and a >= 12:
                    fibres[b].append((a,p))
        if sel:
            active.append(a)
            used.update((p,a) for p in fp)
    for b, seq in fibres.items():
        need(b%3 != 0, n,b)
        for (a,p),(c,r) in zip(seq,seq[1:]):
            need(p%6 == r%6 and a+12 <= c, n,b,a,c,p,r)
    if expected_reuse is not None:
        b, rows = expected_reuse
        need(fibres[b] == rows and all(a**3 < 64*n for a,_ in rows), n,b,rows,fibres[b])
    return candidates, omissions, max(map(len,fibres.values()),default=0)

if __name__ == '__main__':
    totals = [0,0,0]
    for n in range(6, 2401, 6):
        for j,v in enumerate(replay(n, min(220,n-1), True)):
            totals[j] = totals[j]+v if j < 2 else max(totals[j],v)
    print('400 exact dual-replay anchored endpoints; candidates, rejected, max distinct rows / owner:', *totals)
    ps = [2,3,5,7,11,13,17,19,23]
    for i in range(4, len(ps)+1):
        n = prod(ps[:i])
        print('primorial',ps[i-1], 'sqrt-prefix candidates, rejected, max rows / owner:',
              *replay(n,isqrt(n-1),ps[i-1]<=19,
                      (31, [(89,29),(149,59)]) if ps[i-1]==19 else None))
    # 3-wheel threshold: p=3 divides a candidate at a=10, but not a>=12.
    need(3 in factors(19-10) and 10<4*3 and 12==4*3, 'strict cutoff')
