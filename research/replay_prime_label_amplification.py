from collections import defaultdict
from itertools import combinations
from fractions import Fraction

def factors(m):
    ps = set()
    p = 2
    while p*p <= m:
        if m % p == 0:
            ps.add(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        ps.add(m)
    return ps

def graph(n):
    owners = {}
    bands = defaultdict(list)
    for d in range(n):
        ps = factors(n-d)
        shared = ps & owners.keys()
        if not shared:
            owners.update({p: d for p in ps})
        elif d and all(owners[p] > 0 for p in shared) and all(d <= p**3 for p in ps):
            bands[d.bit_length()-1].append((d, shared))
    return bands, owners

def check(ok):
    if not ok:
        raise RuntimeError("prime-label certificate failed")

def main():
    checks = 0
    global_checks = 0
    for n in range(2, 401):
        bands, _ = graph(n)
        all_rows = sorted(row for rows in bands.values() for row in rows)
        W = sum((Fraction(1,d) for d,_ in all_rows), Fraction(0))
        S2 = sum((Fraction(1,d*d) for d,_ in all_rows), Fraction(0))
        Q = sum((Fraction(len(P),d*d) for d,P in all_rows), Fraction(0))
        weighted = defaultdict(Fraction)
        overlap = Fraction(0)
        for d,P in all_rows:
            for p in P:
                weighted[p] += Fraction(1,d)
        for (d,P),(e,R) in combinations(all_rows, 2):
            check(len(P & R) <= 2)
            overlap += Fraction(len(P & R), d*e)
            global_checks += 1
        Iw = sum(weighted.values(), Fraction(0))
        second = sum((t*t for t in weighted.values()), Fraction(0))
        check(second == Q + 2*overlap)
        check(second <= Q + 2*(W*W-S2))
        check(Iw*Iw <= len(weighted)*second)
        for rows in bands.values():
            for (_, P), (_, Q) in combinations(rows, 2):
                check(len(P & Q) <= 2)
                checks += 1
            N = len(rows)
            counts = defaultdict(int)
            for _, labels in rows:
                for p in labels:
                    counts[p] += 1
            I = sum(counts.values())
            M = len(counts)
            check(I*I <= M*(I+2*N*(N-1)))
    check(checks == 22183)
    check(global_checks == 112442)
    _, owners = graph(1156)
    for d in (155, 309):
        ps = factors(1156-d)
        check(all(d <= p**3 for p in ps))
        check(not (ps & factors(1156)))
        check(all(owners[p] == 1 for p in (7, 11)))
    check(owners[13] == 77)
    print(f"{checks} window pairs; {global_checks} all-scale pairs; exact weighted moments and sharp fixture passed")

if __name__ == "__main__":
    main()
