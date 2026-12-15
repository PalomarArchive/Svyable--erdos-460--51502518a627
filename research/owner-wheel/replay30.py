"""Independent finite audit of the 3–5 owner wheel for strict Erdős #460.

Checks the sharp factor-3 capacity in every 60-slot window, plus a
genuine greedy-history witness where the bound is attained.
No infinite statement, PNT input, or factorization service is assumed.
"""
from collections import defaultdict
from math import gcd

def need(condition, *context):
    if not condition:
        raise AssertionError(context)

def factors(m):
    """Distinct prime factors, by direct trial division."""
    out = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return tuple(out)

def scan(n, stop):
    """The anchored strict scan, verified with independent gcd tests."""
    active = [0]
    owned = {p: 0 for p in factors(n)}
    fibers = defaultdict(list)
    for a in range(1, min(n, stop + 1)):
        fa = factors(n - a)
        accepted_from_owners = all(p not in owned for p in fa)
        accepted_from_gcd = all(gcd(n - a, n - b) == 1 for b in active)
        need(accepted_from_owners == accepted_from_gcd, n, a)
        quarter = all(a < 4*p for p in fa)
        if n % 30 == 0 and a >= 20 and quarter:
            for p in fa:
                b = owned.get(p)
                if b is None or b == 0 or a != b + 2*p:
                    continue
                need(b in active and b < a, n,a,b,p)
                need(gcd(b,30)==1 and p%30 != 0, n,a,b,p)
                need(p%2 and p%3 and p%5 and a%2 and a%3 and a%5,n,a,b,p)
                fibers[b].append((a,p))
        if accepted_from_owners:
            active.append(a)
            for p in fa:
                owned[p] = a
    for b, rows in fibers.items():
        for i, (a,p) in enumerate(rows):
            for c,r in rows[i+1:]:
                if c-a < 60:
                    need(p%30 != r%30, n,b,a,c,p,r)
        for left in range(20,stop+1):
            rows_here = [a for a,p in rows if left <= a < left + 60]
            need(len(rows_here) <= 3, n,b,left,rows_here)
    return active, fibers

def residue_audit():
    units = (1,7,11,13,17,19,23,29)
    for b in units:
        admissible = [
            p for p in units
            if (b+2*p)%3 != 0 and (b+2*p)%5 != 0
        ]
        need(len(admissible)==3,b,admissible)
        target_residues = [(b+2*p)%60 for p in admissible]
        need(len(set(target_residues))==3,b,target_residues)

def sharp_history():
    n=6636450
    active, fibers = scan(n,53)
    need(7 in active, 'owner 7 absent',active)
    expected=[(29,11),(41,17),(53,23)]
    need([row for row in fibers[7] if row[0] in (29,41,53)] == expected,
         'sharp witness',fibers[7])
    for a,p in expected:
        need(a not in active and p in factors(n-a) and a < 4*min(factors(n-a)),
             n,a,p)
    # A 60-consecutive-offset window [29,88] contains all three.
    need(sum(29 <= a < 89 for a,p in fibers[7])==3, 'window not saturated')
    return active

if __name__ == '__main__':
    residue_audit()
    count=0
    for n in range(30,2401,30):
        scan(n,min(n-1,150))
        count += 1
    active=sharp_history()
    print('PASS: all eight reduced b-classes have exactly three wheel classes')
    print(f'PASS: {count} anchored endpoints, independent gcd / factor-owner histories')
    print('PASS: sharp n=6636450, owner b=7, blocked offsets a=29,41,53')
    print('prefix selected through 53:', active)
