from math import gcd, lcm
from functools import lru_cache

@lru_cache(None)
def primes(x):
    out = []
    p = 2
    while p*p <= x:
        if x % p == 0:
            out.append(p)
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        out.append(x)
    return tuple(out)

def gcd_scan(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    return selected

def owner_scan(n):
    owners = {p: 0 for p in primes(n)}
    selected = [0]
    blocked = {}
    for a in range(1, n):
        fs = primes(n-a)
        hits = tuple((p, owners[p]) for p in fs if p in owners)
        if hits:
            blocked[a] = hits
        else:
            selected.append(a)
            for p in fs:
                owners[p] = a
    return selected, blocked

def require(test, info):
    if not test:
        raise AssertionError(info)

def match(rows, idx):
    # Exact augmenting paths. Do not confuse a bad witness choice with
    # failure of all possible injective witness assignments.
    used = {}
    def augment(i, seen):
        for w in rows[i]:
            v = w[idx]
            if v in seen:
                continue
            seen.add(v)
            if v not in used or augment(used[v], seen):
                used[v] = i
                return True
        return False
    return all(augment(i, set()) for i in range(len(rows)))

def main(N=350):
    first = {}
    packs = rows_checked = boundaries = 0
    for n in range(2, N+1):
        sel, blocked = owner_scan(n)
        require(sel == gcd_scan(n), (n, "scan mismatch"))
        for b in sel[1:]:
            fs = primes(n-b)
            for p in fs:
                if p <= b:
                    require(b-p in blocked, (n,b,p,"first rewind"))
                    first.setdefault("first_occurrence", (n,b,p,blocked[b-p]))
            for d in range(1, b+1):
                if not any(d % p == 0 for p in fs):
                    continue
                mask = 1
                rows = []
                for t in range(1, b//d+1):
                    a = b-t*d
                    require(a in blocked, (n,b,d,t,"rewind not rejected"))
                    witnesses = blocked[a]
                    require(all(c<a and (n-c)%q==0 and (n-a)%q==0 and d%q!=0
                                and q<=a-c for q,c in witnesses),
                            (n,b,d,t,"witness"))
                    rows.append(witnesses)
                    mask = lcm(mask,t)
                    if t>=2 and "unmasked_distinct_primes" not in first and not match(rows,0):
                        first["unmasked_distinct_primes"] = (n,b,d,t,tuple(rows))
                    if d % mask:
                        continue
                    packs += 1
                    rows_checked += t
                    require(all(q>t for row in rows for q,c in row),
                            (n,b,d,t,"cutoff"))
                    seen = set()
                    for row in rows:
                        qs = {q for q,c in row}
                        require(not (seen & qs), (n,b,d,t,"collision"))
                        seen.update(qs)
                    if t == 1:
                        boundaries += 1
                    if t>=2 and "masked_distinct_owners" not in first and not match(rows,1):
                        first["masked_distinct_owners"] = (n,b,d,t,tuple(rows))
                    if t>=2 and "positive_nonanchor" not in first and all(
                        all(c>0 for q,c in row) for row in rows
                    ):
                        first["positive_nonanchor"] = (n,b,d,t,tuple(rows))
    require(first["first_occurrence"] == (8,5,3,((2,0),)),first)
    require(first["unmasked_distinct_primes"] ==
            (20,11,3,3,(((2,0),),((5,0),),((2,0),))), first)
    require(first["positive_nonanchor"] ==
            (41,34,14,2,(((3,2),),((5,1),))), first)
    require(first["masked_distinct_owners"] ==
            (45,38,14,2,(((3,0),),((5,0),))), first)
    require((packs,rows_checked,boundaries)==(17965,19820,16110),
            (packs,rows_checked,boundaries))
    require(gcd_scan(2)==[0,1], "n=2 boundary")
    require(all(not any(p<=b and b%p==0 for p in primes(n-b))
                for n in range(2,N+1) for b in gcd_scan(n)[1:]),
            "anchor collision")
    print(f"{N-1} independent scans; {packs} masked strips; {rows_checked} witness rows; {boundaries} length-one boundaries")
    for k,v in first.items():
        print(k,v)

if __name__ == "__main__":
    main()
