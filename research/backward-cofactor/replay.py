#!/usr/bin/env python3
"""Independent gcd and prime-owner replays of the strict anchored history."""
from functools import lru_cache
from itertools import combinations
from math import gcd, prod

@lru_cache(None)
def factors(x):
    out = set()
    d = 2
    while d*d <= x:
        if x % d == 0:
            out.add(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.add(x)
    return frozenset(out)

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def gcd_scan(n):
    A = [0]
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in A):
            A.append(a)
    return A

def factor_scan(n):
    A, owner = [], {}
    for a in range(n):
        ps = factors(n-a)
        if not ps.intersection(owner):
            A.append(a)
            owner.update((q,a) for q in ps)
    return A, owner

def blockers(n, A, a):
    return set().union(*(factors(gcd(n-a,n-c)) for c in A if c<a))

def fake_minimum():
    for n in range(2, 15):
        P = set().union(*(factors(t) for t in range(1,n+1)))
        F = {0} | {a for a in range(1,n) if all(q>a for q in factors(n-a))}
        for mask in range(1 << (n-1)):
            A = [0] + [a for a in range(1,n) if mask & (1 << (a-1))]
            if not F.issubset(A):
                continue
            if any(gcd(n-a,n-b) != 1 for a,b in combinations(A,2)):
                continue
            if set().union(*(factors(n-a) for a in A)) != P:
                continue
            if A != gcd_scan(n):
                return n,A
    raise RuntimeError("no fake history")

def main():
    require(gcd_scan(2) == [0,1], "strict boundary")
    require(gcd_scan(14) == [0,1,3,5,9,13], "n=14 control")
    require(fake_minimum()[0] == 14, "fake minimum")
    fake = [0,1,3,9,11,13]
    require(all(gcd(14-a,14-b) == 1 for a,b in combinations(fake,2)), "fake pairwise")
    require(set().union(*(factors(14-a) for a in fake)) == {2,3,5,7,11,13}, "fake all primes")
    require(all(a in fake for a in range(1,14) if all(q>a for q in factors(14-a))), "fake all rough")
    require(blockers(14,fake,5) == set() and 11 in fake, "fake shadow")
    require(gcd_scan(20) == [0,1,3,7,9,11,13,19], "n=20 history")
    require(blockers(20,gcd_scan(20),5) == {5}, "n=20 genuine descent failure")
    require(gcd_scan(40) == [0,1,3,9,11,17,21,23,29,33,39], "n=40 history")
    require(blockers(40,gcd_scan(40),19) == {3}, "positive first lifted point")
    require(blockers(40,gcd_scan(40),5) == {5}, "positive second lifted point")
    require(blockers(78,gcd_scan(78),33) == {3} and blockers(78,gcd_scan(78),3) == {3}
            and 53 in gcd_scan(78), "diameter falsifier")
    ys = range(2,8)
    Ms = {Y: prod(q for q in range(2,Y+1) if factors(q) == {q}) for Y in ys}
    shadow_count = grid_pairs = block_pairs = pool_checks = 0
    first_descent = first_repeat = cross_control = None
    for n in range(2,401):
        A, owner = factor_scan(n)
        require(A == gcd_scan(n), ("independent histories",n))
        require(set(owner) == set().union(*(factors(t) for t in range(1,n+1))), ("all primes",n))
        lifted = {Y:{} for Y in ys}
        for b in A[1:]:
            x = n-b
            for d in range(2,min(x,b-1)+1):
                if x % d:
                    continue
                m = x//d
                rows = {Y:[] for Y in ys}
                for k in range(1,(b-1)//d+1):
                    a = b-d*k
                    W = {q for q in factors(n-a) if owner[q] < a}
                    require(W and a not in A, ("genuine shadow",n,b,d,k))
                    require(W == blockers(n,A,a), ("independent blockers",n,a))
                    require(all(q in factors(m+k) and q<=a and x%q and k%q for q in W),
                            ("cofactor obstruction",n,b,d,k,W))
                    shadow_count += 1
                    if d in factors(d) and min(W)>d and first_descent is None:
                        first_descent = (n,b,d,k,a,sorted(W))
                    for Y,M in Ms.items():
                        if k%M:
                            continue
                        require(all(q>Y for q in W), ("lifted exclusion",n,a,Y,W))
                        j = k//M
                        rows[Y].append((j,a,W))
                        lifted[Y].setdefault(a,[]).append((b,d,j,W))
                for Y,rr in rows.items():
                    for (i,a,W),(j,c,V) in combinations(rr,2):
                        if j-i<=Y:
                            require(not W&V, ("same-grid collision",n,b,d,Y,i,j))
                            grid_pairs += 1
                        if Y==2 and W&V and first_repeat is None:
                            first_repeat = (n,b,d,i,j,sorted(W&V))
        for Y,points in lifted.items():
            ordered = sorted(points)
            for i,a in enumerate(ordered):
                T = [c for c in ordered[i:] if c-a<=Y]
                B = max(T)
                pool = {q for q,c in owner.items() if Y<q<=B and c<B}
                require(len(T)<=len(pool), ("cross-owner capacity",n,Y,T,pool))
                pool_checks += 1
                for c in T[1:]:
                    W = points[a][0][3]
                    V = points[c][0][3]
                    require(not W&V, ("cross-owner collision",n,Y,a,c))
                    block_pairs += 1
                    if cross_control is None:
                        for left in points[a]:
                            for right in points[c]:
                                if left[0]!=right[0]:
                                    cross_control=(n,Y,a,c,left[:3],right[:3],sorted(W),sorted(V))
                                    break
                            if cross_control is not None:
                                break
    require(first_descent == (20,11,3,2,5,[5]), ("minimum descent",first_descent))
    require(first_repeat == (78,53,5,2,5,[3]), ("minimum repeat",first_repeat))
    require(cross_control is not None, "cross-owner positive control")
    print("PASS endpoints 2..400; shadow rows",shadow_count,"same-grid pairs",grid_pairs,
          "short-block pairs",block_pairs,"pool checks",pool_checks)
    print("minimum fake endpoint",fake_minimum())
    print("minimum descent failure",first_descent)
    print("minimum unbounded-diameter repeat for Y=2",first_repeat)
    print("cross-owner control",cross_control)

if __name__ == "__main__":
    main()
