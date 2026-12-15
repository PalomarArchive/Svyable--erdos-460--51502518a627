#!/usr/bin/env python3
"""Independent exact gcd scans and prefix-shadow candidate replay."""
from collections import Counter, defaultdict
from math import gcd, prod

LIMIT = 1000
spf = list(range(LIMIT+1))
for p in range(2, int(LIMIT**0.5)+1):
    if spf[p] == p:
        for a in range(p*p, LIMIT+1, p):
            if spf[a] == a:
                spf[a] = p
factors = [frozenset() for _ in spf]
for a in range(2, LIMIT+1):
    factors[a] = factors[a//spf[a]] | {spf[a]}

def check(condition, message):
    if not condition:
        raise AssertionError(message)

def gcd_history(n, D):
    B = [0]
    for a in range(1, D+1):
        if all(gcd(n-a,n-b)==1 for b in B):
            B.append(a)
    return B

def owner_history(n, D):
    B, used = [0], set(factors[n])
    for a in range(1, D+1):
        if used.isdisjoint(factors[n-a]):
            B.append(a)
            used.update(factors[n-a])
    return B

def closure(rows, D, use_late):
    known = set()
    trace = []
    changed = True
    while changed:
        changed = False
        for a, early, late in rows:
            if len(factors[a]) != 1:
                continue
            p, = factors[a]
            candidates = late if use_late else early
            if p not in known and all(b==0 or q in known for q,b in candidates):
                known.add(p)
                trace.append((p,a))
                changed = True
    return known, trace

def replay(n, D):
    B = gcd_history(n,D)
    check(B == owner_history(n,D), ("history",n,D))
    selected = set(B)
    counts = {q:Counter(b%q for b in B) for q in range(2,D+1) if spf[q]==q}
    rows = []
    pairs = realized = unique = 0
    for a in range(1,D+1):
        candidates = [(q,b) for b in B if b<a for q in factors[a-b]]
        early_count = Counter(q for q,b in candidates)
        early = [(q,b) for q,b in candidates if early_count[q]==1]
        late = [(q,b) for q,b in early if counts[q][a%q]==1]
        actual = {(q,b) for b in B if b<a for q in factors[n-a] & factors[n-b]}
        surviving = {(q,b) for q,b in late if (n-a)%q==0}
        check(actual == surviving, ("blockers",n,D,a,actual,surviving))
        check(bool(actual) == (a not in selected), ("rejection",n,D,a))
        pairs += len(early)
        realized += len(actual)
        if a not in selected:
            rows.append((a,early,late))
            if len(late)==1:
                q,b = late[0]
                check((n-a)%q==0 and (n-b)%q==0, ("singleton",n,D,a))
                unique += 1
    old, _ = closure(rows,D,False)
    new, trace = closure(rows,D,True)
    check(old <= new, ("monotonicity",n,D))
    check(new <= factors[n], ("anchor inference",n,D,new,trace))
    modulus = prod(new)
    check(n%modulus==0 and modulus<=n, ("height",n,D,modulus))
    if n==14 and D==13:
        check((3,1) in next(e for a,e,l in rows if a==7), "early witness")
        check((3,1) not in next(l for a,e,l in rows if a==7), "late exclusion")
        check(7 in new-old, "strict inference gain")
    if n==16 and D==13:
        check({2,7,13}.isdisjoint(selected) and n%14!=0, "negative control")
    return len(rows), pairs, realized, unique, len(new-old), int(new!=old)

def main():
    totals = [0]*6
    cases = 0
    for n in range(2,LIMIT+1):
        cutoffs = {min(n-1,13), min(n-1,60)}
        if n<=300:
            cutoffs.add(n-1)
        for D in sorted(cutoffs):
            cases += 1
            totals = [x+y for x,y in zip(totals,replay(n,D))]
    print("SHADOW_REPLAY_EXIT=0", "prefixes=",cases, "rejected_rows=",totals[0],
          "earlier_candidates=",totals[1], "actual_blockers=",totals[2],
          "singleton_rows=",totals[3], "extra_inferred_primes=",totals[4],
          "strict_improvement_prefixes=",totals[5])
if __name__ == "__main__":
    main()
