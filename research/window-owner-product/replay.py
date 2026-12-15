"""Finite replay of the actual anchored greedy ledger (not asymptotic evidence)."""
from collections import Counter, defaultdict
from math import gcd, prod


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factors(m):
    ps = []
    q = 2
    while q*q <= m:
        if m % q == 0:
            ps.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        ps.append(m)
    return ps


def scan(n):
    fs = [factors(n-d) for d in range(n)]
    tau = {}
    selected = []
    for d, ps in enumerate(fs):
        if not any(p in tau for p in ps):
            selected.append(d)
            for p in ps:
                tau[p] = d
    direct = []
    for d in range(n):
        if all(gcd(n-d, n-a) == 1 for a in direct):
            direct.append(d)
    require(direct == selected, ("scan disagreement", n))
    return fs, tau, selected


def capacity(n, rows, owners):
    return {a: gcd(n-a, prod(d-a for d in rows if a < d)) for a in owners}


def run():
    counts = Counter()
    fixture = None
    anchors = [(n, 5) for n in range(30, 1001, 30)]
    anchors += [(n, 7) for n in range(210, 2101, 210)]
    anchors += [(2310, 11)]
    for n, Y in anchors:
        fs, tau, selected = scan(n)
        require(all(n % q == 0 for q in range(2,Y+1) if factors(q)==[q]),
                ("wheel",n,Y))
        for L in range(1,n-Y):
            U = L+Y
            owners = [a for a in selected if 0 < a < L]
            allrows = [d for d in range(L,U+1) if gcd(n-d,n)==1]
            if allrows:
                allcaps = capacity(n,allrows,owners)
                allbudget = prod(allcaps.values())
                blocked = [d for d in allrows if d not in selected]
                prefix_blocked = [d for d in allrows if any(tau[p]<L for p in fs[d])]
                require(blocked==prefix_blocked, ("prefix mismatch",n,Y,L))
                require((Y+1)**len(blocked)<=allbudget, ("count bound",n,Y,L))
                K = 0
                power = Y+1
                while power <= allbudget:
                    K += 1
                    power *= Y+1
                counts["all_eligible_windows"] += 1
                counts["actual_rejected_rows"] += len(blocked)
                counts["certified_min_selected_rows"] += max(0,len(allrows)-K)
                counts["actual_selected_rows"] += len(allrows)-len(blocked)
                counts["count_bound_exact"] += K==len(blocked)
                counts["count_bound_positive"] += K<len(allrows)
            eligible = [d for d in range(L,U+1)
                        if gcd(n-d,n)==1 and any(tau[p]>=L for p in fs[d])]
            if eligible:
                counts["candidate_windows"] += 1
                caps = capacity(n,eligible,owners)
                budget = prod(caps.values())
                if budget < (Y+1)**len(eligible):
                    counts["prefix_deficits"] += 1
                    fresh = [a for a in selected if L <= a <= U]
                    require(fresh, ("deficit without fresh",n,Y,L))
                    if prod(n-a for a in owners) >= (Y+1)**len(eligible):
                        counts["strictly_stronger_than_raw_height"] += 1
                    if all(min(fs[d]) <= d for d in eligible):
                        counts["all_candidate_rows_nonrough"] += 1
                        if fixture is None and L>Y:
                            fixture = (n,Y,L,eligible,[(a,c) for a,c in caps.items() if c>1],
                                       budget,(Y+1)**len(eligible),fresh)
            delayed = [d for d in range(L,U+1) if gcd(n-d,n)==1 and
                       any(tau[p]>d for p in fs[d])]
            if not delayed:
                continue
            counts["delayed_windows"] += 1
            labels = {d:min(p for p in fs[d] if 0<tau[p]<d) for d in delayed}
            require(len(set(labels.values())) == len(labels), ("reuse", n,Y,L))
            allowners = [a for a in selected if 0<a<U]
            caps = capacity(n,delayed,allowners)
            fibres = defaultdict(list)
            for d,q in labels.items():
                a=tau[q]
                require(q>Y and (d-a)%q==0, ("blocker",n,d,q))
                fibres[a].append(q)
            for a,qs in fibres.items():
                require(caps[a] % prod(qs)==0 and (Y+1)**len(qs)<=caps[a],
                        ("fibre",n,Y,L,a,qs,caps[a]))
                counts["owner_fibres"] += 1
            require((Y+1)**len(delayed)<=prod(caps.values()),("global",n,Y,L))
            counts["delayed_rows"] += len(delayed)
    print("anchors",len(anchors))
    for name,count in sorted(counts.items()):
        print(name,count)
    print("first all-nonrough forcing fixture",fixture)
    require(fixture is not None,"missing nonrough positive control")


if __name__=="__main__":
    run()
