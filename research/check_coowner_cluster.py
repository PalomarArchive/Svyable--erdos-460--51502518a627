#!/usr/bin/env python3
"""Finite actual-ledger controls; no asymptotic inference. Safe under -O."""
from __future__ import annotations
import argparse
import json
import math
from collections import Counter, defaultdict
from itertools import combinations


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Arithmetic:
    def __init__(self, bound):
        self.spf = [0] * (bound + 1)
        for p in range(2, bound + 1):
            if self.spf[p] == 0:
                for m in range(p, bound + 1, p):
                    if self.spf[m] == 0:
                        self.spf[m] = p
        self.primes = [p for p in range(2, bound + 1) if self.spf[p] == p]
        self.factors = [self.factor(m) for m in range(bound + 1)]
        self.divisors = [[] for _ in range(bound + 1)]
        for d in range(2, bound + 1):
            for m in range(d, bound + 1, d):
                self.divisors[m].append(d)

    def factor(self, m):
        result = []
        while m > 1:
            p = self.spf[m]
            result.append(p)
            while m % p == 0:
                m //= p
        return tuple(result)

    def wheel(self, k):
        for p in self.primes:
            if k % p:
                return p - 1
        raise RuntimeError('insufficient prime table')


def history(n, ar):
    direct, marks = [0], [n]
    for d in range(1, n):
        if all(math.gcd(n - d, m) == 1 for m in marks):
            direct.append(d)
            marks.append(n - d)
    selected, tau = [0], [n] * (n + 1)
    for q in ar.factors[n]:
        tau[q] = 0
    for d in range(1, n):
        fs = ar.factors[n - d]
        if all(tau[q] == n for q in fs):
            selected.append(d)
            for q in fs:
                tau[q] = d
    require(direct == selected, f'independent histories disagree: n={n}')
    recovered = [n] * (n + 1)
    for d in direct:
        for q in ar.factors[n - d]:
            require(recovered[q] == n, 'duplicate actual ownership')
            recovered[q] = d
    require(recovered == tau, 'independent ownership recovery')
    return selected, tau


def blockers(n, d, tau, ar):
    return {q for q in ar.factors[n - d] if tau[q] < d}


def controls(ar):
    result = {}
    for n, t, p, r, k, y, ep, er in [
        (590, 97, 17, 29, 2, 12, {(31, 1)}, {(19, 1)}),
        (1249, 24, 5, 7, 2, 2, {(13, 1)}, {(3, 1)}),
    ]:
        selected, tau = history(n, ar)
        dp, dr = t - k*p, t - k*r
        bp = {(q, tau[q]) for q in blockers(n, dp, tau, ar)}
        br = {(q, tau[q]) for q in blockers(n, dr, tau, ar)}
        require(t in selected and tau[p] == tau[r] == t, 'fixture ownership')
        require(0 < dr < dp < t and r-p <= y < dp-dr, 'improved diameter')
        require(bp == ep and br == er, 'full fixture blocker sets')
        require(all(q > y and b == 1 for q, b in bp | br), 'shared positive owner')
        if n == 1249:
            require(all(k % q == 0 for q in ar.primes if q <= y), 'wheel')
            require(n % 2 != 0, 'no small-prime-n premise')
            require(all(k % q == 0 for q in ar.factors[n] if q < t), 'anchor cut')
        result[str(n)] = dict(owner=t, mark=n-t, sources=[p,r], k=k, Y=y,
                              shadows=[dp,dr], blockers=[sorted(bp),sorted(br)])
    n,t,p,r,k,l,q = 118,41,7,11,1,2,3
    selected,tau = history(n, ar)
    dp,dr = t-k*p,t-l*r
    require(t in selected and tau[p] == tau[r] == t, 'unequal stride ownership')
    require(q in blockers(n,dp,tau,ar) & blockers(n,dr,tau,ar), 'unequal shared label')
    require(tau[q] == 1 and (r-p) % q != 0, 'common multiplier is necessary')
    result['unequal_multiplier'] = dict(n=n,t=t,p=p,r=r,k=k,l=l,q=q,owner=tau[q])
    n,t,p,r,k,q = 142,37,5,7,3,3
    selected,tau = history(n, ar)
    dp,dr = t-k*p,t-k*r
    require(t not in selected and (n-t)%p == (n-t)%r == 0, 'rejected source mark')
    require(q not in {p,r} and tau[q] == 1, 'nonfresh distinct positive label')
    require(q in blockers(n,dp,tau,ar) & blockers(n,dr,tau,ar), 'nonfresh shared label')
    require(k%q == 0 and (r-p)%q != 0, 'freshness is necessary')
    result['freshness_removed'] = dict(n=n,t=t,p=p,r=r,k=k,q=q,owner=tau[q])
    n,t,p,r,k,q = 159,16,11,13,1,2
    selected,tau = history(n, ar)
    dp,dr = t-k*p,t-k*r
    require(t in selected and tau[p] == tau[r] == t, 'threshold ownership')
    require(q in blockers(n,dp,tau,ar) & blockers(n,dr,tau,ar), 'threshold shared label')
    require(tau[q] == 1 and q == r-p and k%q != 0, 'strict q>Y is necessary')
    result['nonstrict_threshold'] = dict(n=n,t=t,p=p,r=r,k=k,q=q,Y=r-p,owner=tau[q])
    return result


def check_endpoint(n, ar, counts, examples):
    selected,tau = history(n, ar)
    counts['endpoints'] += 1
    for t in selected:
        rates = [d for d in ar.divisors[n-t] if d < t]
        if not rates:
            continue
        for k in range(1, (t-1)//rates[0] + 1):
            eligible = [d for d in rates if k*d < t]
            y = ar.wheel(k)
            bs = {d: blockers(n,t-k*d,tau,ar) for d in eligible}
            cut = {b for b in selected if b<t and
                   all(k%q == 0 for q in ar.factors[n-b] if q<t)}
            for d in eligible:
                counts['divisor_shadow_rows'] += 1
                require(bs[d], 'delayed divisor shadow has an actual blocker')
                for q in bs[d]:
                    counts['blocker_incidents'] += 1
                    require(q <= t-k*d-tau[q] < t, 'actual predecessor gap')
                    require((n-t)%q != 0 and k%q != 0, 'actual multiplier cancellation')
                    require(q>y and tau[q] not in cut, 'wheel and truncated mask')
            for p,r in combinations(eligible,2):
                counts['divisor_shadow_pairs'] += 1
                if ar.spf[p] == p and ar.spf[r] == r:
                    counts['prime_shadow_pairs'] += 1
                common = bs[p] & bs[r]
                for q in common:
                    counts['shared_prime_cancellations'] += 1
                    require((r-p)%q == 0, 'common label divides source difference')
                require((r-p)%math.prod(common) == 0, 'common-label product divides gap')
                if len(common)>1:
                    counts['multi_label_products'] += 1
                shadow_gcd = math.gcd(n-t+k*p,n-t+k*r)
                for b in selected:
                    if b >= t-k*r:
                        break
                    modulus = math.gcd(n-b,shadow_gcd)
                    counts['composite_modulus_checks'] += 1
                    require(math.gcd(n-b,n-t) == 1, 'actual selected marks coprime')
                    require(math.gcd(modulus,k) == 1 and (r-p)%modulus == 0,
                            'arbitrary modulus cancellation')
                    if modulus>1:
                        counts['nontrivial_moduli'] += 1
                    if modulus>1 and ar.spf[modulus] != modulus:
                        counts['composite_nontrivial_moduli'] += 1
                        examples.setdefault('composite_modulus',dict(n=n,t=t,b=b,p=p,r=r,k=k,Q=modulus))
                if r-p <= y:
                    counts['wheel_cluster_pairs'] += 1
                    require(not common, 'every blocker assignment is injective')
                    if cut:
                        counts['nonempty_masked_cut_pairs'] += 1
                    if 0 in cut:
                        counts['masked_positive_pairs'] += 1
                        require(all(tau[q]>0 for q in bs[p]|bs[r]), 'positive blockers')
                    if k*(r-p)>y:
                        counts['beyond_short_offset_window'] += 1
                    if any(tau[q]==tau[s] for q in bs[p] for s in bs[r]):
                        counts['shared_owner_cluster_pairs'] += 1
            for left in eligible:
                cluster = [d for d in eligible if left <= d <= left+y]
                if len(cluster)<2:
                    continue
                chosen = [min(bs[d]) for d in cluster]
                require(len(set(chosen)) == len(chosen), 'cluster injective assignment')
                fibers = defaultdict(list)
                for q in chosen:
                    fibers[tau[q]].append(q)
                for b,qs in fibers.items():
                    product = math.prod(qs)
                    counts['cluster_fiber_products'] += 1
                    require((n-b)%product == 0, 'distinct-label owner product divisibility')
                    require((y+1)**len(qs) <= product <= n-b, 'owner product height cost')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-endpoint', type=int, default=2000)
    args = parser.parse_args()
    require(args.max_endpoint>=2, 'maximum endpoint must be at least 2')
    ar = Arithmetic(max(args.max_endpoint,1249))
    fixtures = controls(ar)
    counts,examples = Counter(),{}
    for n in range(2,args.max_endpoint+1):
        check_endpoint(n,ar,counts,examples)
    if args.max_endpoint>=1249:
        for key in ['wheel_cluster_pairs','masked_positive_pairs',
                    'shared_owner_cluster_pairs','beyond_short_offset_window',
                    'cluster_fiber_products']:
            require(counts[key]>0, f'nonvacuous coverage required: {key}')
    print(json.dumps(dict(status='PASS', max_endpoint=args.max_endpoint,
                         counts=dict(sorted(counts.items())),examples=examples,
                         fixtures=fixtures,scope='Finite actual-history checks; no weighted asymptotic claim.'),
                     indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
