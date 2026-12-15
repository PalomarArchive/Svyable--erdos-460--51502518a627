#!/usr/bin/env python3
"""Exact all-edge / all-reachable-chain replay for FirstResidueChains.lean."""
from math import gcd

MAX_N = 1000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor_table(N):
    factors = [[] for _ in range(N + 1)]
    primes = []
    for p in range(2, N + 1):
        if not factors[p]:
            primes.append(p)
            for m in range(p, N + 1, p):
                factors[m].append(p)
    return primes, factors


def scan(n, factors):
    owner = {}
    selected = []
    for d in range(n):
        fs = factors[n-d]
        if all(p not in owner for p in fs):
            selected.append(d)
            owner.update((p, d) for p in fs)
    return owner, selected


def gcd_scan(n):
    selected = []
    for d in range(n):
        if all(gcd(n-d, n-b) == 1 for b in selected):
            selected.append(d)
    return selected


def debt_parents(n, p, owner, factors):
    r = n % p
    return [q for q in factors[n//p] if q < p and owner[q] < r]


def priority_parents(n, p, owner, factors):
    return [q for q in debt_parents(n, p, owner, factors)
            if owner[q] == 0 or gcd(n, n % p) == 1]


def main():
    primes, factors = factor_table(MAX_N)
    counts = dict(endpoints=0, late=0, edges=0, priority=0,
                  internal=0, even_internal=0, even_four=0, chain_pairs=0)
    max_even_depth = 0
    for n in range(2, MAX_N+1):
        tau, selected = scan(n, factors)
        require(selected == gcd_scan(n), ("independent gcd scan", n))
        counts["endpoints"] += 1
        # For each late p, keep all reachable (terminal late r, k)
        # pairs, over ALL priority edge choices, not one tie-breaker.
        reach = {}
        for p in primes:
            if p >= n:
                break
            ws = debt_parents(n, p, tau, factors)
            late = p < tau[p]
            require(late == bool(ws), ("first-hit iff", n, p))
            if not late:
                continue
            counts["late"] += 1
            counts["edges"] += len(ws)
            for q in ws:
                require((n%p-tau[q]) % q == 0, ("gap", n, p, q))
                if q < tau[q]:
                    require(2*q < p, ("all-input factor 2", n, p, q))
                    counts["internal"] += 1
            priority = priority_parents(n, p, tau, factors)
            require(bool(priority), ("priority existence", n, p))
            counts["priority"] += len(priority)
            terminals = set()
            for q in priority:
                if tau[q] <= q:
                    terminals.add((p, 0))
                    continue
                if n % 2 == 0:
                    require(3*q < p, ("factor 3", n, p, q))
                    counts["even_internal"] += 1
                    if gcd(n, n%q) == 1:
                        require(4*q+n%q < p, ("factor 4 plus residue", n, p, q))
                        counts["even_four"] += 1
                terminals.update((r, k+1) for r, k in reach[q])
            require(bool(terminals), ("root existence", n, p))
            reach[p] = terminals
            for r, k in terminals:
                require(2**k*r <= p, ("chain factor 2", n, p, r, k))
                if n % 2 == 0:
                    require(3**k*r <= p, ("chain factor 3", n, p, r, k))
                    require(4**k*3*r <= 4*p, ("chain factor 4", n, p, r, k))
                    max_even_depth = max(max_even_depth, k)
                counts["chain_pairs"] += 1

    # Real nonvacuity: 2 internal edges, then the early anchor root.
    n = 986
    tau, _ = scan(n, factors)
    chain = [71, 13, 3, 2]
    require([tau[p] for p in chain] == [915, 37, 5, 0], ("chain times", tau))
    for p, q in zip(chain, chain[1:]):
        require(q in priority_parents(n, p, tau, factors), ("fixture edge", p, q))
    # The stronger factors really need their hypotheses.
    for n, p, q, tag in [(302,19,5,"four"), (254,17,7,"priority"),
                          (549,19,7,"even")]:
        tau, _ = scan(n, factors)
        require(q in debt_parents(n,p,tau,factors) and q < tau[q],
                ("actual internal edge", tag))
        if tag == "four":
            require(q in priority_parents(n,p,tau,factors)
                    and gcd(n,n%q) > 1 and p <= 4*q,
                    ("factor 4 requires parent first-hit eligibility", n))
        elif tag == "priority":
            require(q not in priority_parents(n,p,tau,factors) and p <= 3*q,
                    ("factor 3 requires priority", n))
        else:
            require(n % 2 == 1 and p <= 3*q,
                    ("factor 3 requires even endpoint", n))
    require(max_even_depth >= 2, ("nontrivial chain", max_even_depth))
    print("PASS:", counts, "max_even_depth=", max_even_depth)
    print("Fixtures: n=986 (71 -> 13 -> 3 -> 2), 302, 254, 549")


if __name__ == "__main__":
    main()
