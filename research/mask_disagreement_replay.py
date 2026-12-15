"""Exact finite replay for same-endpoint mask transfer (no external packages)."""
from math import gcd, lcm

LIMIT = 256
F = [set() for _ in range(LIMIT + 1)]
for p in range(2, LIMIT + 1):
    if not F[p]:
        for v in range(p, LIMIT + 1, p):
            F[v].add(p)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def scan(n, mask):
    chosen, owner = set(), {}
    for a in range(n):
        labels = F[n-a] & mask
        if not labels.intersection(owner):
            chosen.add(a)
            owner.update((p, a) for p in labels)
    return chosen, owner


def gcd_scan(n):
    chosen = []
    for a in range(n):
        if all(gcd(n-a, n-b) == 1 for b in chosen):
            chosen.append(a)
    return set(chosen)


def risk(n, P, Q, U, B):
    first = {p: min((b for b in U[p] if p in F[n-b]), default=n) for p in Q-P}
    return {a for a in B if any(first.get(p, n) < a for p in F[n-a] & (Q-P))}


def replay(n, K, P, Q, A, oa, B, ob, U, L, w):
    check(P <= Q and all(a in U[p] for p,a in oa.items()), (n, K, 'hypotheses'))
    check(all(p in P for p in Q if p <= K), (n, K, 'cutoff'))
    check(not ((A ^ B) & set(range(K+1))), (n, K, 'prefix'))
    D = risk(n, P, Q, U, B)
    E = (A-B) | ((B-A)-D)
    charged = {}
    # For a retained prime, its pair of owners has only one later endpoint.
    for a in E:
        if a in A:
            candidates = {p for p in F[n-a] & P if oa.get(p) == a and ob.get(p, n) < a}
        else:
            candidates = {p for p in F[n-a] & P if ob.get(p) == a and oa.get(p, n) < a}
        check(bool(candidates), (n, K, a, 'missing stable edge'))
        for p in candidates:
            check(a >= p and a > K, (n, K, a, p, 'gap'))
            check(p not in charged or charged[p] == a, (n, K, p, 'duplicate charge'))
            charged[p] = a
    cost = lambda s: sum(w[a] for a in s)
    budget = sum(L//max(K+1, p) for p in P)
    check(cost(E) <= budget, (n, K, 'joint error budget'))
    check(cost(B) - cost(D) - budget <= cost(A) <= cost(B) + budget,
          (n, K, 'sandwich'))
    return E, D


def main():
    first_gain = first_propagated_loss = None
    total = 0
    for n in range(2, LIMIT+1):
        allp = set().union(*F[:n+1])
        A, oa = scan(n, allp)
        check(A == gcd_scan(n), (n, 'independent full scan'))
        L = lcm(*range(1,n+2))
        w = [0] + [L//a for a in range(1,n)]
        exact = {p: ({oa[p]} if p in oa else set()) for p in allp}
        refined = {p: exact[p] | {a for a in range(n) if a%3==0 and p in F[n-a] and a%5==p%5} for p in allp}
        broad = {p: A|{a for a in range(n) if a%3==0} for p in allp}
        for K in range(n+1):
            P = {p for p in allp if p <= K}
            B, ob = scan(n, P)
            E,D = replay(n,K,P,allp,A,oa,B,ob,exact,L,w)
            if A-B and first_gain is None:
                first_gain = n,K,tuple(sorted(A-B))
            if (B-A)-D and first_propagated_loss is None:
                first_propagated_loss = n,K,tuple(sorted((B-A)-D))
            if n == 20 and K == 3:
                check(A-B == {11} and ob[3] == 5 and oa[3] == 11, 'gain fixture')
            if n == 114 and K == 17:
                check(19 in B-A and 29 in A-B and 97 in (B-A)-D, 'cascade fixture')
                check(ob[5] == 19 and oa[5] == 29 and oa[17] == 29 and ob[17] == 97,
                      'cascade owner labels')
            # Replace exact actual history with a certified superset.
            _,D2 = replay(n,K,P,allp,A,oa,B,ob,refined,L,w)
            _,D3 = replay(n,K,P,allp,A,oa,B,ob,broad,L,w)
            check(D <= D2 <= D3, (n,K,'envelope monotonicity'))
            total += 3
        # Non-cutoff nested masks; keep cap(p) instead of the scalar bound.
        for K in (0, 2, n//5):
            Q = {p for p in allp if p <= K or p % 4 == 1 or p % 6 == 5}
            P = {p for p in Q if p <= K or p % 4 == 1}
            AA, ooa = scan(n,Q)
            BB, oob = scan(n,P)
            replay(n,K,P,Q,AA,ooa,BB,oob,{p:set(range(n)) for p in Q},L,w)
            total += 1
    check(first_gain == (20,3,(11,)), first_gain)
    check(first_propagated_loss == (114,17,(97,)), first_propagated_loss)
    print(f'PASS {total} exact weighted comparisons; n=2..{LIMIT}; first gain={first_gain}; first propagated loss={first_propagated_loss}')


if __name__ == '__main__':
    main()
