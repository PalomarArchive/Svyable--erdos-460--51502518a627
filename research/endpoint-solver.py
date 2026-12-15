"""Exact finite single-endpoint inverse solver; no asymptotic claim.

For planned selected offsets S (anchor 0 included), each prime p<=D
has one variable r_p. A residue is allowed iff at most one member of S
occupies it. A rejected d needs an allowed literal (p,d%p) with an
earlier selected owner. CRT realizes a consistent assignment, not
independent witnesses. A partial CRT class is a lower bound on the
least endpoint of every completion; use that bound for pruning.
"""
from collections import Counter
from math import gcd, isqrt, prod


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def primes(D):
    return tuple(p for p in range(2, D+1)
                 if all(p % q for q in range(2, isqrt(p)+1)))


def direct(n, D):
    selected = [0]
    for d in range(1, D+1):
        if all(gcd(n-d, n-a) == 1 for a in selected):
            selected.append(d)
    return tuple(selected[1:])


def constraints(D, selected):
    if D < 1 or any(not 1 <= a <= D for a in selected):
        raise ValueError("offset outside strict prefix")
    S = (0,) + tuple(sorted(set(selected)))
    ps = primes(D)
    domains = {}
    clauses = {d: [] for d in range(1, D+1) if d not in S}
    for p in ps:
        counts = Counter(a % p for a in S)
        domains[p] = tuple(r for r in range(p) if counts[r] <= 1)
        owner = {a % p: a for a in S if counts[a % p] == 1}
        for d, opts in clauses.items():
            r = d % p
            if r in owner and owner[r] < d:
                opts.append((p, r))
    return domains, {d: tuple(opts) for d, opts in clauses.items()}


def first_after(a, m, D):
    """Least integer > D in residue class a modulo m."""
    return a + ((D-a)//m+1)*m


def combine(a, m, p, r):
    return a + m*((r-a)*pow(m, -1, p) % p), m*p


def least_endpoint(D, selected, cap=None):
    """Exact minimum n>D, optionally restricted to n<=cap; None if empty.

    Branch over the finite domain of each prime. Unsatisfied clauses
    must retain a literal in an unassigned prime; prune otherwise.
    No arbitrary greedy cover and no lower-bound claim from a sample.
    """
    selected = tuple(sorted(set(selected)))
    domains, clauses = constraints(D, selected)
    if any(not rs for rs in domains.values()) or any(not c for c in clauses.values()):
        return None
    order = sorted(domains, key=lambda p: (len(domains[p]), p))
    best = cap+1 if cap is not None else D+prod(order)+1
    found = None

    def visit(i, a, m, pending):
        nonlocal best, found
        if first_after(a, m, D) >= best:
            return
        if i == len(order):
            if pending:
                return
            found = best = first_after(a, m, D)
            return
        p = order[i]
        children = []
        for r in domains[p]:
            rest = {}
            for d, opts in pending.items():
                if (p, r) in opts:
                    continue
                left = tuple((q, s) for q, s in opts if q != p)
                if not left:
                    break
                rest[d] = left
            else:
                b, m2 = combine(a, m, p, r)
                children.append((first_after(b, m2, D), b, m2, rest))
        for _, b, m2, rest in sorted(children, key=lambda x: x[0]):
            visit(i+1, b, m2, rest)

    visit(0, 0, 1, clauses)
    return found


def run():
    total = 0
    feasible = 0
    locally_false = []
    capped = 0
    for D in range(1, 13):
        P = prod(primes(D))
        truth = {}
        for n in range(D+1, D+P+1):
            truth.setdefault(direct(n, D), n)
        # All 2^D plans, including the invalid omitted-first-offset case.
        for mask in range(1 << D):
            S = tuple(d for d in range(1, D+1) if mask >> (d-1) & 1)
            exact = least_endpoint(D, S)
            expected = truth.get(S)
            require(exact == expected, ("min endpoint", D, S, exact, expected))
            total += 1
            if exact is not None:
                feasible += 1
                require(direct(exact, D) == S, ("endpoint replay", D, S))
                require(least_endpoint(D, S, exact-1) is None,
                        ("strict cap", D, S, exact))
                require(least_endpoint(D, S, exact) == exact,
                        ("inclusive cap", D, S, exact))
                capped += 2
            domains, clauses = constraints(D, S)
            if all(domains.values()) and all(clauses.values()) and exact is None:
                locally_false.append((D, S))
    require(locally_false and locally_false[0][0] == 12,
            ("first obstruction", locally_false[:1]))
    S = (1,2,4,12)
    domains, clauses = constraints(12, S)
    require(all(domains.values()) and all(clauses.values()), "local plausibility")
    require(clauses[6] == ((5,1),) and clauses[10] == ((5,0),),
            ("incompatible forced residues", clauses))
    require(least_endpoint(12, S) is None, "impossible plan")
    print(f"PASS {total} plans, {feasible} realizable, {capped} cap controls")
    print(f"Local-but-inconsistent plans through D=12: {len(locally_false)}")
    print("First depth:", locally_false[0][0], "; explicit obstruction:", S)

if __name__ == "__main__":
    run()
