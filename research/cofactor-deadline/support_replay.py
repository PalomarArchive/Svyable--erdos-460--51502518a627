"""Independent finite checks of deadline-support pruning and rational mass.

The executable pruning uses only clean deadlines D <= H, where H is the
strict square-root prefix cutoff. At the initial envelope U0=Candidate,
Lean's initial_support_local theorem proves that this is EXACTLY the
all-deadline SupportPruned predicate on rows b <= H: future deadlines
cannot remove an earlier candidate. For later upper envelopes the same
cutoff need only give a weaker sound relaxation. For each prime only its
earliest deadline is needed: later supports contain the earlier support.
These finite tests make no asymptotic inference.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from replay import (candidate_factors, deadlines, factors, force, gcd_scan,
                    mass, prune, require, scan_from_factors)


def compatible(n, a, b):
    return a == b or gcd(n-a, n-b) == 1


def supports(n, U, D):
    return {p: {a for a in U if a <= d and (n-a) % p == 0}
            for p, d in D.items()}


def trial(n, H, counts):
    F = candidate_factors(n, H)
    U0 = set(F)
    G, tau = scan_from_factors(F)
    require(G == gcd_scan(n, H), ("direct gcd versus factor scan", n, H))
    D = deadlines(F, U0)
    A0 = supports(n, U0, D)
    U1 = prune(F, U0, D)
    L1 = force(F, U1)
    # Complete owner alternatives within the stated deadline cutoff.
    US = {b for b in U1
          if all(any(compatible(n, a, b) for a in A)
                 for A in A0.values())}
    LS = force(F, US)
    require(L1 <= LS <= G <= US <= U1 <= U0,
            ("support bracket", n, H))
    require(mass(L1) <= mass(LS) <= mass(G), ("support weight", n, H))
    counts["brackets"] += 1
    counts["direct_gcd_scans"] += 1
    A1 = supports(n, U1, D)
    for p, d in D.items():
        require(p in tau and 0 < tau[p] <= d <= H,
                ("positive deadline", n, p, d))
        require(tau[p] in A0[p] and tau[p] in A1[p],
                ("complete support", n, p, d))
        require(Fraction(1, d) <= mass(G & A1[p]),
                ("single support mass", n, p, d))
        counts["deadline_supports"] += 1
    for b in U1 - US:
        bad = [(p, A) for p, A in A0.items()
               if not any(compatible(n, a, b) for a in A)]
        require(bad and b not in G, ("disjunctive exclusion", n, b))
        counts["excluded_rows"] += 1
    # A deterministic legal packing, not a maximum-packing claim.
    used = set(L1)
    chosen = []
    for p, d in sorted(D.items(), key=lambda pd: (pd[1], pd[0])):
        if not used & A1[p]:
            require(A1[p], ("nonempty ticket", n, p, d))
            chosen.append((p, d, A1[p]))
            used |= A1[p]
    credit = sum((Fraction(1, d) for _, d, _ in chosen), Fraction(0))
    owners = [tau[p] for p, _, _ in chosen]
    require(len(owners) == len(set(owners)) and not set(owners) & L1,
            ("distinct ticket owners", n))
    require(mass(L1) + credit <= mass(G), ("packed mass", n, chosen))
    counts["packed_families"] += 1
    counts["packed_tickets"] += len(chosen)
    return dict(F=F, G=G, tau=tau, D=D, A0=A0, A1=A1,
                U1=U1, L1=L1, US=US, LS=LS, credit=credit)


def hypothesis_controls(counts):
    # Equal offsets are compatible even when their own mark is not squarefree
    # or coprime to itself. Omitting equality rejects an actual owner.
    require(1 in gcd_scan(3, 2) and compatible(3, 1, 1)
            and gcd(2, 2) != 1, "self-owner equality control")
    # Two different prime demands can be acquired at the same selected row.
    G, tau = scan_from_factors(candidate_factors(7, 6))
    require(tau[2] == tau[3] == 1 and mass(G) == Fraction(5, 3)
            and Fraction(2) > mass(G), "overlapping support credit control")
    # A ticket cannot be added once again on top of the same forced row.
    require(mass({1}) + Fraction(1) > mass(gcd_scan(3, 2)),
            "ticket versus lower-set overlap control")
    # An anchor-owned prime has no necessarily positive owner. Its support
    # can be empty, making the incorrect conflict rule vacuous.
    anchor_support = {a for a in range(1, 2)
                      if gcd(2-a, 2) == 1 and (2-a) % 2 == 0}
    require(not anchor_support and 1 in gcd_scan(2, 1),
            "anchor exclusion control")
    # At n=5 the pure prime row at D=3 certifies tau(2)<=3. Removing the
    # true owner 1 from {1,3} manufactures a false exclusion of row 1.
    A = {a for a in range(1, 4) if gcd(5-a, 5) == 1 and (5-a) % 2 == 0}
    require(A == {1, 3} and 1 in gcd_scan(5, 4)
            and not compatible(5, 3, 1), "incomplete support control")
    # The same failure also occurs for a target distinct from the owner.
    A = {a for a in range(1, 10) if gcd(11-a, 11) == 1 and (11-a) % 2 == 0}
    require(A == {1, 3, 5, 7, 9} and {1, 2} <= gcd_scan(11, 10)
            and compatible(11, 1, 2) and not compatible(11, 5, 2),
            "incomplete support distinct-target control")
    require(not candidate_factors(0, 0) and not candidate_factors(1, 0),
            "empty strict prefix boundaries")
    counts["hypothesis_controls"] += 7


def fixture_4469(data):
    n = 4469
    require(data["D"][7] == 10 and data["A0"][7] == {3, 10},
            "4469 prime-seven alternatives")
    require(factors(n-3) == [2, 7, 11, 29]
            and factors(n-10) == [7, 13]
            and factors(n-36) == [11, 13, 31], "4469 arithmetic")
    require(36 in data["U1"] and 36 not in data["US"]
            and 58 not in data["L1"] and 58 in data["LS"],
            "4469 strict new selection")
    require(data["D"][11] == 58 and data["A1"][11] == {36, 58}
            and not data["L1"] & {36, 58}, "4469 mass-only ticket")
    old = Fraction(1540853, 637560)
    improved = Fraction(45003517, 18489240)
    require(mass(data["L1"]) == old
            and old + Fraction(1, 58) == improved
            and mass(data["LS"]) == mass(data["G"]) == improved,
            "4469 exact rational gain")
    print("4469 old mass", old, "improved mass", improved, "gain", Fraction(1, 58))


def fixture_prime_14759(data):
    n = 14759
    require(factors(n) == [n], "14759 primality by independent trial division")
    require(data["D"][7] == 10 and data["A0"][7] == {3, 10},
            "14759 prime-seven alternatives")
    require({a for a in data["U1"] if a < 118 and (n-a) % 11 == 0} == {96},
            "14759 unique remaining earlier alternative")
    require(n-118 == 11**4 and factors(n-96) == [11, 31, 43]
            and gcd(n-3, n-96) == 31 and gcd(n-10, n-96) == 43,
            "14759 arithmetic")
    require(96 not in data["US"] and data["LS"] - data["L1"] == {118}
            and mass(data["LS"]) - mass(data["L1"]) == Fraction(1, 118),
            "14759 prime endpoint gain")
    print("14759 prime endpoint gain", Fraction(1, 118))


def main():
    counts = Counter()
    first_upper = None
    first_lower = None
    fixture = None
    for n in range(2, 4501):
        H = isqrt(n-1)
        data = trial(n, H, counts)
        if first_upper is None and data["U1"] != data["US"]:
            first_upper = (n, sorted(data["U1"] - data["US"]))
        if first_lower is None and data["L1"] != data["LS"]:
            first_lower = (n, sorted(data["LS"] - data["L1"]))
        if n == 4469:
            fixture = data
        if n == 2929:
            require(38 in data["G"] and 38 not in data["LS"],
                    "one-round forced set is not the full selected set")
            counts["selected_not_forced_controls"] += 1
        counts["strict_prefixes"] += 1
    require(first_upper == (4469, [36]), ("first strict-prefix exclusion", first_upper))
    require(first_lower == (4469, [58]), ("first strict-prefix lower gain", first_lower))
    require(fixture is not None, "missing 4469 fixture")
    fixture_4469(fixture)
    fixture_prime_14759(trial(14759, isqrt(14758), counts))
    hypothesis_controls(counts)
    print("first strict-prefix support exclusion", first_upper)
    print("first strict-prefix support lower gain", first_lower)
    print("selected but not one-round forced: n=2929, offset=38")
    print("cutoff D <= floor(sqrt(n-1)) is exact for the initial candidate envelope by initial_support_local")
    for key, value in sorted(counts.items()):
        print(key, value)


if __name__ == "__main__":
    main()
