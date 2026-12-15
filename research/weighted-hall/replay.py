#!/usr/bin/env python3
"""Independent exact replay of the genuine n=11 weighted Hall obstruction.

This is a finite verification script, not a proof of divergence for Erdos 460.
It uses only the Python standard library.  Run with Python 3.10 or newer:

    python3 replay.py
    python3 -O replay.py

Every verification uses ``require`` rather than ``assert`` so that optimized
Python performs the same checks.  The two greedy scans, subset-cut enumeration,
integer maximum flow, and exhaustive unit allocation are separate algorithms.

The complete seed-free graph includes every rejected offset a with
gcd(n-a,n)=1, and every earlier positive selected owner b sharing a prime.
Selected owners with no incident rows remain columns of the graph.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from typing import Iterable, Mapping


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


Q = Fraction


def subsets(items: tuple[int, ...]) -> Iterable[tuple[int, ...]]:
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def prime_divisors(value: int) -> frozenset[int]:
    require(value >= 1, "prime_divisors expects a positive integer")
    remaining = value
    factors: set[int] = set()
    trial = 2
    while trial * trial <= remaining:
        if remaining % trial == 0:
            factors.add(trial)
            while remaining % trial == 0:
                remaining //= trial
        trial += 1
    if remaining > 1:
        factors.add(remaining)
    return frozenset(factors)


def gcd_scan(n: int) -> tuple[int, ...]:
    """Literal specification: offset zero, then compare every earlier owner."""
    require(n >= 2, "gcd_scan requires n >= 2")
    selected = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return tuple(selected)


def factor_scan(n: int) -> tuple[int, ...]:
    """Independent implementation using the union of claimed prime factors."""
    require(n >= 2, "factor_scan requires n >= 2")
    claimed = set(prime_divisors(n))
    selected = [0]
    for a in range(1, n):
        factors = prime_divisors(n - a)
        if claimed.isdisjoint(factors):
            selected.append(a)
            claimed.update(factors)
    return tuple(selected)


@dataclass(frozen=True)
class Graph:
    rows: tuple[int, ...]
    owners: tuple[int, ...]
    neighbors: Mapping[int, tuple[int, ...]]

    def __post_init__(self) -> None:
        require(len(set(self.rows)) == len(self.rows), "duplicate row")
        require(len(set(self.owners)) == len(self.owners), "duplicate owner")
        require(set(self.neighbors) == set(self.rows), "neighbor domain mismatch")
        for a in self.rows:
            require(len(set(self.neighbors[a])) == len(self.neighbors[a]),
                    "duplicate neighbor")
            require(set(self.neighbors[a]).issubset(self.owners),
                    "neighbor outside owner set")


def complete_seed_free_graph(n: int, selected: tuple[int, ...]) -> Graph:
    positive = tuple(b for b in selected if b > 0)
    selected_set = set(selected)
    rows = tuple(a for a in range(1, n)
                 if a not in selected_set and gcd(n - a, n) == 1)
    neighbors = {
        a: tuple(b for b in positive
                 if b < a and gcd(n - a, n - b) > 1)
        for a in rows
    }
    require(all(neighbors[a] for a in rows),
            "genuine seed-free rejection has no positive earlier blocker")
    return Graph(rows, positive, neighbors)


def factor_seed_free_graph(n: int, selected: tuple[int, ...]) -> Graph:
    positive = tuple(b for b in selected if b > 0)
    selected_set = set(selected)
    factors = {a: prime_divisors(n - a) for a in range(n)}
    rows = tuple(a for a in range(1, n)
                 if a not in selected_set and factors[a].isdisjoint(factors[0]))
    neighbors = {
        a: tuple(b for b in positive
                 if b < a and not factors[a].isdisjoint(factors[b]))
        for a in rows
    }
    return Graph(rows, positive, neighbors)


def neighborhood(graph: Graph, rows: Iterable[int]) -> frozenset[int]:
    return frozenset(b for a in rows for b in graph.neighbors[a])


def validate_weights(graph: Graph, demand: Mapping[int, Q],
                     capacity: Mapping[int, Q]) -> None:
    require(set(demand) == set(graph.rows), "demand domain mismatch")
    require(set(capacity) == set(graph.owners), "capacity domain mismatch")
    require(all(value >= 0 for value in demand.values()), "negative demand")
    require(all(value >= 0 for value in capacity.values()), "negative capacity")


def row_defect(graph: Graph, rows: Iterable[int], demand: Mapping[int, Q],
               capacity: Mapping[int, Q]) -> Q:
    chosen = tuple(rows)
    return (sum((demand[a] for a in chosen), Q(0))
            - sum((capacity[b] for b in neighborhood(graph, chosen)), Q(0)))


def max_row_cut(graph: Graph, demand: Mapping[int, Q],
                capacity: Mapping[int, Q]) -> tuple[Q, tuple[int, ...]]:
    validate_weights(graph, demand, capacity)
    best, witness = Q(0), ()
    for chosen in subsets(graph.rows):
        defect = row_defect(graph, chosen, demand, capacity)
        if defect > best:
            best, witness = defect, chosen
    return best, witness


def max_trapped_owner_cut(graph: Graph, demand: Mapping[int, Q],
                          capacity: Mapping[int, Q]) -> tuple[Q, tuple[int, ...]]:
    """Owner cut B traps exactly the rows whose entire neighborhood is in B."""
    validate_weights(graph, demand, capacity)
    best, witness = Q(0), ()
    for chosen in subsets(graph.owners):
        owner_set = set(chosen)
        trapped = tuple(a for a in graph.rows
                        if set(graph.neighbors[a]).issubset(owner_set))
        defect = (sum((demand[a] for a in trapped), Q(0))
                  - sum((capacity[b] for b in chosen), Q(0)))
        if defect > best:
            best, witness = defect, chosen
    return best, witness


def minimum_congestion_rows(graph: Graph, demand: Mapping[int, Q],
                             base: Mapping[int, Q]) -> Q | None:
    """None denotes infinite congestion: positive demand with zero reservoir."""
    validate_weights(graph, demand, base)
    answer = Q(0)
    for chosen in subsets(graph.rows):
        weight = sum((demand[a] for a in chosen), Q(0))
        reservoir = sum((base[b] for b in neighborhood(graph, chosen)), Q(0))
        if reservoir == 0:
            if weight > 0:
                return None
        else:
            answer = max(answer, weight / reservoir)
    return answer


def minimum_congestion_owners(graph: Graph, demand: Mapping[int, Q],
                               base: Mapping[int, Q]) -> Q | None:
    validate_weights(graph, demand, base)
    answer = Q(0)
    for chosen in subsets(graph.owners):
        owner_set = set(chosen)
        trapped = tuple(a for a in graph.rows
                        if set(graph.neighbors[a]).issubset(owner_set))
        weight = sum((demand[a] for a in trapped), Q(0))
        reservoir = sum((base[b] for b in chosen), Q(0))
        if reservoir == 0:
            if weight > 0:
                return None
        else:
            answer = max(answer, weight / reservoir)
    return answer


def rational_max_flow(graph: Graph, demand: Mapping[int, Q],
                       capacity: Mapping[int, Q]) -> tuple[Q, dict[tuple[int, int], Q]]:
    """Edmonds-Karp on an integer-scaled network, independent of cut enumeration."""
    validate_weights(graph, demand, capacity)
    scale = 1
    for value in tuple(demand.values()) + tuple(capacity.values()):
        scale = lcm(scale, value.denominator)

    def units(value: Q) -> int:
        scaled = value * scale
        require(scaled.denominator == 1, "nonintegral scaled capacity")
        return scaled.numerator

    r_count, o_count = len(graph.rows), len(graph.owners)
    source, sink = 0, r_count + o_count + 1
    size = sink + 1
    residual = [[0] * size for _ in range(size)]
    adjacent: list[list[int]] = [[] for _ in range(size)]
    row_nodes = {a: i + 1 for i, a in enumerate(graph.rows)}
    owner_nodes = {b: r_count + i + 1 for i, b in enumerate(graph.owners)}
    total = sum(units(demand[a]) for a in graph.rows)

    def edge(u: int, v: int, value: int) -> None:
        adjacent[u].append(v)
        adjacent[v].append(u)
        residual[u][v] = value

    for a in graph.rows:
        edge(source, row_nodes[a], units(demand[a]))
        for b in graph.neighbors[a]:
            edge(row_nodes[a], owner_nodes[b], total)
    for b in graph.owners:
        edge(owner_nodes[b], sink, units(capacity[b]))

    flow = 0
    while True:
        previous = [-1] * size
        previous[source] = source
        queue = deque([source])
        while queue and previous[sink] == -1:
            u = queue.popleft()
            for v in adjacent[u]:
                if previous[v] == -1 and residual[u][v] > 0:
                    previous[v] = u
                    queue.append(v)
                    if v == sink:
                        break
        if previous[sink] == -1:
            break
        increment = total
        v = sink
        while v != source:
            u = previous[v]
            increment = min(increment, residual[u][v])
            v = u
        require(increment > 0, "zero augmenting path")
        v = sink
        while v != source:
            u = previous[v]
            residual[u][v] -= increment
            residual[v][u] += increment
            v = u
        flow += increment

    allocation = {(a, b): Q(residual[owner_nodes[b]][row_nodes[a]], scale)
                  for a in graph.rows for b in graph.neighbors[a]}
    for a in graph.rows:
        require(sum((allocation[a, b] for b in graph.neighbors[a]), Q(0))
                <= demand[a], "flow exceeds row demand")
    for b in graph.owners:
        require(sum((allocation.get((a, b), Q(0)) for a in graph.rows), Q(0))
                <= capacity[b], "flow exceeds owner capacity")
    require(sum(allocation.values(), Q(0)) == Q(flow, scale),
            "extracted flow total mismatch")
    return Q(flow, scale), allocation


def exhaustive_unit_allocation(graph: Graph, demand: Mapping[int, int],
                                capacity: Mapping[int, int]) -> int:
    """Enumerate every per-row split, allowing uncovered demand; maximize sent units.

    This routine does not call max-flow or either cut implementation.  Memoized
    remaining-capacity states keep the exhaustive small tests modest in size.
    """
    require(all(value >= 0 for value in demand.values()), "negative unit demand")
    require(all(value >= 0 for value in capacity.values()), "negative unit capacity")
    owner_index = {b: i for i, b in enumerate(graph.owners)}

    @lru_cache(maxsize=None)
    def search(row_index: int, remaining: tuple[int, ...]) -> int:
        if row_index == len(graph.rows):
            return 0
        a = graph.rows[row_index]
        indices = tuple(owner_index[b] for b in graph.neighbors[a])
        best = 0

        def split(position: int, unassigned: int, available: tuple[int, ...],
                  sent: int) -> None:
            nonlocal best
            if position == len(indices):
                best = max(best, sent + search(row_index + 1, available))
                return
            owner = indices[position]
            for amount in range(min(unassigned, available[owner]) + 1):
                changed = list(available)
                changed[owner] -= amount
                split(position + 1, unassigned - amount, tuple(changed), sent + amount)

        split(0, demand[a], remaining, 0)
        return best

    return search(0, tuple(capacity[b] for b in graph.owners))


def verify_generic_case(graph: Graph, unit_demand: tuple[int, ...],
                         unit_capacity: tuple[int, ...], scale: Q = Q(1)) -> None:
    demands_i = dict(zip(graph.rows, unit_demand))
    capacities_i = dict(zip(graph.owners, unit_capacity))
    demand = {a: Q(value) * scale for a, value in demands_i.items()}
    capacity = {b: Q(value) * scale for b, value in capacities_i.items()}
    row_max, _ = max_row_cut(graph, demand, capacity)
    owner_max, _ = max_trapped_owner_cut(graph, demand, capacity)
    require(row_max == owner_max, "row and trapped-owner maxima disagree")
    delivered, _ = rational_max_flow(graph, demand, capacity)
    total = sum(demand.values(), Q(0))
    require(total - delivered == row_max, "flow deficiency differs from cut maximum")
    exhaustive = exhaustive_unit_allocation(graph, demands_i, capacities_i)
    require(delivered == scale * exhaustive, "flow differs from exhaustive allocation")
    require(minimum_congestion_rows(graph, demand, capacity)
            == minimum_congestion_owners(graph, demand, capacity),
            "row and trapped-owner congestion differ")


def all_graphs(row_count: int, owner_count: int) -> Iterable[Graph]:
    rows = tuple(range(row_count))
    owners = tuple(range(owner_count))
    for bits in range(1 << (row_count * owner_count)):
        neighbors = {
            a: tuple(b for b in owners if bits & (1 << (a * owner_count + b)))
            for a in rows
        }
        yield Graph(rows, owners, neighbors)


def generic_tests() -> int:
    count = 0
    # All 2-by-2 edge patterns, demands, and capacities in {0,1,2}.
    for graph in all_graphs(2, 2):
        for demand in product(range(3), repeat=2):
            for capacity in product(range(3), repeat=2):
                verify_generic_case(graph, demand, capacity)
                count += 1
    # Three rows: all edge patterns and all capacities, with representative
    # zero, positive, mixed, and genuinely splittable demands.
    for graph in all_graphs(3, 2):
        for demand in ((0, 0, 0), (1, 1, 1), (2, 1, 1), (1, 2, 0)):
            for capacity in product(range(3), repeat=2):
                verify_generic_case(graph, demand, capacity)
                count += 1
    # Three owners: all patterns and binary capacities, rational-scaled units.
    for graph in all_graphs(2, 3):
        for demand in ((1, 1), (2, 1), (1, 2)):
            for capacity in product(range(2), repeat=3):
                verify_generic_case(graph, demand, capacity, Q(2, 3))
                count += 1

    empty = Graph((), (), {})
    verify_generic_case(empty, (), ())
    require(minimum_congestion_rows(empty, {}, {}) == 0,
            "empty problem should have zero congestion")
    no_owner = Graph((0,), (), {0: ()})
    verify_generic_case(no_owner, (2,), ())
    require(minimum_congestion_rows(no_owner, {0: Q(2)}, {}) is None,
            "positive no-owner demand should have infinite congestion")
    verify_generic_case(no_owner, (0,), ())
    zero_rows = Graph((), (0, 1), {})
    verify_generic_case(zero_rows, (), (1, 2))
    split = Graph((0,), (0, 1), {0: (0, 1)})
    verify_generic_case(split, (2,), (1, 1))
    delivered, allocation = rational_max_flow(split, {0: Q(2)}, {0: Q(1), 1: Q(1)})
    require(delivered == 2 and allocation == {(0, 0): Q(1), (0, 1): Q(1)},
            "positive split case must use both owners")
    count += 5
    return count


def genuine_history_tests() -> tuple[Q, Q]:
    for n in range(2, 257):
        selected_gcd = gcd_scan(n)
        selected_factors = factor_scan(n)
        require(selected_gcd == selected_factors, f"independent scans differ at n={n}")
        if n <= 96:
            graph_gcd = complete_seed_free_graph(n, selected_gcd)
            graph_factors = factor_seed_free_graph(n, selected_factors)
            require(graph_gcd == graph_factors, f"independent graphs differ at n={n}")

    # Below n=11, at most one usable owner makes every nonnegative proper
    # subset demand at most the global demand with the identical neighborhood.
    for n in range(2, 11):
        graph = complete_seed_free_graph(n, gcd_scan(n))
        require(len(neighborhood(graph, graph.rows)) <= 1,
                f"unexpected earlier hidden-cut possibility at n={n}")

    selected = gcd_scan(11)
    require(selected == (0, 1, 2, 4, 10), "incorrect complete n=11 history")
    require(sum((Q(1, a) for a in selected if a), Q(0)) == Q(37, 20),
            "incorrect S(11)")
    graph = complete_seed_free_graph(11, selected)
    require(graph.rows == (3, 5, 6, 7, 8, 9), "incorrect full rejected-row set")
    expected_neighbors = {3: (1,), 5: (1, 2), 6: (1,), 7: (1,), 8: (2,), 9: (1,)}
    require(dict(graph.neighbors) == expected_neighbors, "omitted or invented legal owner")
    expected_primes = {(3, 1): frozenset({2}), (5, 1): frozenset({2}),
                       (5, 2): frozenset({3}), (6, 1): frozenset({5}),
                       (7, 1): frozenset({2}), (8, 2): frozenset({3}),
                       (9, 1): frozenset({2})}
    actual_primes = {(a, b): prime_divisors(gcd(11 - a, 11 - b))
                     for a in graph.rows for b in graph.neighbors[a]}
    require(actual_primes == expected_primes, "legal shared-prime labels differ")
    require(neighborhood(graph, graph.rows) == frozenset({1, 2}),
            "unused owners inflated the global neighborhood")

    demand = {a: Q(1, a) for a in graph.rows}
    base = {b: Q(1, b) for b in graph.owners}
    k = Q(3, 4)
    capacity = {b: k * base[b] for b in graph.owners}
    require(all(row_defect(graph, (a,), demand, capacity) <= 0 for a in graph.rows),
            "singleton shortcut does not pass")
    require(sum(demand.values(), Q(0)) == Q(2719, 2520), "full demand mismatch")
    require(sum((capacity[b] for b in neighborhood(graph, graph.rows)), Q(0)) == Q(9, 8),
            "global neighbor capacity mismatch")
    require(row_defect(graph, graph.rows, demand, capacity) == -Q(29, 630),
            "global shortcut should pass with the stated slack")
    defect, witness = max_row_cut(graph, demand, capacity)
    owner_defect, owner_witness = max_trapped_owner_cut(graph, demand, capacity)
    require(defect == Q(1, 252) and witness == (3, 6, 7, 9),
            "full n=11 maximum row cut differs")
    require(owner_defect == defect and owner_witness == (1,),
            "full n=11 trapped-owner cut differs")
    delivered, _ = rational_max_flow(graph, demand, capacity)
    require(sum(demand.values(), Q(0)) - delivered == defect,
            "n=11 exact flow deficiency differs from 1/252")

    optimum = minimum_congestion_rows(graph, demand, base)
    require(optimum == Q(95, 126), "incorrect exact minimum congestion")
    require(minimum_congestion_owners(graph, demand, base) == optimum,
            "congestion cut compression failed")
    optimal_capacity = {b: optimum * base[b] for b in graph.owners}
    delivered_optimal, _ = rational_max_flow(graph, demand, optimal_capacity)
    require(delivered_optimal == sum(demand.values(), Q(0)),
            "stated optimum does not admit complete allocation")
    explicit_load = {1: Q(95, 126), 2: Q(13, 40), 4: Q(0), 10: Q(0)}
    require(sum(explicit_load.values(), Q(0)) == sum(demand.values(), Q(0)),
            "explicit optimum allocation loses demand")
    require(all(explicit_load[b] <= optimal_capacity[b] for b in graph.owners),
            "explicit optimum allocation exceeds capacity")

    # Exact smaller connected witness, retained as a second independent check.
    small = Graph((3, 5, 6), graph.owners, {a: graph.neighbors[a] for a in (3, 5, 6)})
    small_demand = {a: Q(1, a) for a in small.rows}
    small_capacity = {b: Q(7, 15) * base[b] for b in small.owners}
    require(row_defect(small, small.rows, small_demand, small_capacity) == 0,
            "three-row global equality differs")
    require(max_row_cut(small, small_demand, small_capacity)[0] == Q(1, 30),
            "three-row hidden defect differs")
    require(minimum_congestion_rows(small, small_demand, base) == Q(1, 2),
            "three-row minimum congestion differs")
    return defect, optimum


def main() -> None:
    defect, optimum = genuine_history_tests()
    cases = generic_tests()
    print("PASS: independent gcd/factor scans for every n=2..256")
    print("PASS: complete legal-owner graphs agree for every n=2..96")
    print("PASS: n=11 is the first possible positive-owner hidden-cut endpoint")
    print(f"PASS: full n=11 singleton/global shortcuts pass; maximum defect={defect}")
    print(f"PASS: exact minimum congestion={optimum}; feasible optimum allocation checked")
    print(f"PASS: {cases} generic graphs/weights agree across row cuts, trapped-owner cuts,")
    print("      integer max-flow, and independent exhaustive split allocation")
    print("STATUS: finite Hall/greedy-history replay only; no analytic divergence claim")


if __name__ == "__main__":
    main()
