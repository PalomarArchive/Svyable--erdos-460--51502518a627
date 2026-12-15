# A large compatible exchange inside an arbitrarily slow window

Write G(n,x) for the reciprocal sum of the actual positive greedy offsets
through x, including x when selected. Let h(n) be the integer base-eight
logarithm. For **any** natural-valued f tending to infinity, positive L,
rational C and cutoff K, [slow_exchange](PolylogExchange.lean) gives n > K
with both properties at that same endpoint.

1. For every natural a simultaneously, G(n,h(n)^a) ≤ a + 2.
2. A mutually compatible batch F of weight above C lies entirely at offsets
   at most f(n). The greedy scan rejected each of them uniquely because of
   offset 1. Replacing 1 and further selections above K costing at most 1/L
   by F improves the **full** greedy weight by more than C.

In particular, for prescribed natural A and M, `prefix_separation` makes
the batch alone outweigh M times G(n,h(n)^A) and the full gain exceed M.
Taking f(n) = h(n) and A ≥ 1 places the batch inside the compared prefix.
The condition on f does not require monotonicity.

## Counting argument

At the endpoints of [the exchange construction](UnboundedCompatibleLoss.md)
with b = 1, every prime through D divides n−1. For every selected d > 1,
coprimality with n−1 forces d−1 to be coprime to every k from 1 to D.
Consequently all products k(d−1) are distinct. In an equality
k(d−1) = j(e−1), cancellation gives k dividing j and j dividing k.

Write H for harmonic numbers. When d ≤ D^a the products lie in [1,D^(a+1)].
Summing reciprocals and grouping consecutive blocks of length D gives

    H(D) Σ 1/(d−1) ≤ H(D^(a+1)) ≤ (a+1) H(D).

Offset 1 contributes one and 1/d ≤ 1/(d−1) for all other terms.
The endpoint bound n−1 ≤ 8^D gives h(n) ≤ D. To put F below f(n),
choose F first, then take D beyond the threshold after which f always
dominates its largest offset. Increasing D preserves the bound on the
cost of all additional removals.

This rules out proving pointwise divergence from any fixed polylogarithmic
prefix alone. For these endpoints the remaining question is the greedy
weight beyond that prefix. No bound on the entire greedy sum follows here.

Run `lake env bash research/check-rejected-loss.sh` after fetching the pinned
Mathlib cache. The independent Python test checks product distinctness and
the exact reciprocal identity for four finite cutoffs.
