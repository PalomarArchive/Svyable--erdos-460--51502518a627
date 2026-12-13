# Two-sided prime comparison below the square root

[PrimeTail.lean](PrimeTail.lean) uses the anchored greedy scan S at a single
endpoint n. Define r = ⌊√n⌋ and P = π(r). For any set E of offsets with
1 ≤ X ≤ d < n, write G(E) for the reciprocal weight selected in E and
Q(E) for the sum of 1/d over d in E with n−d prime or equal to 1.
The unit is always selected. The qualifier "prime" applies to the mark n−d.

## Uniform finite estimates

The theorem `prime_sandwich` gives

    Q(E) − 4P/n ≤ G(E) ≤ Q(E) + P/X.

This holds for arbitrary E, including sets chosen after seeing the scan.
The estimates have different denominators for a reason.

* Every selected composite mark uses a distinct least prime factor at
  most r. This counts the anchor too if n is composite. Thus there are
  at most P extra selections, each costing at most 1/X on E.
* A missing prime p must divide an earlier selected mark, possibly n
  itself. That mark is composite and at least 2p, so the missing term
  weighs at most 2/n. There are at most P missing primes through r.
  Above r, two distinct missing primes cannot use the same selected mark
  because their product exceeds n. Thus at most P more are missing.

The second estimate uses the order of the actual greedy decisions. The
first only needs pairwise coprimality. Neither argument averages n.

## Explicit approximation

For k·2^k ≤ r, the primes below 2^k number at most 2^k. The others
have product at most the primorial through r, bounded by 4^r.
Hence kπ(r) ≤ 3r. Put k = L², where L is a positive integer.

For L²·2^(L²) ≤ r and 1 ≤ X ≤ n/4 with LX ≥ r, `subroot_transfer`
gives |G(E) − Q(E)| ≤ 3/L. In particular `truncate_at_subroot` gives

    |greedyCost(n) − greedyCost(X) − Q([X,n))| ≤ 3/L.

Here greedyCost(X) keeps the same endpoint n and sums only offsets
strictly below X. For any growing L satisfying the threshold, the
error vanishes. The explicit prime sum still requires an estimate.

## Same endpoints as the compatible exchanges

The theorem `two_sided_exchange` chooses X = ⌊r/L⌋ + 1 and combines this
tail estimate with [the prefix bound](PolylogExchange.md) and an
arbitrarily profitable exchange inside any prescribed divergent window.
For every fixed a the contribution through ⌊log₈ n⌋^a is at most a+2.
For such endpoints and a fixed a, the remaining terms to study are
the middle greedy offsets and the explicit prime sum. This does not
decide pointwise divergence, and the prefix bound is special to the
constructed endpoints. The tail comparison itself holds universally
under its displayed size conditions.

The earlier [prime-window note](PrimeWindowTransfer.md) studies rough
sums in dyadic mean square. The finite inequalities here use neither
that analytic estimate nor an assumption about prime distribution.

Run `lake env bash research/check-rejected-loss.sh` with the pinned
Mathlib cache. The independent gcd replay tests 514 endpoints,
including both sides of the L = 2 threshold.
