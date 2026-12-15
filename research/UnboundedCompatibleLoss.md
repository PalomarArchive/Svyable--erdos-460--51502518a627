# Compatible replacement has unbounded additive gain

Write G for the positive offsets selected by the anchored scan at n and
W(A) for the sum of 1/a over A. A packing has positive offsets below n
whose translates n−a are coprime to n and pairwise coprime.

In [UnboundedCompatibleLoss.lean](UnboundedCompatibleLoss.lean),
`Erdos460.Packed.Exchange.genuine_exchange` proves that for every positive
blocker b, cutoff K, positive integer L and rational C there is an n > K
where every actual greedy scan admits a packing T with

* b selected and each inserted offset in F rejected uniquely by b among earlier selections,
* T = (G ∖ ({b} ∪ R)) ∪ F, where each extra removal in R exceeds K and W(R) ≤ 1/L,
* W(T) − W(G) = W(F) − 1/b − W(R) > C.

The same T has short column load above 1/b + C at b.
Closedness forces this missing selected blocker to remain open.
Testing the cap on the singleton packing {b} forces E > C.
Thus `no_uniform_cap` rules out one constant for all n ≥ 2 and all packings,
even if the closed set is chosen separately for each packing.
By the comparison theorem, starting with a gap above C + A + 1 forces
the same obstruction for every packing within fixed additive slack A of
optimal at that n (`near_optimal_obstruction`).

## Why later selections cost so little

Choose a finite collection of primes p > b and set F = {b + b! p}.
Divergence of the sum of prime reciprocals makes W(F) arbitrarily large.
Only now choose D divisible by b!, above b and at least K, max F and
8^(|F| L). Set n = b + (D+1) times the product of primes in (b,D].

Every prime dividing n−b exceeds b, so no earlier offset can block b.
For d = b + b! p, the only prime at most D dividing n−d is p.
This follows by reducing modulo the primes up to b and then those in
(b,D]. Hence the targets are compatible. Any earlier selection hitting
d would use p, which is already used by b.

Each other displaced greedy translate must share a prime above D with a
target, putting its offset above D. These primes are distinct by greedy
coprimality. Their product divides the product of n−d over F, bounded
by 8^(D |F|) via the primorial estimate. Since D ≥ 8^(|F| L) and F is
nonempty, |R| L ≤ D. Summing reciprocals gives W(R) ≤ 1/L.
The previous dyadic truncation bound discards at most one unit of W(F)
when counting short claims.

## Replay

After fetching the pinned Mathlib cache run
`lake env bash research/check-rejected-loss.sh`.
An independent full scan at n = 948 removes 13, 865, 895 and 911 and
inserts 23, 35 and 47. The net gain is 180829740619/13875690418135.
The Python checks are separate from the Lean proofs.

This leaves Erdős 460 open. The construction gives no upper bound on
W(G) along these endpoints and makes no claim about individually clipped losses.
