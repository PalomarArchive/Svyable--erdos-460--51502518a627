# A frozen chronological star lies inside the late family

Borrowing the distinction between prime slots and agent capacity from [Tripodo's Erdős #708 construction](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/tree/4d3cbb35f8f42a0c0bc2720d5f7fafd251a838aa) does not give a uniform owner budget in #460.

Let D≥3 and n>D+1, with every prime at most D dividing n−1. In the actual anchored greedy scan every offset 3≤d≤D has exactly one earlier blocking **owner**, namely offset 1. Further, for p≤D the prime p divides n−d exactly when p divides d−1. Both assertions are proved in Lean in ParityFrozenPrimorial.lean. Do not extend the unique-owner assertion to d=D+1 for arbitrary D: D=16, n=2^17·16#+1 is a boundary counterexample.

For prime p<D take d=p+1. The unique shared prime is p, so these rows admit a perfect assignment to distinct prime slots, while all assigned slots belong to the **same** actual selected owner. This also works inside the full late family of PR #264: gcd(n,n−d)=1 because d≤D and every prime ≤D divides n−1; the prime factors of n−d are p and possible primes >D, so d≤q³ for each such factor q. Set n=2^(D+1)·D#+1 to make p<4 floor(log₂ n), as required of the sole owner 1.

The reciprocal mass Σ_{p<D} 1/(p+1) is unbounded by Euler's reciprocal-prime theorem. Thus no fixed reciprocal capacity C/1 at offset 1 can absorb this family. Also, the #264 price of owner 1 is ≤2B by its total toll bound. For each fixed B and sufficiently large D, every maximizer of W(U)−c(O(U)) in the unrestricted late family must contain the entire displayed prime subfamily: adding all of it pays for the owner if absent, after which any missing row is strictly profitable. The divergence and optimization consequences are written, not formalized here; no bounded full greedy subsequence or solution follows.

**Next flip:** control late rows outside the frozen prefix on the same endpoints, or define a prime-slot price that charges the frozen star without relabeling absorbed mass as escape.
