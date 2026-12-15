# Middle-band global reuse capacity

**Certified finite theorem, not a solution of the middle band.** Follows PR #54's exact counterexample to summing local blocker injectivity across different delayed primes.

For an even primorial anchor n=P(Y), fix a prime q>Y actually owned at positive odd offset b. Every later odd hit d≤D<n of q lies in a positive integer slot k with

    d = b + 2qk,    1 ≤ k ≤ K = floor((D-b)/(2q)).

Write m=(n-b)/q. The mark at slot k has exact cofactor (n-d)/q=m-2k. If P_k is a list of distinct delayed primes at this hit, all coprime to q and ≥s, then

    product(P_k) divides m-2k,
    s^|P_k| ≤ m-2k.

Therefore, with all slots included (empty lists allowed),

    s^(sum_k |P_k|) ≤ product_{k=1..K} (m-2k).

For s>1 and any R with m<s^(R+1), the total incidence count satisfies

    sum_k |P_k| ≤ K R.

This accounts for repeated use of q across different delayed primes and different rejected offsets. The same p may appear in different rows: the theorem counts incidences, not distinct primes. No assignment of a unique blocker is assumed. Taking subsets of each row yields the same bound at any prime threshold s, and hence a scale-dependent count cap. The Lean theorem is parameterized by pairwise coprimality and divisibility rather than requiring Mathlib primality. Actual greedy transport uses the earlier-owner pairwise coprimality and anchor eligibility from the repository's Finite definition; that integration is not a new kernel theorem here.

At Y=19, q=59, b=31, m=164401: forced reuse at offsets 149 and 1093 occupies slots 1 and 9 with delayed primes 79 and 89. The quotient calculation is certified by decide. Independent exact scans replay every actual blocker, not merely the least blocker, at all prime levels 3 through 19 and multiple prime thresholds.

**Remaining wall:** the height bound depends on K and R, and alone can be far too large to yield the o(log Y) weighted excess estimate in Middle.md. It neither proves primorial middle divergence nor bounds a subsequence. A global weighted tradeoff across *different* owner primes and acquisition scales is still needed. No sieve, probabilistic model, or Palomar claim has been imported.

Reproduce: `bash research/check-middle-capacity.sh` with Lean 4.36.0, no Mathlib required. Audit checks exact names and transitive axioms; both normal and optimized Python replays are fail-closed.

## Second attack: spend offset distance, not mark height

The previous bound charges prime factors against the magnitude of n-d, which is far too generous deep in the middle. Keep their actual *later* acquired owner a, rather than collapsing all delayed primes into a common row. For a rejected odd offset d and odd selected a>d, every p in the list P(d,a) divides both n-d and n-a. Distinct pairwise-coprime odd factors therefore satisfy

    product(P(d,a)) divides (a-d)/2.

If q is a blocker acquired at odd offset b<d, then d-b is a positive multiple of 2q. Thus the exact two-hop budget is

    2(q + product(P(d,a))) <= a-b.

For factors at least s this yields 2(q+s^r)<=a-b, r=|P(d,a)|. It rules out two same-edge factors >=s whenever a-b<2(q+s^2), regardless of n. The inequality is sharp as an arithmetic statement: n=122,b=3,d=17,a=47,q=7,P=[3,5], with coprime endpoint marks and anchor eligibility. This is not asserted to be a greedy trace.

For a fixed owner pair b,a and blocker q, aggregate all slots k with b+2qk<a. The product of half-gaps replaces the earlier cofactor product:

    s^(sum_k |P_k|) <= product_k ((a-b-2qk)/2).

Every nonempty row has k <= floor((a-b-2s)/(2q)). Independently a fixed delayed prime p divides m-2k at its incidences, so its distinct slots are spaced by multiples of p and their number through K is <= floor((K-1)/p)+1. In particular p>=K implies at most one. These are row and column capacities of the same incidence matrix; they do not assert injectivity between different primes or owner pairs.

All new statements compile on Lean 4.36.0 with no nonstandard axioms. Exact replay groups actual greedy incidences by owner pairs and verifies both row and column bounds at three thresholds. Remaining obligation: sum the coupled capacities in reciprocal weight over all owner pairs without losing the log scale. The individual row/column caps do not establish the required asymptotic saving, and the actual-greedy transport is still checked computationally rather than proved as an integration theorem in Lean. No claim of full divergence or submission.
