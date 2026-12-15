# Simultaneous cuts for late blockers in Erdős #460

Fix an actual anchored scan at n ≥ 2. Write G for the selected positive reciprocal sum and W for reciprocal mass. R consists of offsets 0 < d < n with gcd(n,n−d) = 1 and d ≤ p³ for every prime p dividing n−d. In R take the rejected rows with at least one blocker and with p < 4a⌊log₂ n⌋ for **every** earlier positive selected offset a and shared prime p. Call this family T. One may first restrict T to any region of interest.

For a fixed natural B, charge a selected positive owner a the price

    c(a) = B (1/a + Σ_{prime q | n−a} toll(q)).

The dyadic tolls and pairwise coprimality give total price at most B(G+1). Write O(V) for all earlier positive owners of rows V, and N_U(A) for rows in U touched by at least one owner in A.

## Two cuts at the same endpoint

LateCuts.lean maximizes W(U) − c(O(U)) over U ⊆ T. Here c on sets means the sum of prices. Removing N_U(A) saves at least c(A) for every A ⊆ O(U). Adding V ⊆ T ∖ U costs exactly the price of its new owners. Hence simultaneous inequalities hold for the same U.

- c(A) ≤ W(N_U(A)).
- W(V) ≤ c(O(V) ∖ O(U)).

LateHall.lean applies the first inequality to A restricted to a > i and sums over i. Each a appears a times. A row d can appear only for i < d−1, regardless of the number of blockers. Thus for N = N_U(A),

    B |A| + W(N) ≤ Σ_{a in A} a c(a) + W(N) ≤ |N|.

Every nonempty group therefore touches strictly more than B times as many distinct rows. The proof needs no common scale.

## Why singletons fail

LateExample.lean certifies the scan at n = 17209 through offset 130. On the following twelve rough, exclusively late rows below √n the two owners each pass the first inequality individually at B = 1.

| Owner | Rows touched in this subfamily |
| --- | --- |
| 14 | 24, 44, 54, 74, 84, 104 |
| 38 | 60, 66, 80, 104, 108, 122, 126 |

Both count 104. The union falls short of their combined price by 22736579/3139721728. This disproves the singleton criterion on a candidate subfamily. It gives no bounded sequence of endpoints.

## Remaining problem

For unrestricted T, every U satisfying both cuts and U ⊆ T obeys

    G − 1 ≤ W(R ∖ U) ≤ (B+2)G + B.

For any fixed B, divergence is equivalent to the following statement. For every natural C, for all sufficiently large n and every greedy history there exists such a U with W(R ∖ U) ≥ C. The missing step is to force that escape uniformly, or exhibit unbounded endpoints with bounded G. Large neighbor counts alone can still be supported by many distant rows.

Run `bash research/check-scale-reuse.sh` for Lean, axiom reports, kernel replay and independent finite checks.
