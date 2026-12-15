# Resonance-corrected product theorem (finite free variant of #460)

For two finite lists of positive integer moduli and nonnegative rational coefficients, let
K_X(d) = sum_(q,c) in X c 1_(q divides d), and analogously K_Y.
Define R(X,Y) = sum_(q,c) in X sum_(r,b) in Y cb/lcm(q,r).
For H >= 0 and a nonnegative decreasing finite weight row w_0,...,w_H,

    sum_(i=0..H-1) w_i K_X(i+1) K_Y(i+1) <= R(X,Y) sum_(i=0..H-1) w_i.

The unweighted prefix has exact defect sum cb*(H mod lcm(q,r))/lcm(q,r).
This is the full finite variant, including overlapping/noncoprime moduli and repeated entries.
No independence of actual CRT residues is asserted. For X=Y=[(2,2)], each factor has
mean one but the product has mean two; the naive product-of-means bound fails at H=2.

Proof: expand each product of divisibility indicators using lcm(q,r)|d iff q|d and r|d.
The signed prefix donor gives the exact nonnegative remainder defect. Apply its finite Abel
summation theorem to the product minus the exact lcm mean.

Donor: research/signed-sieve/Prefix.lean copied byte-for-byte from PR #189 head
dfb01eabcd1783eb37ab8a9df314f7b22e570ea9, same MIT repository. Its six audits passed
in the Prefix stage of run 48986784144, although that full workflow failed in Variance.lean.
The new proof must be replayed at its own head. The dedicated audit checks both files.
Core Lean 4.36.0; no Mathlib import. No parent #460 resolution or mathematical priority claim.
The lcm expansion is elementary; the targeted contribution is the complete finite weighted
noncoprime variant and exact formal certificate, not a claim of new elementary algebra.
