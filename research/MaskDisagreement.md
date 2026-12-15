# Same-endpoint mask-disagreement transfer
**WRITTEN theorem; Lean candidate until exact-head CI.** No apex resolution, priority claim, external submission, or inherited verification.

Base: 845af1dce4134112504e8f0458cb1a33a0131ea5. Source: MaskDisagreement.lean. Strict anchored rule. A translate x=n-a is earlier when x is larger; anchor n is included in masked families with zero weight. The actual adapter uses Finite.Greedy true and removes that zero contribution.

## Proof
Let P be a retained prime mask and Q a larger mask, with genuine descending greedy families B and A respectively. For every p in P, each family contains at most one multiple of p. A retained-prime collision across the two scans can therefore explain only the smaller of its two owner translates, even if the orientation is reversed. Equal labels on opposite orientations would force x=w and z=y in x<y, z<w, a contradiction.

Every A\B row has an earlier retained-prime blocker in B. A B\A row has an earlier Q-prime blocker in A. If that prime was omitted, the row lies in Risk whenever a prime-indexed envelope U(p) contains every actual Q-owner of p. Otherwise its blocker is retained. Define D=B intersect Risk and E=(A\B) union ((B\A)\D). Every row of E has a retained label, and these labels can be chosen injectively. If both masks include every prime <=K, their histories agree through offset K by induction: each conflict prime is at most the offset gap. At a stable edge labelled p the later offset is also at least p. Thus

    W(E) <= sum_{p in R} 1/max(K+1,p),

where R is any finite inventory containing the retained primes. Both orientations share this ONE budget. Since B\D can fail to lie in A only within E, and A\B lies in E,

    W(B)-W(D)-budget <= W(A) <= W(B)+budget.

Every quantity uses the same n. Ordinary upper sets give constant envelopes; prime-specific deadline supports may be narrower. Risk is monotone under pointwise envelope inclusion. When P is exactly the primes <=K, budget <= pi(K)/(K+1). The standard prime-density limit makes this error o(1) for K growing; that analytic input is written, not formally imported here.

## Falsifiers and regression
At n=20, K=3, the full scan gains offset 11 (prime 3 moves from masked offset 5). Inclusion of greedy sets is false. At n=114, K=17, omitted prime 19 rejects masked offset 19 (95=5*19); retained prime 5 permits full offset 29 (85=5*17); retained prime 17 rejects masked offset 97 (translate 17). Offset 97 has no omitted prime factor. The first such indirect loss in the cutoff-mask replay occurs at this pair. This falsifies the direct-loss-only correction, not the full problem.

The exact integer checker, using lcm-scaled reciprocal weights, passed 100215 comparisons in each of normal and optimized Python on n=2..256. Independent gcd histories agree with prime-factor histories. Test inventory includes empty and full masks, exact and enlarged indexed envelopes, arbitrary nested masks, both signs and their combined budget. SHA-256 of locally executed checker: 3b5e2b8839a55cf6ceaaf95deb2a4d560a1446f5273c7f7ff8a5f5ebfc7f436f.

## Bridge ledger and exact wall
- Finite bridge: genuine masked rules exist. The full mask is derived from the repository's actual anchored finite Greedy; anchor weight is removed exactly.
- Candidate theorem: joint discrepancy mass; indexed Risk; monotonicity; weighted sandwich; scalar cutoff adapter.
- Prior work: #119 supplies causal-peeling upper sets; #158 supplies prime-specific deadline supports. This module consumes their *kind* of certified output through OwnerEnvelope; neither branch is imported and no proof status is transferred. Concrete adapters from their exact predicates to the envelope remain to be built and verified. The older #140 backward-exclusion result has passing CI but is not required here.
- Missing analytic supply: for every C, eventually at every n construct K and a certified U with W(B\D)-pi(K)/(K+1)>C; or find explicit n_j tending to infinity with W(B)+pi(K)/(K+1) bounded. The lower bound with a coarse U may collapse to rough-only mass plus a bounded small-prime contribution; this is a real limitation, not a divergence proof. The unmasked problem is unresolved. The upper bound is sufficient but may be too loose. A future stronger analysis must exploit actual envelope refinement or another source of retained mass.
- Search-negative within inspected PR titles/bodies for a combined mask-transfer injection; no literature-wide novelty claim.

## Reproduction
    lake build Finite
    lake env lean research/MaskDisagreement.lean
    python3 research/mask_disagreement_replay.py
    python3 -O research/mask_disagreement_replay.py

Pinned Lean 4.36.0. CI checks exact head, 19 named axiom reports, no proof escapes in the new source, and the two replay modes. The local environment did not have Lean; do not promote until a real successful exact-head audit.
