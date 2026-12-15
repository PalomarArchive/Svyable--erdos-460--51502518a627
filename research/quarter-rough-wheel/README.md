# Quarter-rough wheel exclusion

PURE finite exact theorem for the strict anchored ledger. Independent
extension of the half-rough plan in PR #104, without importing its proof
or assuming its analytic estimates. For even n, 0<d<n, gcd(n-d,n)=1,
and every prime p dividing n-d satisfying d<4p, rejection occurs iff
some such p is acquired at d-2p>0. Any earlier owner is positive and
odd; the positive gap is an even multiple of the odd p, smaller than
4p, hence exactly 2p.

Consequently the candidate is forced when every possible predecessor
d-2p is excluded by the anchor. For 6|n it is sufficient that
d=2p modulo 3 for all p with 2p<d. The Lean fixture n=18,d=13 proves
a strict improvement over half-roughness, because p=5 divides the
mark, 2p<=d, but d-2p=3 is not anchor eligible.

Computational controls: n=10,d=7,p=3 rejected from owner 1;
n=16,d=13,p=3 rejected from owner 1 by FOUR strides, showing why
the quarter cutoff cannot be replaced by a sixth cutoff in the
two-stride equivalence. Exact even endpoint replay n=4..1000:
37,100 quarter candidates (including units), 1,129 rejected,
31,721 wheel-forced, 2,414 wheel-forced outside half-roughness,
2,293 of these also pass the mod-3 criterion at anchors divisible
by six. No asymptotic inference.

Residual wall: prove a pointwise divergent reciprocal sum of forced
wheel-filtered candidates, or show that the complement has sufficiently
many distinct early owners. This result eliminates multiplicity for
the newly forced subset only; it does not assert uniform supply,
a uniform constant improvement, or full Erdős 460. Prior-art/novelty
not established, no external submission.

Replay: bash research/quarter-rough-wheel/check.sh
