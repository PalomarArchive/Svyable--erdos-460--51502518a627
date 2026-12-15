# Exact future support (PURE finite bridge)

Target: strict anchored Erdős 460, not unrestricted prime insertion or
a density statement. Source: https://www.erdosproblems.com/460 .
Prior rough/average literature: https://www.ulam.ai/research/erdos-460-v2.pdf
and https://arxiv.org/abs/2606.17955 (related extremal problem).
No mathematical priority claim; no proof of divergence.

Pyramid: ReuseCapacity (e5b2c0e), CofactorDepletion (e71c7c9).
Bridge: FutureSupport. The elementary primality predicate and proof of
prime_factor follow the repository's AcquisitionFixedPoint approach,
not an imported certification of that other branch. This file proves
the bridge against its own imported Greedy definition.

For a rejected offset d, put R_d = n times the earlier selected marks,
and L_d = the maximal divisor of n-d coprime to R_d. Then for a prime p,
p divides L_d iff p divides n-d and a genuine selected owner t exists
with d<t<=n-p and p divides n-t. The deadline is unconditional.
If q is any earlier selected blocker, removing q from n-d before
depletion yields exactly L_d. Therefore two blocker columns incident
to one hit cannot claim independent residual capacity there.
For a positive selected blocker the residual is 1 iff no future-owned
prime occurs at that hit. No chosen witness or unique-blocker assumption.

Controls: n=12 offsets 2 and 3 are both rejected but have residuals 5
and 1 respectively, in every genuine scan. This is a positive and
falsifying perturbation pair for the hypothesis that all rejected hits
have live future support. Exact unit, zero, neutral-reserve, repeated
factor and reserve-extension controls also replay in Lean. No
statistical heuristic is asserted or tested.

Next flip: exploit the owner-free residual support across *distinct*
rejected hits to bound reciprocal mass of distinct future owners.
The same prime may occur at multiple hits; neither the support bridge
nor the product bound proves the required asymptotic excess estimate.
Clone the plan, not its proof status.

Replay: bash research/reuse-capacity/check-future.sh
Lean 4.36.0, three modules, 40 audited declarations.
