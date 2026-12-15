# Same-endpoint amplification by maximum owner height

Extends the simultaneous cuts in #264, not a proof of full Erdős #460.
The construction is inspired by the local/global amplification architecture,
without importing any RH/GRH claim or tensor theorem.

Fix an actual greedy endpoint n, one joint family U, its owner prices c(a),
and a subgroup A of actual owners. For each owner choose an arbitrary
nonnegative integer tag height f(a) (no common scale restriction).
At level i consider A_i = {a in A : i < f(a)}. The existing simultaneous
cut gives c(A_i) <= W(N_U(A_i)). Sum over every level and interchange
the two finite sums. A rejected row d is touched at precisely the levels
i < max{f(a) : a in A, a is an actual earlier owner of d}; an empty
maximum is zero. Therefore the exact amplified inequality is

    sum_{a in A} f(a)c(a)
       <= sum_{d in U} max_{a in A, a owns d} f(a)/d.

The left is a multiplicity charge. The right pays for a row once per
level regardless of overlap. A separate endpoint permits any dominating
row capacity K(d) with f(a)<=K(d) on every incidence. There is no rounding
of weights or counting of owners from different endpoints.

With f(a)=a, the actual maximal owner offset replaces the bound d-1 in
#264. This is strictly stronger than the old weighted Hall inequality:
at n=17209, on the twelve-row family from #264, all three nonempty old
weighted Hall group tests pass, and both singleton maximum-height tests
pass, but the two-owner maximum-height test fails. At n=234 on the entire
late family all seven old group tests pass, while the new test fails for
{17,25} and {17,19,25}. These are exact rational checks on actual greedy
histories, not a claim the graph is a valid joint optimum.

The Lean endpoints layer_potential, amplified_cut, row_layers,
exact_amplification, actual_owner_height and owner_height_cap are
unconditional finite theorems, using the parent's exact definitions.
Local Lean 4.36.0 replay exit 0 with warnings fatal and only standard
axiom reports (Core prints choice for Classical.choice). Independent
leanchecker replay of the added module passed.

The next analytic task is to find a tag function whose left side is
uniformly larger than an arithmetic/geometric upper bound for the right
side on every putative bounded-cost large endpoint. The family U must
be large enough by the existing escape equivalence. Merely allowing
arbitrary potentials is not by itself a divergence theorem: the layer
inequality is a consequence of the full inside cuts, and choosing
indicator potentials recovers them. No novelty, full resolution or
registry status is claimed.

