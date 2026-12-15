# PURE: forced-residue descent and an unbounded anchor sink

Target: Erdős 460, strict anchored pointwise divergence. This is a
certified obstruction to one forced-offset proof mechanism, NOT a
proof or falsification of the forced-divergence flip or of #460.
Base 4adf6820ddf3083584cd6299e9d1063e7a0556b9.
Read PR #101 at 483844b6efbcc0f0a47deda8121683344f16d91a and #95
at 01562f192be3827fefe0bb5c4ba46e06945653c9. Neither analytic
estimate is imported. No priority or Palomar submission claim.

## Definition first

For 0<d<n, Forced(n,d) means no nonunit divisor of n-d is at most d.
Lean proves this is equivalent to the prime-based rough condition,
and also to coprimality with EVERY earlier mark n-a (0<=a<d),
not just with earlier selected marks. The unit convention is included.

If d is not forced, let p be the least nonunit divisor of n-d
at most d. This p is prime, unique, and the deterministic step
d -> d mod p more than halves d. Every strict offset has a unique
terminal r, either the anchor 0 or a positive forced offset.
No greedy owner or probabilistic independence is assumed.

## Falsifier: the anchor can absorb unbounded weight

For k>=1 let d_i=6i+5 (0<=i<k), P_k=product of the d_i, and
n_k=1+P_k^2. All d_i are distinct, d_i^2<n_k, and coprime to n_k
because d_i divides P_k. Since P_k=1 or 5 mod 6, n_k=2 mod 6.
Hence each d_i has least blocker 3, and descends first to 2.
Offset 2 has least blocker 2 and descends to 0. In particular even
anchor-eligible offsets can terminate at the anchor.

The block i=L,...,2L-1 contributes at least 1/12 to the reciprocal
mass, since all L denominators are <=12L. The exact rational theorem
dyadic_mass gives mass(2^k)>=k/12. For every N,C in Nat, the theorem
unbounded_sink_at_large_endpoint produces one explicit endpoint
n>=N with distinct strict, anchor-eligible, nonforced offsets
of total reciprocal weight >=C, all terminating at the unique
anchor. CRT, Dirichlet, and asymptotic sieve results are unnecessary.
Both the quantified construction and reciprocal lower bound are PURE.

## Scope / exact wall

The construction proves an unbounded mass of NONFORCED anchor-sink
offsets. It does NOT bound the remaining forced offsets at these
endpoints. In particular, no assertion that T(n_k) is bounded is
made. It falsifies only the proposed mechanism that anchor eligibility
ensures a positive forced terminal, or makes the anchor-sink harmonic
mass uniformly bounded. It does not revive excess or capped shares,
nor substitute a density statement for a pointwise result.
The endpoint is enormous compared with the largest exhibited demand;
no control of the entire strict band follows.

Next flip remains:
for every C there exists N such that every n>=N has
sum_{0<d, d^2<n, Forced(n,d)} 1/d >= C;
or construct an unbounded sequence on which that entire sum is
uniformly bounded. A different possible attack must use arithmetic
height or a genuine simultaneous lower sieve for the full band;
the canonical descent alone cannot allocate all eligible mass
to positive forced terminals.

## Tests and replay

Core Lean 4.36.0. Positive: forced offset 1, exact residue chain,
explicit strict anchor-sink family. Falsifier/perturbation: n=32
and n=34, same eligible offset d=5, strict in both, anchor sink
versus forced. Boundary: zero and d=n not forced; zero is terminal.
All 20 audited declarations use only the standard axioms or none.

    bash research/forced-residue-descent/check.sh

No full Lake build, independent novelty audit, or external submission.
