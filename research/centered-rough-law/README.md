# Finite rough-correlation certification

This package isolates the finite arithmetic part of the centered rough-sieve
argument in Erdős #460 / #1210. It is not a resolution of either main
conjecture, and it claims no new mathematical priority for the prefix/Abel
mechanism. The same written mechanism already occurs in this repository's
research/FullVarianceLogShells.md, research/ShortIntervalsAndProperTail.md,
and research/RoughCenteredFluctuations.md. Eric Li's
[arXiv:2606.17955v1](https://arxiv.org/abs/2606.17955v1), Lemma 4.6,
is an external source for the divisor expansion.

## Exact declarations

For a finite set Q of distinct primes put

C_Q(h) = product over p in Q of
  [p/(p-1) if p divides h; 1-1/(p-1)^2 otherwise].

Let m_T be the product of primes in T, and
A_T = product_{p in T} p/(p-1)^2
      times product_{p in Q minus T} (1-1/(p-1)^2).

DivisorPrefix.lean proves the expansion, A_T >= 0, total mass
sum_T A_T/m_T = 1, and the exact defect

H - sum_{h=1}^H C_Q(h) = sum_{T subset Q} A_T (H mod m_T)/m_T.

Consequently every positive-gap prefix has sum at most H; a common
multiple of the primes gives equality. The empty prime family, empty
prefix, and p=2 are included.

WeightedCovariance.lean transports this sign through nonnegative
nonincreasing weights. The final theorem prime_offDiagonal_nonpos has
arbitrary prime sets in each row; it assumes no covariance-sign lemma.
Its hypotheses are primality of the row factors, nonnegative row weights,
and nonnegative nonincreasing column weights.

Residues.lean defines the actual finite product residue space and exclusion
events. It proves exact marginal and joint probabilities, with the joint
kernel using Q filtered by p <= a for a <= b. It also proves monotonicity
and nonnegativity of the density.

## Certification contract

Lean 4.36.0 and mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842
are pinned. Run, from this directory:

    lake exe cache get
    lake build
    lake env lean Audit.lean > axioms.log
    python3 audit_axioms.py axioms.log
    python3 check.py
    python3 -O check.py

The scoped GitHub workflow runs these on the pushed SHA. Source presence
alone is not certification. Inspect the run conclusion and named
declaration audit. The audit fails if any expected declaration is missing,
if sorryAx appears, or if an axiom outside propext, Classical.choice,
Quot.sound occurs. The independent replay uses exact rational arithmetic;
its tests remain active under python -O.

## Falsifiers

The sparse offsets {2,4}, with reciprocal weights, have variance 17/144,
whereas their diagonal contribution is 11/144. Thus arbitrary sparse
weight families cannot inherit the contiguous-tail bound.

For Q={2}, C_Q(2)-1=1, so individual covariances can be positive.
Including h=0 in the positive-gap prefix is invalid. Negative weights or
weights increasing from 0 to 1 also reverse the weighted sign.
Overlapping nonprime factors Q={2,4} give sum through H=4 equal to 40/9,
so the prime/coprime hypothesis matters.

## Remaining walls

The finite second-moment assembly for the whole random sum, its explicit
reciprocal tail estimate, the analytic translated-interval sieve transfer,
and the limiting-law argument are not certified merely by these files.
Most importantly, typical-endpoint concentration does not prove the
pointwise weighted owner-cover obstruction needed for the original #460.

The broader notes should be read with these audit corrections:
the D^(1/4) high-tail upper sieve is Li Lemma 2.3 (not 2.2);
the fixed-large-s estimate comes from Lemma 4.3 / Appendix A.1;
and the additive normalized error can be bounded by
O(N^(-1/2) log N). The existing L2 tail argument supports a written W2
transfer, but that transfer is not part of this Lean package.

All new code is original formalization under the repository's MIT license.
Mathlib retains its own license. No submission to Palomar is made.
