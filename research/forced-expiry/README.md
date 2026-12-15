# Forced-expiry balance: PURE finite theorem, written unbounded-drop consequence

Target: Erdős #460, strict anchored pointwise divergence via the forced
small-offset flip. This does not establish divergence or a bounded
subsequence of forced weight, nor a resolution of #460.

Base main f1f50e81bb4cd59aa74103974ea60395b4770859.
Prior inputs: #101 rough L1 at 483844b6efbcc0f0a47deda8121683344f16d91a,
#95 deep upper reduction and #120 aligned upper transport at
ea55ec3f6c248bf660b7f89e43fd8e699151e7c2. No analytic estimate from these
is imported. This module tracks ALL forced marks, not selected proper
marks, not a greedy-owner assignment and not just the deep upper slice.

## PURE: exact time evolution

Let W(n,D) be the rational reciprocal sum of positive rough offsets
1<=d<=D<n (all prime factors of n-d exceed d; the unit is rough).
The code's arithmetic indicator is proved equivalent to that prime
test. Let T(n)=W(n,floor(sqrt(n-1))); strict_cutoff_iff establishes the
literal d^2<n boundary.

Align a mark m=n-d at n with offset d+1 at n+1. It either remains
rough, was already nonrough, or expires. In the last case d+1 is
the least prime factor of m. In particular the NEW age p=d+1 is
prime and p divides the NEW endpoint n+1. Conversely if p divides
n+1 and no smaller nonunit divides n+1-p, it expires exactly there.

Define E(n) as sum 1/p over p^2<n, p prime, p|n, and least prime
factor of n-p equal to p. This is strictBill n. This is not the
sum of all reciprocal prime divisors: p=5 divides n=15 but its
mark 10 expired at age 2 already.

For any n>=2 the kernel proves
    T(n) <= T(n+1)+E(n+1) <= T(n)+1.
Proof: at aligned cutoff D+1, weight at n+1 plus exact expiry
debit equals the old survivors at shifted reciprocal weights
1/(d+1), plus the new offset 1. Total aging is bounded by the
telescoping sum of 1/d-1/(d+1). The moving cutoff increases by
zero or one, and the boundary loss is absorbed by that telescoping
budget. The exact balance is proved before the sandwich.

Consequently T cannot decrease at prime endpoints. Across a
whole interval the exact certified inequality is
    T(n) <= T(n+h) + sum_{j=1}^h E(n+j).
This is an all-input, rational inequality, not a density claim.

## PURE finite arithmetic burst; written asymptotic consequence

If every prime <=K+1 divides n and (K+1)^2<n, all of them expire
at once. Thus
    T(n)+sum_{p prime, 2<=p<=K+1}1/p <= T(n-1)+1.
The theorem burst_drop constructs such arbitrarily high endpoints
as (K+1)!*((K+1)^2+N+3), proving the inequality with the actual
strict cutoff and the exact prime sum. No CRT or analytic premise
in this finite theorem. At a primorial satisfying p^2<n for each
factor, the expiration bill is exactly its prime harmonic sum.

Written consequence: the classical divergence of prime reciprocal
sums implies arbitrarily large downward jumps T(n-1)-T(n) at
arbitrarily large n. The repo's Oscillation.lean already proves
oddPrimeSum_unbounded using Mathlib not_summable_one_div_on_primes:
https://github.com/Svyable/erdos-460/blob/f1f50e81bb4cd59aa74103974ea60395b4770859/Oscillation.lean
The Init-only theorem unbounded_drop_of_prime_budget explicitly takes
unboundedness of the rational prime sums as a premise. Its transport
is kernel-certified; that classical series theorem and the
real-to-rational interface are NOT rebuilt in this module.

This kills the proposed unrestricted bounded-difference/local-flatness
mechanism for the entire forced sum, not #120's separate upper-slice
statement. Arbitrarily large downward jumps can coexist with divergence.
No bounded subsequence of T is claimed.

## Next flip

Any backwards-local-average proof must pay the actual cumulative
expiry budget at the SAME endpoint. The finite transport above gives
a sufficient pointwise criterion: find a preceding anchor m in an
n-dependent window with T(m) minus its exact forward expiry debit
tending to infinity, uniformly in n. A raw normal-order lower bound
does not supply this. Explore a height-sensitive tail debit after
removing low-age bursts, coupled to lower-band estimates at the same
endpoint. No analytic lower bound proved. The strict forced flip
remains open; so does full #460.

## Replay and labels

PURE: 22 unconditional audited declarations plus one conditional
transport theorem (23 total axiom reports), Lean 4.36.0, no sorry,
only standard axioms. COMPUTATIONAL: independent least-factor /
direct-divisor scans, exact Fraction sums, 140384 checks including
moving cutoff, aligned balance, multi-step transport, actual
T(29)=7/4 and T(30)=1, primorials through P(19), positive/falsifier/
boundary/perturbation tests. The printed decimals are only display.
The finite data do not prove the limiting claim.

    bash research/forced-expiry/replay.sh

No priority, novelty, full Lake build, external submission or merge.
