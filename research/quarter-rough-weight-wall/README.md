# Weighted quarter-rough single-owner wall

Base main f1f50e81bb4cd59aa74103974ea60395b4770859.
This is a counterexample to a transfer inequality, NOT a counterexample
to Erdős 460. It uses the actual anchored greedy definition imported from
AcquisitionFixedPoint.lean.

For D and N choose Q = product of 1,3,...,2D-1 and
n = 1+Q*(2*(D^2+D+N)+1). Then n is even, n>D^2, n>=N,
and all odd primes <=D divide n-1.
For 1<=d<=D the selected offsets are exactly 1 and 1+2^k (k>=1).
Even offsets collide with anchor 0; odd offsets with an odd divisor
of d-1 collide with owner 1. A shifted power of two has no collision,
since a common prime would divide a nonzero offset gap <=D, and
every odd prime <=D dividing n-d would divide 2^k.

For each prime 3<=p<=(D-1)/2, d=1+2p is anchor-eligible and
quarter-rough: its only prime divisor of n-d at most D is p,
and d<4p. It is rejected by the actual selected owner 1.
The distinct rows have reciprocal weight at least one third the
reciprocal prime sum up to (D-1)/2. That sum diverges by Mathlib's
not_summable_one_div_on_primes. The whole selected prefix costs <=2.

Thus, for every real C and natural N there are n>=N and D^2<n with
selected prefix weight <=2 and owner-1 rejected quarter-rough weight >C.
No absolute multiplier from quarter-rough rejected mass to selected
prefix mass can hold on all endpoints and all cutoffs. The example
uses an even anchor with a wheel at n-1, not an exact primorial n.

Relation to #113: unlike multiplicity at one rejected offset, this
certifies unbounded *reciprocal weight of distinct rejected rows*.
Relation to #122: the wheel at n is not the wheel at n-1; a bound
that requires the exact primorial anchor is not refuted here.
The prime-tail proof is adapted from the endpoint argument in #123.

Certification: actual imported parent compiled under local Lean
4.35.0-rc2 with Mathlib; 13 named reports, warnings as errors, exit 0,
only standard axioms. Exact pinned 4.36.0 CI remains to be checked.
Independent gcd and rational replay: check.py.
No full Lake build, registry submission, priority or novelty claim.

Remaining gate: the counterexample's D is tiny relative to the CRT
height n. It does not bound any full fixed-power prefix, nor does it
exclude a uniform estimate with a genuine height-sensitive term or an
estimate along exact primorials. A successful transfer must keep that
scale dependence or use a stronger first-hit minorant.
