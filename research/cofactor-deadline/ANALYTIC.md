# Analytic frontier — written reductions and open gates

This note is separate from the certified finite Lean core. Nothing
below asserts a resolution or a new analytic estimate.

For a given endpoint n, take the initial candidate envelope U0 of
all positive anchor-coprime rows. Define U1 by removing every
occurrence after a clean-except deadline of one of its prime factors.
Let H1(n) be the reciprocal mass of rows d with d^2<n having no
earlier possible conflict in U1. The finite Lean theorem
one_round_deadline_implies_full proves that the following suffices:

    for every C there exists N such that every n>=N has H1(n)>=C.

This is the named OneRoundDeadlineDivergence proposition. No density
or primorial restriction is present. A failure of this sufficient
criterion would not in itself refute the full conjecture. Increasing
the number of rounds to the full prefix length is not an analytic
simplification; the useful gate is fixed shallow depth or another
explicitly controlled depth.

## Positive direction, working backwards from a bounded endpoint

If S(n)<=C, then every finite family of forced lower rows has mass
<=C. In particular T(n), H1(n), and the lower plus deep-rough term
at that n are simultaneously <=C. Every clean-except deadline
requires acquisition of its distinguished prime by that deadline.
For any distinct primes p not dividing n with certified deadlines
D_p>0, group them by the actual positive owner a=tau(p). Since
D_p>=a and the product of distinct owner primes divides n-a,

    sum_p log(p)/D_p <= sum_a log(n-a)/a <= C log n.

This is an elementary written necessary inequality (the logarithmic
budget is also discussed in SemiprimeDeadlines.md). It is not enough:
the usual log-weighted prime mass across power scales is only order
log n. Counting a label again for a later deadline would be invalid.
The new information is the exclusion of all later rows containing
these primes, which can uncover entirely different forced rows.
The missing estimate must exploit that feedback, or demonstrate
an abundance of shallow clean-except certificates on the same
endpoint. No such uniform pointwise estimate has been derived.

## Negative direction

The certified factorial construction kills every fixed prefix
except offset 1, with explicit endpoints. It does not control the
remaining offsets, whose range grows with the endpoint.
One would need explicit n_k>=k and a single finite C with the full
S(n_k)<=C. We have no such construction. Bounding T, H1, a primorial
middle segment, or separate lower/deep terms on unrelated sequences
does not imply a bounded full S.

## Finite diagnostic, not asymptotic evidence

At exact primorial P(19), the ordinary second lower round certifies
324 middle offsets, the deadline round 326, actual greedy 328.
At P(23), counts are 1284,1289,1289; exact rational mass comparisons
are in replay.py, rounded output in check.log. This strengthens a
finite lower certificate and identifies a testable analytic quantity,
but finite gains neither establish unbounded growth nor certify
that we are close to a resolution.

Exact missing implication: show that the shallow deadline-certified
reciprocal mass diverges uniformly on all sufficiently large n,
or replace it by a stronger same-endpoint certificate and prove
that uniform divergence; alternatively construct an unbounded
sequence with bounded full anchored sum. No mathematical claim
beyond the finite core and explicit conditional implications.
