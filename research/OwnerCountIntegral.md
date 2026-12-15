# Distinct-owner integral: certified exact divergence criterion

Status: **REDUCTION**, not a resolution of Erdős #460. Based on main
`c01b29cc932ae8f8bd125f2d5920e0679a4d461d`, which merged the
acquisition fixed point (#69). The new file imports its actual
`Ledger`, `ledgerCost`, and `TranslatedDivergence` declarations.
No parallel greedy model is substituted.

## Theorem

For n>=2, D=n-1 and any valid acquisition ledger tau, put

    C_n(t) = #{ d : 0<d<=t, d<n, and tau(p)=d for some prime p }.
    I(n) = sum_{t=1}^{D-1} C_n(t)/(t(t+1)).

The count is the cardinality of the distinct positive owner times, not
the number of labels p. The unit mark n-d=1 is never a prime owner.
Then exactly, in rational arithmetic,

    ledgerCost(n,tau) = C_n(D)/D + I(n) + 1/D.

Moreover,

    I(n) <= ledgerCost(n,tau) <= I(n)+2.

The inequality uses only 0<=C_n(D)<=D and 1/D<=1. The constant 2 is
convenient, not asserted optimal. The theorem `original_integral_iff`
certifies equivalence of `TranslatedDivergence` and `IntegralDivergence`:
for every integer K there exists N such that for every n>=N and every
valid ledger, I(n)>=K. Thus bounded subsequences in the strict greedy
weight and in the integral are equivalent, including their quantifiers.
There is no prime multiplicity loss and no primorial or averaging
restriction in this bridge.

Proof structure:
* general finite rational Abel summation by induction (`abel`);
* count as an actual list cardinality (`count_card`);
* transport from the existing exact list/range reciprocal cost
  (`ledgerCost_prefix`, `ownerCost_eq`), including the separate unit;
* telescope the reciprocal kernel (`recip_step`, `flux_explicit`,
  `full_explicit`);
* bound boundary terms and transfer the all-input quantifiers
  (`integral_sandwich`, `integral_divergence_iff`,
  `original_integral_iff`).

The inherited standalone rational formulation uses the translated
membership predicate. The actual Mathlib Finset/real-valued Tendsto
import adapter remains unbuilt, as stated in AcquisitionFixedPoint.md.
No full Lake build or Palomar submission is asserted.

## Why this is the next proof target

The earlier local obstructions show that a single owner can carry
many distinct mandatory prime labels, so summing their reciprocal
weights without a joint arithmetic argument is unsafe (stacked PR #80,
head dd1d479f4d5c89cd1af953a3fe9b24f9f9fb1a81). On exact primorials,
PR #43's written prefix-cover argument provides a conditional distinct
witness-prime mass lower bound; it is not a lower bound on C_n(t).
The integral is the correct quantity to control and is now formally
connected to the original finite cost.

In particular an all-input proof needs a uniform lower estimate on
this integral, not a lower estimate at any fixed t. A bounded
subsequence needs actual n with bounded integrals. Neither is supplied
by the identity. The next substantive analytic obstacle is to force
enough *distinct acquisition events* across growing scales using
incidence, synchrony, and causal coverage at a common endpoint; or to
construct an unbounded sequence that avoids them. This is not a new
sieve theorem. No conjecture solution or priority claim.

## Reproduce

    bash research/check-owner-count-integral.sh

Lean 4.36.0, core-only, warning-as-error. The script builds the parent
module afresh into a temporary directory, then the dependent module,
checks 15 declaration-level axiom audits against the standard three
axioms, and replays the existing exact Python ledger/Abel tests in
optimized mode. The latter include n=0..500 and all assignments for
n=0..12. The repeated finite checks are sanity controls, not evidence
of the asymptotic claim. Failed Lean elaboration logs are retained
separately; only the final passing replay is certification.
