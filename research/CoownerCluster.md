# Co-owned divisor clusters: cancel the multiplier before charging reuse

## Scope and status

This branch adds a finite arithmetic restriction at one actual endpoint.
It does not prove the global weighted owner-excess estimate or Erdős #460.
The finite Lean core has passed a local warning-as-error build on Lean
4.36.0, with 14 exact named declarations using only standard foundational
axioms. Proof source blob: 86bed5cfbb92989c80a6fdc22c277eeddadbffef.
The complete local gate also passed the separate leanchecker replay and
both independent Python modes, ending with COOWNER_CLUSTER_EXIT=0.
Exact-head CI is a separate gate; see the pull request's current evidence.

The only mathematical import is the existing main-branch
AcquisitionFixedPoint.lean, blob
8f72fe48981c6466fd41659726ad9fea33f56ea1. The landing base is main
845af1dce4134112504e8f0458cb1a33a0131ea5. No unmerged sieve, density
estimate, owner assignment, or different endpoint is a hypothesis.

## The finite theorem

Fix an actual anchored greedy ledger at n. Let t<n be selected, and put
M=n-t. Let k be positive. Take distinct source divisors d>1 of M with
k*d<t.

Every backward row s_d=t-k*d is rejected. A prime factor p of d is owned
at t, but already occurs at s_d<t. The ledger's strict delayed-gap theorem
therefore supplies a prime blocker q with

    q | M+k*d,
    tau(q) < s_d,
    q <= s_d-tau(q) < t.

Freshness at t implies q does not divide M. It also implies q does not
divide k: otherwise q | M+k*d would give q | M.

If the same q blocks two such rows, then q | k*(e-d). The multiplier
cancels, giving

    q | e-d.

This replaces the previous short-offset requirement k*(e-d)<=Y by the
source-label requirement e-d<=Y whenever q>Y. The gap between the
backward offsets is allowed to exceed Y by the full factor k.

There is also a composite-modulus statement. If b is any other selected
offset and Q divides n-b and both M+k*d and M+k*e, then

    gcd(Q,k)=1,       Q | e-d.

Thus the complete common gcd, including prime powers, divides e-d.
Source primality is unnecessary for this cancellation.

## Masked clusters outside a specified owner cut

Let B be any owner cut containing the anchor 0. Assume

1. every prime q<=Y divides k;
2. every prime q<t whose actual owner tau(q) lies in B divides k;
3. the source divisors lie in [L,L+Y] and k*d<t.

Then every actual earlier blocker of each source row has q>Y and its
owner lies outside B. The mask needs only q<t because the strict gap
already bounds every actual blocker by q<t. In particular, a large prime
factor of n does not force an unnecessarily enormous mask.

Every choice of one blocker per row is injective on the source divisors.
The positive-owner condition is proved by 0 belonging to B. It is not
silently inferred from distinct labels, and the anchor receives no 1/0
charge. The formal existence theorem is masked_cluster_family.

A wheel on n and a separate hypothesis asserting the shadows are
anchor-eligible are both unnecessary under these multiplier-mask
hypotheses. The proof is valid at arbitrary n satisfying the displayed
finite hypotheses.

## Distinct labels still have to pay their actual owner

For a source subfamily whose chosen blockers all belong to one earlier
owner b, the labels are distinct primes dividing n-b. The formal theorem
cluster_owner_product_cost gives

    product(q_d) | n-b,
    (Y+1)^(number of sources in the subfamily) <= n-b.

This is a genuine product cost, not an injection into owner times.

A written consequence preserves the actual harmonic payment from one
cluster. Write a_d=tau(q_d)>0 and s_d=t-k*d. Distinctness within this
cluster and the owner-fiber product give

    sum_{d:a_d=a} log(q_d) <= log(n-a) <= log(n).

Divide each fiber inequality by its actual owner a and sum. Since
q_d>=Y+1 and a_d<s_d, for n>1 this proves

    W_out >= [log(Y+1)/log(n)] * sum_d 1/(t-k*d),

where W_out sums 1/a over the DISTINCT outside owners used by this one
cluster. In particular, if all the backward rows are below H, this implies

    W_out >= m*log(Y+1)/(H*log(n)).

These logarithmic consequences are written deductions from the certified
finite product bound. They are not additional Lean-certified asymptotic
estimates. The individual backward endpoints remain intact, but the
same owner cannot be charged again by summing another cluster's bound.

## Nonvacuous controls and falsifiers

The primary actual-history control is n=1249, a prime endpoint.

    selected source t=24,   M=1225=5^2*7^2,
    source divisors 5,7,   k=2,   Y=2,
    backward rows 14,10,
    complete earlier blocker sets {13 at owner 1}, {3 at owner 1}.

The source gap is 2, while the row gap is 4. The old short-offset window
does not apply. The wheel on k is complete through 2, and 2 does not
divide n. For the cut {0}, its only anchor prime 1249 exceeds t, so the
truncated mask is satisfied. Both labels have the same owner: the example
also falsifies the stronger distinct-owner conclusion.

A second control n=590 has selected t=97, co-owned primes 17 and 29,
k=2, shadows 63 and 39, and blockers 31 and 19, both at owner 1. Here
the source gap 12 is half the row gap 24. This tests direct cancellation,
without imposing the complete wheel through 12.

The removed-hypothesis tests are substantive actual histories:

- Different multipliers: n=118, t=41, sources 7 and 11, multipliers 1
  and 2. Shared earlier blocker 3 at owner 1 does not divide 11-7.
- Nonfresh source: n=142, rejected t=37, sources 5 and 7 dividing 105,
  common multiplier 3. Earlier blocker 3 at owner 1 shares both shadows
  and does not divide 7-5.
- Nonstrict size threshold: n=159, selected t=16, sources 11 and 13,
  multiplier 1, shared blocker 2 at owner 1. A bound q>=Y, with Y=2,
  cannot give injection.

The Python checker independently scans the actual gcd rule, reconstructs
the owner map, and compares it with a prime-ledger implementation. It
checks all eligible nonunit divisors, arbitrary shared gcd moduli,
truncated owner cuts, every common blocker, and finite owner-fiber
products. It fails closed with explicit exceptions in both normal and
optimized Python.

## Exact remaining wall

This closes a finite loss caused by measuring the width after multiplying
by k. It does not establish that useful close-divisor clusters occur with
enough total weight, that the common mask fits k*d<t on those clusters,
or that owners can be charged without repetition across clusters and
scales.

For the all-endpoint program, the remaining claim still concerns the
same unbounded sequence with bounded whole selected weight W(n).
With X=log n, the relevant global demand would need an assignment obeying

    sum_b (C_b(n) - X/(sqrt(log X)*b))_+ = o(X).

Nothing here establishes that estimate. These are new backward shadow
rows: their legal blocker labels need not be legal labels on the original
#170 demand rows that sent traffic to the source owner. A transfer from
original normalized load to shadow obligations is therefore still needed,
as well as a bound preventing repeated charges across clusters and scales.
The finite product cost can be far too small to pay the global demand.
Density-one progress and endpoint averaging do not supply these missing
same-endpoint implications.

## Verification and provenance

Run:

    bash research/check-coowner-cluster.sh

The gate checks the unchanged imported blob, rejects proof escapes,
compiles the two-module dependency closure with warnings as errors,
audits 14 exact named declarations for standard foundational axioms,
runs the separate leanchecker process, and executes both Python modes.
The workflow checks out the pull request head SHA, not its synthetic
merge commit, and retains its complete replay log.

Comparison: main research/coowner-predecessor proves separation only
when the backward row width is at most Y. The existing #165 lifted-grid
and #183 masked-cut work motivated checking whether a common multiplier
could be canceled using actual freshness. #184's target-profile
determinant controls a different cross-target incidence. The proposed
varying-slot product extension was discarded because its extra factor
of J made the intended slot bound ineffective.

The elementary cancellation argument and the new code were derived in
this work. Reusable prime-product induction is standard arithmetic.
The existing repository is MIT licensed; no third-party proof source
has been imported. Literature-wide priority has not been established.

## Completed local replay

The complete source-closure gate passed on Lean 4.36.0 compiler commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Both Lean modules compiled with
warnings treated as errors; all 14 new named axiom reports were standard;
the separate leanchecker process exited successfully; both normal and
optimized Python completed through n=2000. Their counts matched a third,
independently executed implementation.

| Control | Count |
|---|---:|
| Actual endpoints | 1,999 |
| Divisor shadow rows | 692,882 |
| Actual blocker incidences | 842,443 |
| Divisor-source pairs | 5,218 |
| Arbitrary-modulus checks | 68,889 |
| Nontrivial composite moduli | 757 |
| Wheel-cluster pairs beyond the old offset bound | 29 |
| Masked positive pairs | 8 |
| Cluster pairs sharing an owner | 15 |
| Owner-fiber products | 45 |

The executed checker is blob 41480d32a85341e8b868512d19b5177a6dcc9c75;
the compiled proof is blob 86bed5cfbb92989c80a6fdc22c277eeddadbffef.
Both were compared with the committed remote files. This is local exact
source-closure evidence, not a claim that an unrelated repository-wide
Lake build or a pending Actions run has passed. The initial attempt was
stopped by one deprecated simp lemma name; replacing dif_pos with
dite_eq_left fixed that warning before the successful complete replay.
