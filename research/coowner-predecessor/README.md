# Close delayed rows: distinct blockers and co-owner height cost

Status: locally kernel-checked finite supporting bridge, not a proof of
Erdős 460 full pointwise divergence. Target is the strict anchored
convention of https://www.erdosproblems.com/460.

Base: c636155d48da1a35cca455ad545a31cdf34d70e5, Lean 4.36.0.
This imports the actual main-branch AcquisitionFixedPoint Ledger,
not a new approximation of greedy selection. Its coverage, synchrony,
incidence and boundedness cross the bridge through the imported proof
of delayed_gap. No unmerged PR is imported. Related gap-product work
(PR #83) and future-support work (PR #92) motivate this interface, but
their certification status is not inherited.

## Certified statements

Suppose all primes <=Y divide n. An anchor-eligible occurrence d<n of
a prime p with d<tau(p) must have an earlier positive blocker r>Y.
Its actual acquisition time b=tau(r) satisfies r<=d-b.

For two such distinct rows d<e with e-d<=Y, every choice of actual
blockers r,s must have r!=s: a common prime divides e-d, which is too
small. If their owners coincide at b, then r*s divides n-b, so
n-b >= (Y+1)^2. Thus one cannot collapse these two distinct blockers
into an owner of smaller height. This is a disjunction of distinct
owner times or a genuine product cost, NOT an unconditional distinct
owner theorem.

Specialization: if p<q are acquired at the same time t, use preceding
hits t-k*q and t-k*p, with k>0, k*q<t, and k*q-k*p<=Y.
Both must be anchor-eligible. The theorem gives the same predecessor
separation and conditional common-owner product cost. At even n and
odd p,q, k=1 gives ineligible hits; the specification deliberately
allows k=2 or other wheel-compatible multiples.

## Reproduce and limitations

    bash research/coowner-predecessor/check.sh

The script builds the exact imported parent in a fresh temporary
directory and checks all five new theorems with warnings as errors.
It rejects nonstandard axiom dependencies. The local replay log
records five declarations with only propext and Quot.sound.

An independent direct gcd scan, not a Lean proof, tests multiples of
30 and 210 through 2100. It found 457 close delayed-row pairs, including
18 shared-blocker-owner cases; the product requirement holds in all.
The specific co-acquired-prime specialization with k=2 had zero
eligible instances in this regression. It is conditional and the
regression does not establish its nonvacuity.

Next gate: quantify the weight or frequency of actual eligible
predecessor pairs and control the owner-height alternative without
reusing the same co-owner budget. The height condition alone is weak
for n much larger than Y^2 (in particular primorial-scale n). No
asymptotic excess, average-to-pointwise transfer, novelty or registry
claim is made. CI must pass for the exact pushed head.
