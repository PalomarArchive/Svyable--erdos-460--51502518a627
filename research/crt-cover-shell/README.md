# Erdős #460: certified finite cover and square-root tail bridge

**Overall verdict: EXACT MISSING IMPLICATION.** The finite lemmas are kernel
checked. The unconditional analytic tail proof is written separately. The
all-endpoint divergence claim and a bounded full subsequence remain unresolved.

This extends draft PR #154 instead of opening another reduction-only PR.

## Exact target and provenance

Start with offset 0 selected. For n >= 2, scan a = 1,...,n-1, selecting a
exactly when gcd(n-a,n-b)=1 for every earlier selected b. Charge only 0<a<n.

The imported definition is the actual anchored strict
`Erdos460.Acquisition.Greedy`, from
`research/AcquisitionFixedPoint.lean` at base
`f1f50e81bb4cd59aa74103974ea60395b4770859`.
Its Git blob is pinned to
`8f72fe48981c6466fd41659726ad9fea33f56ea1`.
The target's reciprocal sum is the parent's rational `greedyCost`.

Compiler: Lean 4.36.0, compiler commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
The finite dependency closure uses Lean core only, with no Mathlib dependency.

## What is proved in Lean

### 1. Exact chronological masks

For D<n and B restricted to {0,...,D}, use the actual residues r_p=n mod p
for primes p<=D.

* **Safe:** at most one selected b in B has residue r_p modulo p.
* **Covering:** every missing d<=D has an earlier selected b<d and a prime
  p<=D with b mod p=d mod p=r_p.

`prefix_iff_mask` proves that B is exactly the actual greedy prefix if and
only if both conditions hold. A common prime of two marks divides their
positive offset gap, which bounds the prime by D; induction preserves the
chronology.

`locked_box_replay` proves that any prime coordinates witnessing all
rejections may be locked while other coordinates vary among safe residues.
The theorem is about actual integer endpoints, with no density inference.

`harmonic_prefix_iff_mask` and `harmonic_shell_low_cost_iff` use the
**unscaled rational reciprocal sum** directly. The older natural-weight
versions remain available, but no denominator-scaling bridge is assumed.

### 2. Exact small-prime budget

`prime_or_small_factor` proves

    0 < m < A*A ->
      m = 1 or Prime m or exists prime p < A with p dividing m.

`coprime_small_factor_count` proves that a duplicate-free list of offsets
whose translated marks are pairwise coprime and each have a prime divisor
below A has length at most the number of primes below A. Choose one small
prime per row; pairwise coprimality makes those choices distinct.

This counting theorem does not require greediness. The module includes
actual-greedy specializations and the composite-tail specialization for
n<=A*A. The boundary control m=4,A=2 proves that weakening the strict square
hypothesis would be false; m=4,A=3 is the positive control.

## Written unconditional analytic bridge

[AnalyticTail.md](AnalyticTail.md) proves, for every n>=2 and every
pairwise-coprime family of translated marks,

    sum of 1/a over selected a > floor(sqrt(n-1)) < 3.

It combines the finite small-prime budget with Montgomery–Vaughan's uniform
prime-interval estimate, *The large sieve* (1973), Theorem 2, equation (1.12),
then partial summation. The note retains all boundary terms and handles
small inputs explicitly. It also gives the uniform limiting upper bound
2 log 2 for the discarded tail.

**The prime-interval theorem, real integration, logarithmic estimates, and
asymptotic consequences are written, not formalized in these Lean files.**
They are not installed as axioms.

If P(n) is the square-root prefix cost, the same-endpoint conclusion is

    P(n) <= S(n) < P(n)+3.

Thus a bounded square-root prefix on actual unbounded endpoints would bound
the full sum; full divergence is equivalent to divergence of that prefix.
This controls the entire tail, without relying on the earlier upper-fringe
estimate or a density statement.

## One exact remaining implication

For every fixed C, prove that for all sufficiently large D there is no
integer n and pattern B satisfying all of

    D*D < n <= (D+1)*(D+1),
    W(B) <= C,
    every actual prime residue n mod p is safe,
    every missing offset through D is chronologically covered.

Here W(B) is the rational sum of 1/a over 0<a<=D in B. The kernel-checked
rational shell theorem identifies this exactly with a cheap actual prefix.
The written tail theorem makes its eventual exclusion equivalent to the
full divergence problem.

Alternatively, prove that such cheap masks occur at an unbounded set of
actual square shells. Picking increasing shells gives increasing endpoints,
and the full sums are then bounded by C+3. A finite CRT mask or a small
measure of residue vectors alone provides neither alternative.

## Falsifiers and independent replay

The direct gcd scan and a separate safe-coordinate enumerator check all
3,226 residue endpoints for D=0,...,11, all 3,226 locked-cover boxes, and
42 square-shell boundaries.

Safety alone fails already at D=2: B={0,1} is safe at n=4 and n=3, but
offset 2 is rejected only at n=4.

A stronger actual-height control kills unrestricted coordinatewise
primorial minimization. At D=4, changing n=19 to n=21 preserves the residue
modulo 2 and moves the modulo-3 coordinate to the anchor. Both endpoints
remain in 16<n<=25, but the prefix changes from {0,1,2} to {0,1,2,4}, so its
cost increases from 3/2 to 7/4. This is a falsifier of that proposed
monotonicity, not of Erdős #460.

The extended replay checks the strict-square factor split, a separate
factor-incidence scan against gcd scans, distinct small-prime labels,
the finite prime budget, and exact rational tails for n=2,...,2048.

## Verification and scope

Run from a checkout with the pinned Lean executable available:

```bash
python3 research/crt-cover-shell/verify.py
```

Or set `LEAN_BIN` to the absolute path of Lean 4.36.0.

The verifier checks the exact parent source blob and compiler commit, copies
the dependency closure to a fresh temporary directory, compiles all three
Lean files with warnings fatal, checks all **26 named axiom receipts**, and
runs the independent Python replay both normally and with `-O`.
The only permitted theorem axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The sources have no admissions or custom axiom declarations.

The GitHub workflow checks out the actual PR head SHA and calls the same
verifier. Local build status and hosted CI status must be reported separately;
a queued run is not a passing check.

No novelty priority, external submission, merge, or unconditional resolution
of the original problem is claimed.
