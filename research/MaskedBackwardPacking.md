# Masked backward packing — strict anchored #460

Status: written unconditional finite theorem; Lean candidate, awaiting exact-head
CI; computational independent replay. Not a resolution or novelty claim.
Clean-room derivation preceded repository inspection. Base main:
f1f50e81bb4cd59aa74103974ea60395b4770859. The imported merged
AcquisitionFixedPoint.lean is the definition-zero strict anchored Greedy
predicate. No convention shift; 0 is selected but contributes zero weight.

## The geometry

Let G be the actual anchored greedy history, b in G, p prime dividing n-b,
and d>0 divisible by p. For j>0 and jd<=b, the translate of a=b-jd is
n-b+jd, divisible by p. Selection of a would preclude selection of b.
Thus a must have an actual earlier selected owner c and prime q dividing
both translates n-a and n-c. Since b and c are coprime, q cannot divide d.
Also q divides a-c, so q<=a-c. This is a backwards *deadline*, not just
an admissible incidence assignment.

If d is divisible by each integer 1..t and td<=b, apply the argument to
j=1..t. Every witness prime is >t. If two rewinds share q, subtract the
translates: q divides (j-k)d. Since q does not divide d, it divides the
nonzero index difference, which divides d. Contradiction. All possible
witness sets for different rewinds are therefore disjoint, so any choices
give t distinct primes. The owners need not be distinct.

More generally if d is divisible by every integer 1..r, every feasible
positive rewind must land at offset >r, since q>r and q<=a-c<=a.
In particular b>=d implies b mod d>r (take j=floor(b/d)). The last
statement is written, using the finite Lean candidate rewind_mask_slack.
This rules out particular delayed-owner residue classes without any
distributional assumption.

## Aggregate bridge (written only)

For a single strip, every j has c_j <= b-jd-(t+1). For each suffix
j>=J, let K_t(m) count distinct prime divisors of m exceeding t.
Distinctness and the owner deadline imply the nested capacity inequality

    t-J+1 <= sum_{c in G, c<=b-Jd-t-1} K_t(n-c).

In particular the witness product divides the product of those selected
translates. Anchor capacity must be included explicitly, not charged a
reciprocal of zero.

Across any collection of actual rewind obligations at the SAME n, choose
one witness q for each target a. For nonanchor q (q does not divide n),
write D(q)=min(a-q) over obligations assigned to q. The owner c(q)>0
is unique, and c(q)<=D(q). For each c>0 the product of its distinct
assigned primes divides n-c, so their sum of logarithms is <= log(n-c).
Hence the global logarithmic deadline tariff obeys

    sum_{distinct nonanchor q} log(q)/(log(n) D(q)) <= S(n).

This estimate handles repeated uses of a prime by taking its tightest
deadline, and multiple primes owned by one selected mark by its
factorization budget. It does not give a lower bound on the tariff.
Neither this weighted bridge nor the nested capacity inequality is
claimed kernel-checked here.

## Hypothesis ledger

- Actual Greedy history -> rejected rewind: crosses by pairwise
  coprimality and strict greedy maximality.
- Reject -> off-mask earlier prime: crosses by prime factorization
  of the common gcd and selected b's coprimality.
- Distinct primes: crosses only with mask on index differences.
- Distinct owners: does not cross (n=45).
- Positive owners: does not cross unless q does not divide n.
- Global divergent supply of the deadline tariff: does not cross.
- Analytic divergence / bounded sequence: not established.

## Falsifiers and boundaries

Independent direct GCD scan and prime-acquisition scan agree for every
n=2,...,350. Exhaust all possible steps and lengths. Minimum endpoint
counterexamples (matching tests check all possible witness assignments):

- n=8, b=5, p=3: earlier offset 2 blocked by anchor prime 2.
- n=20, b=11, d=3, t=3: witness prime sequence 2,5,2 (all unique
  per row); distinct-prime assignment impossible without mask.
- n=41, b=34, d=14, t=2: positive example, q=3 and 5 at owners 2 and 1.
- n=45, b=38, d=14, t=2: q=3 and 5 both at anchor 0. Distinct-owner
  assignment impossible even with mask.
- n=2 selects 0,1. Empty strip is vacuous; a positive strip cannot
  reach the anchor.

Local Python pass in normal and -O modes: 349 scans, 17,965 masked
strips, 19,820 witness rows, 16,110 length-one boundaries. Lean numeric
fixtures certify arithmetic only; full scan fixtures are computational.

## Reproduction and exact wall

    bash research/masked-backward-packing/replay.sh

Pinned Lean 4.36.0; standalone Init-only compile of the merged parent
and new module, warning-as-error and six explicit axiom audits. Local
environment has no Lean installation and cannot resolve github.com; no
local kernel build or exit-zero claim. Workflow checks the exact PR head.

Exact wall: prove uniform growth of a same-n forced contribution plus
a nonanchor logarithmic deadline tariff (taking care not to double-count
the selected weights), OR construct explicit endpoints of bounded FULL
S(n). The backward packing bound is one-directional and does not by
itself establish such supply. Primorials, truncated sums, density,
and average orders do not substitute for this quantifier. No merge or
external submission. Existing open draft search found no title/body
matching "rewind", but related acquisition and global prime budget
results exist; exhaustive overlap / priority review not performed.
