# Reconstructing the greedy scan from a sparse set of decisions

**Finite theorem and exact reduction, Lean 4.36.0.** Use the anchored
`Greedy`, rational `greedyCost` and `GreedyDivergence` in
[AcquisitionFixedPoint](../AcquisitionFixedPoint.lean). The anchor 0
is selected for positive n. The cost counts only 0 < d < n.

## What is stored

Fix an integer R ≥ 1. A row d < n is **late** if some prime p dividing
n−d, in band 2^j ≤ p < 2^(j+1), satisfies

    d ≥ T(j) = R · 2^j · (j+1)(j+2).

This test is arithmetic and uses no history. Record the set E of selected
late rows. The term “pin” means one of these recorded positive decisions.
All other late rows are set to false. The mask of late rows can be dense.

* **cost_pins.** The total cost of E is at most 1/R. At most 2^j different
  selected rows can use a witness in band j, since each prime has a unique
  owner. Thus this band costs at most 1/[R(j+1)(j+2)]. The proof partitions
  by the first witnessing band and telescopes, including all overlaps.
* **local_count.** For X < T(j) the number of pins through X is at most
  2^j. All those offsets belong to the image of the primes below 2^j under
  the actual owner function. This also bounds every list of distinct such
  offsets. For fixed R this gives O_R(X/log² X) positive entries by taking
  the first j with T(j)>X.

## What is recomputed

Start with an empty Boolean vector indexed by 0 ≤ d < n. In one parallel
round write E on the late rows. At every other d, write true iff no earlier
true bit of the previous vector shares a factor >1 with n−d in translated
coordinates. Let H=floor(log₂ n)+1 for n≥1 and K=R(H+1)(H+2).

* **gap.** For a nonlate row, any conflicting predecessor c satisfies
  d < K(d−c). A common prime divides d−c and its band price exceeds d.
  This does not require the previous vector to be correct.
* **stable, fixed.** The vector is fixed after 1+HK rounds, even with a
  wrong E. Row 0 stabilizes after one round. Once the prefix below 2^i
  has stabilized, after j further rounds all rows with
  d K < (K+j) 2^i have stabilized. Each edge above this prefix consumes
  more than 2^i in the scaled coordinate. Taking j=K doubles the prefix.
  This measures synchronous depth with unbounded fan-in gates. Finding E,
  factoring marks and work per round are separate costs.
* **valid_iff, reconstruct.** To validate a guess, compare its decisions
  on every late row, including its zeros, with the ordinary acceptance
  rule on the fixed vector. Disallow pins outside the late rows or range.
  This accepts exactly one E. It exists by the repository's selected_greedy
  theorem and reconstruction. Every passing vector is the original scan
  by greedy uniqueness. Validation needs no supplied greedy history.
* **certificate, growth_iff.** Let W be the cost of the reconstructed
  nonlate rows. For every valid E at the same n,

      W(n,R,E) ≤ S(n) ≤ W(n,R,E) + 1/R.

  Thus for any fixed positive R, full pointwise divergence is equivalent to
  eventual growth past each integer threshold for **every valid E**.
  Conversely a cofinal sequence of valid masks of bounded W would bound
  the full costs. No analytic estimate or discarded endpoint tail enters.

## Why ignoring the pins fails

**Lean.** At n=110, R=1 the selected mark at 17 is 93=3·31 and T(1)=12.
Row 79 has mark 31. Its only earlier conflicts are 17 and 48. The anchor
excludes 48. Setting all late decisions to false therefore creates a false
positive at 79. Theorem `release` works for any subset of true pins omitting
the sole late predecessor when all other possible predecessors conflict with
the anchor. Theorem `false_empty` checks the concrete scan.

**Written extension.** For each fixed R, suppressing even one pin can create
arbitrarily large false-positive reciprocal mass in a prefix of an actual
endpoint. Choose a fixed prime b≥12R with b ≡ 2 mod 3. For A>3b, set M=A#
(the product of primes through A). Set n=M+r, where 0≤r<M is prescribed
by these pairwise coprime prime moduli.

| Prime modulus q | Residue of r |
|---|---|
| 3 or b<q≤A | b mod q |
| q<b and q≠3 | 0 |
| b | 1 |

Then M<n<2M. Any conflict of b with an earlier row must use a prime at
most b dividing n−b, hence 3. Every earlier c congruent to b mod 3 is
at least 2 and has a prime factor smaller than b different from 3.
Consequently it is blocked by 0. So b is selected and late.

Choose primes p>b in the single reduced progression p ≡ −b mod q at
primes q<b other than 3, and p ≡ 1 mod 3 and mod b. For a=b+2p≤A,
the only prime through A dividing n−a is p. In particular a is nonlate
since T(floor(log₂ p))>3p and any larger prime has price greater than A.
The only earlier conflicts are b and b+p, as b<p. The latter is positive
even and blocked by 0. Deleting b from the correct pins therefore releases
a by `release`. As A increases, the sum of these false-positive weights
is unbounded by [Dirichlet's reciprocal theorem](https://www2.math.upenn.edu/~gressman/analysis/15-dirichlet.html),
since 1/a≥1/(3p). The modulus is fixed before A increases.

Even the genuine selected prefix in this example has bounded cost for fixed
b. Every selected d>b through A has d−b supported on primes ≤b, since
larger prime factors are already owned by b. Its cost is bounded by the
finite Euler product over primes ≤b. Earlier cost is at most the b-th
harmonic number. This is a prefix comparison. It does not bound S(n).

## Relation to the other approaches

[PR 219](https://github.com/Svyable/erdos-460/pull/219) checks excluded
rows in a target-conditioned scan. [PR 220](https://github.com/Svyable/erdos-460/pull/220)
compares retained-prime masks. Here the rows are chosen by an arithmetic
threshold on each prime band. No prime is removed from the conflict graph.
The same threshold pays for a uniform error bound and for a bound on the
number of parallel rounds. Neither comparison PR is imported.

**Exact remaining question.** Can one bound W below uniformly on all
validated masks, or produce actual validated masks of bounded W along an
unbounded sequence? A sufficient lower test is to minimize W over all
pairwise coprime late pin sets satisfying the local count restrictions,
even before checking their omitted rows. A small value in that relaxation
does not give an upper construction. No resolution or priority is claimed.

## Replay

Base 845af1dce4134112504e8f0458cb1a33a0131ea5, donor blob
8f72fe48981c6466fd41659726ad9fea33f56ea1. Run
`bash research/sparse-clock/check.sh` with the pinned Lean and Python 3.10+.
The script builds both modules from source in a clean directory, checks
all 19 named axiom reports against the standard list and replays both
modules with leanchecker. Python compares literal gcd scans against
prime-residue bit updates for every n=1..512 and R=1,2,5. It tests exact
costs, omitted/extra pins, the first all-zero false positive for R=1,
and three CRT prefixes through 2000. Python also tests the single deletion.
The minimum and CRT examples are computational. The infinite progression
argument is on paper.
