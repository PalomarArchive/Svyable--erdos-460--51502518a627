# Erdős #460: exact inactive-residue cover, a sharper capacity, and two killed shortcuts

**Status:** [Lean] 17 finite declarations in `InactiveResidueCompression.lean`;
[computational] exact prime-offset and joint-minimum checker;
[written] conditional analytic sieve/APR interface. **Not** an unconditional
solution or a bounded sequence. Keep draft; no Palomar/upstream/merge.

## 0. Source pins, same-n definitions, and relationship to existing PRs

Source: Svyable/unsolved-math-lab `AGENTS.md`, its `research/460` notes;
Svyable/erdos-460 main observed at `f1f50e81bb4cd59aa74103974ea60395b4770859`.
PR #95 at `01562f192be3827fefe0bb5c4ba46e06945653c9` gives a finite
lower/deep split and an unproved analytic fringe bound. PR #106 at
`f4cee04e752aab98f04ff7adf2ae773e7f41b547` certifies the **same-n**
joint lower+deep reduction. PR #107 at
`7e0ecb6f8935f62efc11b68c5c69404910bf72a4` documents the
adversarial minima and the weaker killer uniqueness `p>2Q`.
This file **does not duplicate or replace** those certified reductions:
it tightens the prime covering interface and supplies exact falsifiers.

The strict charged offsets are `0<a<n` with reciprocal weight `1/a`.
Anchored greedy starts from mark `n` at offset zero; unanchored greedy
starts from the first positive offset with no anchor mark. They are
separate scans of the **same n**, not a silent `n -> n+1` change.
`Deep(n,F,q)` means every nonunit divisor `p|n-q` exceeds `F*q`,
including the convention that `n-q=1` is deep. The factor threshold is
strict at equality. For prime offset `q<n`, `q∤n`, and `F>=1`, no deep
prime offset is accepted or rejected by a convention switch: deep is
an arithmetic predicate independent of greedy history.

## 1. Certified exact cover [Lean]

For every **prime offset** `q<n` with `q∤n`:

    NOT Deep(n,F,q)
      IFF exists prime p <= F*q with p | (n-q), p∤n and p≠q.

The witness prime is an **actual divisor** of the same translate, not
merely an unactivated prime somewhere below `F*q`. Its fixed
congruence is `n%p=q%p`, and when `q<p`, `n%p=q` exactly.

Consider prime offsets in `(Q,2Q]` (strict lower endpoint). If a
witness divisor `p` satisfies `p>=Q`, it can hit **at most one** such
offset, because a repeated hit would imply
`p | |q1-q2|` and `0 < |q1-q2| < Q <= p`.
This improves the valid but unnecessarily strong `p>2Q` prerequisite
in PR #107's `large_killer_unique`. The remaining witnesses `p<Q`
can hit many primes in their one fixed class `q ≡ n (mod p)`.
The dichotomy is proved in `prime_block_inactive_cover`.

## 2. Refutations of two tempting analytic shortcuts [Lean + computation]

**Large-CRT-modulus alone is not a contradiction.** The exact sample

    n=30, (q,p)=(13,17), (11,19), (7,23), F=4

uses genuine prime q and p, `p∤30`, `p | (30-q)`, `p<=4q`, and
`17*19*23 = 7429 > 30`. Thus the assertion “a product of inactive
witness primes exceeding n forces inconsistency of the residues” is
**false**. This example does NOT refute a stronger theorem requiring a
saturated covering of many blocks plus an independent arithmetic
constraint on n. A real compression theorem must bound the *least
positive CRT representative* of the prescribed simultaneous residues;
counting modulus height without that representative is inadequate.

**Unconditioned prime-AP union bounds cannot prove a hole.** For odd n
and every odd prime q≥3 with q<n, `p=2` is inactive and divides
`n-q`, and `2<=Fq` when F>=1. Thus all such q fail deep. Indeed the
stronger exact theorem `deep_parity_opposite` says a deep offset a≥2
must have parity opposite to n. This is a **wheel condition** that an
unconditioned prime supply argument cannot ignore.

A smaller inactive prime can hit two distinct primes in one dyadic
interval: at `n=20`, `Q=10`, `p=3`, the prime offsets q=11 and q=17
satisfy `3|(20-q)`. This confirms why the new high-capacity threshold
must have `p>=Q`; it cannot be dropped.

## 3. Analytic sieve/APR obligation [WRITTEN, UNPROVED]

For a dyadic block `(Q,2Q]`, prime holes not dividing n split into:

    small hits p<Q with q ≡ n (mod p) and p∤n,
    high hits p>=Q, each used for at most one q.

On the **small** side, one would need a sufficiently uniform bound
on primes in the actual residue classes `n mod p`. Brun–Titchmarsh
bounds a *single* progression for p<Q, but a trivial sum over p
is much too large and already fails at the parity coordinate p=2.
On the **high** side, injectivity provides only a count by distinct
inactive p; without proving those p have an impossible total height
*and* an incompatible least CRT representative, this is not a
contradiction. Prime-factor matching and semiprime tariffs in PR #109
are upper-budget constraints, not the missing divergent lower bound.

**The only acceptable flip remains:** prove uniformly on the SAME
arbitrary n the joint lower `Y<a<L` plus deep upper `L<=a<=D`
reciprocal sum diverges (including its initial prefix away from
primorials), or construct an explicit unbounded n-sequence with the
**complete strict anchored** greedy sum bounded. The factor F and
cutoffs must match PR #95, not finite convenience parameters.

## 4. Checker minima [COMPUTATIONAL, NOT ASYMPTOTIC]

Run both:

    python3 research/check_inactive_compression.py
    python3 -O research/check_inactive_compression.py

The checker independently factors the actual `n-q`, tests the exact
inactive iff statement, the improved uniqueness, all CRT coordinates,
small-factor reuse, parity, equality, unit and both strict greedy
conventions. It separately computes exact Fraction joint minima on
a **scaled finite analogue** using `D=isqrt(n-1)`, `A=isqrt(D)+1`,
`F=max(1,floor(log n))`, with low selected offsets `2<=a<A` and deep
arithmetic offsets `A<=a<=D`. This is NOT PR #95's eventual cutoff
`L=ceil(exp(2W))`: at computable sizes that L exceeds D.

For the anchored scan on [30030,31030):

    joint minimum n=30030:  low=0, deep=0.242814, joint=0.242814.
    deep minimum  n=30644:  deep=0.127958, low=0.864225,
                             joint=0.992182.

The minima occur at different n and **cannot be combined**. The
unanchored joint at n=30030 is 1.586836, not 0.242814. Neither
finite behavior proves an all-n lower bound or excludes a sparse
bounded subsequence. These observations refine PR #107's adversary
lane without inheriting its proof status.

## 5. Reproduction and exact head

    ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean \
      -DwarningAsError=true research/InactiveResidueCompression.lean

Every declaration is audited by `#print axioms`, with only
`propext`, `Classical.choice`, `Quot.sound`, and zero `sorryAx`.
The same draft PR's exact-head workflow checks both modules plus the
normal/optimized checker modes. The clone inherits the proof plan,
never the proof status. Any analytic APR/sieve step remains **written**.
