# Erdős #460 — every mathematician at once: excess / APR / E2 interfaces

2026-12-11. Labels: **PURE** = Lean exit 0, standard axioms, zero
sorry (`OwnerExcessSieveCore.lean`, core-only 4.36.0, Nat-scaled).
**WRITTEN** = human proof / cited classical input, not Lean-checked.
**COMPUTATIONAL** = exact finite replay
(`check_owner_excess_sieve.py`, Fractions, PASS under `python3` and
`python3 -O`). **OPEN** = not proved. No resolution, novelty,
merge, or submission is claimed by this note itself.

## Verdict

The middle-band wall now has one exact finite interface stack.
Prime mass `Σ H_a ≍ log Y` (WRITTEN, PR #43) can fail to transfer
to `M(Y)` only through excess
`Σ_a max(H_a − T/a, 0)`, and excess decomposes **exactly** (PURE
`sum_excess_le`) into heavy-delay mass (E2: `a > K·p`) plus light
excess. Light excess is controlled owner-by-owner by light charge
(PURE `light_charge_scaled`: `m ≤ K`, `a ≤ K·p` ⇒ `Σ 1/p ≤ K²/a`)
and high multiplicity is height-expensive (PURE product budget
`a^m ≤ K^m · prod p ≤ K^m · n`). Histogram tails are Markov-bounded
(PURE `count_gt_mul_le_sumNat`). So a bounded middle must pay in
exactly two currencies: **many heavy-delay primes** or
**high-multiplicity owners at bounded height** — no third hiding
place exists at the finite level. The analytic content (how much
of either currency actually occurs) is the open gate, now stated
below with quantifiers.

## The stack, by mathematician

- **Erdős (greedy/reservation).** Selected marks pairwise coprime
  ⇒ prime-owner uniqueness (PURE
  `eq_one_of_dvd_both_of_coprime`). Reservation is a partition.
- **Selberg/Brun (sieve charge).** Per-prime AP charge equals
  per-offset multiplicity charge (PURE Fubini
  `sumNat_sumNat_comm`); Bonferroni overlap terms are the same
  object read from the other side (PR #51/#53, E2-APR note).
  Charge-only APR dies because overlaps are main-term size.
- **Mertens/Buchstab (WRITTEN inputs).** Active mass
  `Φ_j ≤ log(j+1) + o(1)`, block mass `μ_j → ∫ω`; delay only
  lowers `Φ_j`, so E2 delay cannot buy a bounded middle in block
  language — anti-Poisson residue correlation must (P3/N2 gate).
- **CRT (activation cost).** Pairwise-coprime activated divisors
  have product dividing `n` (PURE
  `prodNat_dvd_of_pairwise_coprime`, height form
  `prodNat_le_of_pairwise_coprime`). Duplicates are excluded by
  position-wise `PairwiseCoprime`; falsifier `9 ∤ 105` in-file.
- **E2 delay (consecutive cofactors).** A prime dividing two
  cofactor hits is at most their separation (PURE
  `le_sub_of_dvd_cofactors`, sharp at `q = t − s`). Long delayed
  runs need many distinct early primes.
- **Histogram/Markov.** Owners above any multiplicity or excess
  threshold are counted against total mass (PURE
  `count_gt_mul_le_sumNat`, sharp at `[3,3,3], t=2`); two-way
  partitions preserve mass (PURE `sumNat_filter_add`).
- **APR composition.** Per-block `A_j ≥ c/j` over a dyadic group
  gives constant contribution per group (PURE `apr_dyadic_group`),
  the `log J` divergence shape; collision algebra (PURE
  `collision`, `excess_or_primeMass_lt`) is the exact quantifier
  shape: bounded `M` + small excess + divergent prime mass is
  impossible.

## Exact remaining lemma (OPEN)

With `n = P(Y)`, anchored greedy, middle owners `Y < a < √n`,
witness assignment `H_a` as in PR #43:

```
Σ_a max(H_a − √(log Y)/a, 0) = o(log Y)
```

equivalently (PURE decomposition above, at `T = √(log Y)`,
`K = (log Y)^{1/4}`) heavy-delay mass plus high-multiplicity
light excess is `o(log Y)`. This plus WRITTEN `Σ H_a ≍ log Y`
forces `M(Y) ≫ √(log Y)`. Falsified already: `T = 1` globally
(Y=37 mandatory witnesses `1.105628784363 > M(37)`, PR #43) and
per-owner `H_a ≤ 1/a` (Y=13, `a=29`, `p=19`, excess `10/551`,
in-file control). Larger `T` remains possible; that is the gate.

## Verification

- `lean -DwarningAsError=true research/OwnerExcessSieveCore.lean`
  (4.36.0, core-only): exit 0, zero sorry; 17 headline theorems,
  axioms ⊆ `[propext, Quot.sound]`.
- `python3 research/check_owner_excess_sieve.py` and `python3 -O`:
  PASS, 3000 exact Fraction trials (transfer, excess split, light
  charge, product budget, Markov, Fubini, APR dyadic) plus
  falsifier/boundary controls (`n=8,16` vs `n=10`, `T=1` excess
  `10/551`, `49=7²` product boundary, CRT duplicate `9 ∤ 105`,
  E2 reuse exhaustive small range, owner uniqueness exhaustive
  small range). Explicit raises, no `assert`.
- Independent re-derivation: checker recomputes greedy windows and
  every inequality from definitions, not from Lean statements.

Residual: excess lemma / APR correlation / P3-N2 / arbitrary-`n`
transfer all OPEN. This note certifies the finite interface stack
and kills any third hiding place for middle-band mass; it does
not prove divergence or boundedness.

## Owner histogram (COMPUTATIONAL, assignment-dependent)

Exact primorial computation, smallest-qualifying-blocker witness
assignment (definitions and full tables in `OwnerHistogram.md`,
checker `check_excess_histogram.py`): `M(Y)` matches PR #43
enclosures at `Y=13..31`; `sum H_a` grows `0.216 → 0.980`;
excess at `T=√(log Y)` (float) grows `0.061 → 0.604`, i.e.
`excess(T)/log Y ≈ 0.024 → 0.176` — this assignment does **not**
exhibit `o(log Y)` excess, it exhibits the opposite trend at
finite range. Heavy-delay share at `K=2` is `63% → 79%` of
`sum H_a`; multiplicity stays low (max `m=4` at `Y=31`, most
owners `m=0`). Reading: at accessible range the excess currency
is overwhelmingly **delay**, not multiplicity — exactly the E2
face. Assignment-dependent finite data, not asymptotics; a
smarter witness choice is precisely what the open lemma needs.
