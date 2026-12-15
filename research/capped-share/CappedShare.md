# Erdős 460 primorial capped-share lemma — weaker target, singleton bin test

Labels: PURE = Lean exit 0 standard axioms zero sorry. COMPUTATIONAL =
exact finite replay. WRITTEN/OPEN = not proved. No resolution claimed.

## The weaker lemma (Sven, Dec 11 22:51)

Excess vanishing is false (`E(T) >= c log Y`, delay obstruction) and not
needed. Sufficient: exists `c > 0` such that for every large `Y`, some
legal witness assignment has

    sum_a min(H_a, sqrt(log Y)/a) >= c log Y.        (*)

Each term `<= sqrt(log Y)/a`, so `c log Y <= sqrt(log Y) * M(Y)`, i.e.
`M(Y) >= c sqrt(log Y)`. Only a fixed positive share of the
`Theta(log Y)` prime weight must fit under owner caps. Since
`capped = total - excess` pointwise (PURE, `capped_eq_sub_excess`),
(*) is a constants race between total mass and excess, both
`Theta(log Y)` — not a vanishing statement.

Singleton-bin reduction (PURE monotonicity, `sum_capped_mono`): it
suffices to exhibit a sub-assignment with at most one prime per owner
whose capped sum is `>= c log Y`; adding primes only increases `H_a`.

## Singleton bin test (COMPUTATIONAL, least assignment, exact H/M)

`check_capped_share.py`, PASS under `python3` and `python3 -O`;
controls n=8,16 select {1,3,5}, n=10 selects {1,3}, n=2 selects {1}.

| Y | capped total | capped singleton | cap/logY | singleton/logY | singleton share | M(Y) |
|---|---|---|---|---|---|---|
| 13 | 0.155000 | 0.155000 | 0.0604 | 0.0604 | 1.000 | 0.523294 |
| 17 | 0.205443 | 0.194721 | 0.0725 | 0.0687 | 0.948 | 0.646726 |
| 19 | 0.254030 | 0.126177 | 0.0863 | 0.0429 | 0.497 | 0.746990 |
| 23 | 0.322730 | 0.183662 | 0.1029 | 0.0586 | 0.569 | 0.870798 |
| 29 | 0.395122 | 0.233982 | 0.1173 | 0.0695 | 0.592 | 0.965678 |
| 31 | 0.375973 | 0.215413 | 0.1095 | 0.0627 | 0.573 | 1.047796 |

Cross-check from excess-compute enclosures (least assignment):
capped/logY = 0.1429, 0.1376, 0.1419 at Y=37,41,43 — share ratio
rising, not decaying. Finite data only; no asymptotic claim.

Reading: singleton bin alone carries ~57% of capped mass and a stable
~0.063 logY in range. It is the right first test, not an obligation to
eliminate multi-owner mass.

## PURE Lean core (`CappedShareCore.lean`, 4.36.0, exit 0)

`capped_le_cap`, `capped_le_mass`, `capped_eq_sub_excess`,
`capped_mono`, `sum_capped_le_sum_cap`, `sum_capped_mono`,
`share_forces_weight`; controls Y=13 singleton (capped 1/29, excess
10/551), per-owner falsifier (H=100,t=1), at-cap boundary.
Axioms subset of [propext, Classical.choice, Quot.sound], zero sorry.

## Open wall, exact

Prove (*) — equivalently a positive share of distinct blocking-prime
mass fits under caps `sqrt(log Y)/a` for some assignment, all large Y —
or falsify it (every assignment capped sum = o(log Y)), which would
kill this route but not decide #460. Next flip: singleton-bin analytic
bound via primes with delay `a/p <= sqrt(log Y)` (full 1/p fits) plus
capped delayed singletons `sqrt(log Y)/a`; count distinct owners.
