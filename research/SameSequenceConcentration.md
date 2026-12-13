# Erdős 460: same-sequence concentration of lower + deep-rough

Status: **REDUCTION, Lean-certified finite/joint core; joint divergence
OPEN.** Not a resolution of Erdős 460, no Palomar submission, no novelty
claim. Lean: `research/SameSequenceConcentration.lean`. Checker:
`research/check_same_sequence.py` (exact `Fraction`s, positive / falsifier /
boundary, passes `python3` and `python3 -O`).

## Why same-sequence

Two neighbouring results each isolate one piece, on their own terms:

- PR #101 (draft, `research/rough-l1-escape`): rough divergence `R(n) → ∞`
  follows from small-offset `T(n) → ∞` (`d² < n`); large-offset rough marks
  are prime only; the primorial kill stops exactly at the next prime `q`
  (`next_prime_escape`, `kill_length_exact`, floor `T(n) ≥ 1/q`).
- PR #95 (draft, written analytic candidate): above
  `L = ceil(exp(2W))`, `W = (log n)^{2/3} (log log n)^{2/3}`, with
  `F = floor(log n)`, `D = floor(sqrt (n-1))`, the selected weight on
  offsets `[L, D]` equals the deep-rough sum
  `∑_{L≤a≤D, P⁻(n-a) > F·a} 1/a` up to `O(1 / log log n)`, uniformly over
  pairwise-coprime selections, both greedy conventions, pointwise
  including primorials `n = P(Y)`. Residual there: lower offsets `a < L`
  plus deep-rough offsets in `[L, D]`.

Bounding the lower part on one sequence (e.g. primorials, escape floor) and
the deep-rough part on another (e.g. density-one / average) decides
nothing: a bounded subsequence is a third sequence where both are small at
the **same** `n`. This file pins the joint statement at one `n`, one greedy
set `A`, one parameter triple `(L, F, D)`, and certifies everything around
the remaining analytic core.

## Definitions (Lean, verbatim from `Challenge.lean` where applicable)

`Rough`, `roughSet`, `Admissible`, `Greedy`, `weight` are copied verbatim.
New: `DeepRough F m y := m = 1 ∨ ∀ p prime, p ∣ m → F·y < p`;
`deepSet n L F D` = marks in `[1, n)` with offset `a = n - m ∈ [L, D]` and
`DeepRough F m a`; `lowerWeight n A L` = selected weight at offsets `< L`;
`deepWeight n L F D` = weight of `deepSet` (no greedy input).

## Certified joint core (Lean 4.36, zero sorry, standard axioms)

1. `joint_le_weight`: for every greedy `A` (both conventions), all `L, D`,
   `F ≥ 1`: `lowerWeight n A L + deepWeight n L F D ≤ weight n A`.
   Deep-rough marks are forced into `A` (`deepSet_subset_greedy`, via
   `rough_mem_greedy`) and disjoint from the lower part by offset range.
2. `bounded_same_sequence` / `frequently_bounded_same_sequence`:
   `weight n A ≤ C` implies **both** parts `≤ C` at that same `n`
   (parameters may depend on `n`). A bounded subsequence must bound lower
   and deep-rough simultaneously on one sequence; no trade-off exists.
3. `tendsto_weight_of_joint_tendsto`: joint divergence ⇒ full divergence.
4. `tendsto_weight_iff_joint_of_upper_error` — **exact joint flip lemma
   modulo a vanishing upper error**: if
   `weight n (A n) ≤ lower + deep + err n` with `err → 0`, then
   `weight → ∞ ⟺ lower + deep → ∞`, same sequence, same parameters.
   PR #95 supplies exactly this error shape in writing
   (`err = O(1 / log log n)`, its specific `L, F, D`); that analytic input
   is **not** formalized here and is labelled written-only.
5. Owner geometry (charge/budget): least-prime owners of distinct selected
   marks are distinct (`owner_injective`); a lower proper owner is `< L`
   while a deep owner is `> F·a ≥ L` (`owner_gap`) — the lower-proper and
   deep prime budgets are disjoint with a gap, so no prime spent below `L`
   can be re-spent, or needed, above it.
6. `deep_owner_residue`: a deep mark `m > 1` with owner `p = P⁻(m)` and
   offset `a` satisfies `F·a < p`, `a = n % p`, `m = p·(n / p)`, and every
   prime factor of the cofactor `m / p` is `≥ p`. Deep offsets are exactly
   residues `n mod p` with `F·(n mod p) < p`, sieved on prime and cofactor
   simultaneously (the #95 least-prime geometry, finite form).
7. `hole_witness`: a non-deep `m > 1` at offset `a` has a prime divisor
   `p ≤ F·a`, i.e. `a ≡ n (mod p)` — every hole in the deep range is
   located by a small prime residue class.

## Killed sub-routes (certified, do not revive)

- **Separate sequences**: `separate_sequences_do_not_combine` — two
  nonnegative parts can each be arbitrarily large somewhere while their
  sum is `0` arbitrarily far out (mod-3 counterexample). Lower-on-primorials
  plus deep-on-average is not a proof shape.
- **Escape floor**: `primorial_joint_floor` gives joint `≥ 1 + 1/q` when
  `q < L` (offsets `1` and `q`, both forced, both lower), but
  `escape_floor_tendsto_zero`: `1/q → 0`. A floor, not divergence.
- **Deep composite mass at large offsets**: `deep_composite_sq` — a deep
  composite mark satisfies `(F·a)² < n`. Above `sqrt n / F` deep marks are
  prime only; there is no composite deep reservoir to charge against.
- **Excess lemma / capped-share**: false / killed previously (delayed
  acquisition); not revived here.
- **`F = 0` relaxation**: deep-rough at `F = 0` does not imply rough
  (checker falsifier `m = 4, a = 3`); `F ≥ 1` in `deepRough_rough` is sharp.

## Finite controls (checker, exact)

Joint decomposition, deep-forced, owner injectivity/gap, residue form,
hole location verified for primorials `30, 210, 2310, 30030` and 60 seeded
general `n`, both conventions, at the finite split `L = round(n^{1/4})`,
`F = floor(log n)`, `D = floor(sqrt n)` — **not** the #95 asymptotic `L`
(which exceeds `sqrt n` at computable scales; at these `n` the escape
offset `q` is still `≥ L`, so lower `= 1` exactly and the table must not be
read as asymptotic evidence):

| n | L | F | D | W | lower | deep | remainder |
|---|---|---|---|---|---|---|---|
| 30 | 2 | 3 | 5 | 1.5001 | 1.0000 | 0.0000 | 0.5001 |
| 210 | 4 | 5 | 14 | 1.7192 | 1.0000 | 0.1678 | 0.5513 |
| 2310 | 7 | 7 | 48 | 1.9626 | 1.0000 | 0.2884 | 0.6742 |
| 30030 | 13 | 10 | 173 | 2.0685 | 1.0000 | 0.2428 | 0.8257 |

Boundary controls: `F·a = p` exactly is not deep; `m = 1` is deep; deep
composite example `n = 27, a = 2, m = 25, F = 2`; offset `a = L` is deep
side, `a = L - 1` lower side; `q = L` puts the escape outside the lower
part (strict `q < L` in the floor is necessary).

## Residual — the exact joint flip lemma (open)

With the #95 parameters `L(n), F(n), D(n)` and either greedy convention:

> **Joint flip lemma.** `lowerWeight n (A n) (L n) + deepWeight n (L n)
> (F n) (D n) → ∞` as `n → ∞`, uniformly in `n` — equivalently, there is
> no sequence `n_k → ∞` (primorial or otherwise) at which both parts are
> bounded at the same `n_k`.

By (4), modulo the written #95 upper error this is equivalent to full
pointwise divergence; by (2) any bounded subsequence falsifies it at its
own witnesses. Expected sizes (heuristic, not claimed): lower
`~ (2/3)e^{-γ} log log n`, deep `~ (1/3)e^{-γ} log log n` — both diverge
in expectation, so neither part can be discarded, and the obstruction is
pointwise correlation at the same `n`: covering-system compression for the
lower offsets (CRT height `≫ log n`, cf. #101) simultaneously with
least-prime/cofactor sieve avoidance in `[L, D]`. Proving the flip lemma,
or exhibiting a bounded same-sequence pair, is the remaining work. Full
pointwise divergence vs bounded subsequence remains **open**.
