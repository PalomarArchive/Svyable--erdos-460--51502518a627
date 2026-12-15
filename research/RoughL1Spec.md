# Erdős 460, Lemma L1 — spec pin (rough pointwise divergence)

Status: SPEC PINNED, 2026-12-10. No Lean proof work on L1 itself until this
spec is exact. This note is the record; the R-sweep results live in
`RoughL1Sweep.md` (same directory).

## Definitions (as in `Solution.lean` / `Challenge.lean`, root)

- `Rough m y : Prop := m = 1 ∨ ∀ p, p.Prime → p ∣ m → y < p`
- `roughSet n := (Finset.Ico 1 n).filter (fun m ↦ Rough m (n - m))`
- `weight n A := ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)`
- **`R(n) := weight n (roughSet n)`** — the rough-only truncated sum.
- `properWeight n A := weight n (A \ roughSet n)`.

In offset form, with `d = n - m` (so `1 ≤ d ≤ n-1`):

    R(n) = ∑_{d=1}^{n-1} (1/d) · 𝟙[Rough (n-d) d]

i.e. Chojecki's `f(n) = ∑_{a<n} 𝟙[P⁻(n-a) > a] / a` on the Erdős 460
forum thread (least prime factor `P⁻(m) > d`, with `m = 1` counted rough).

## What is already proved (do not redo)

- Proper-only: `proper_mean` (prefix sum of `properWeight` is `O(N)`,
  uniformly over admissible families containing `roughSet n`) and
  `greedy_proper_not_tendsto` (`properWeight` does **not** tend to `+∞`
  along any greedy sequence). Lean-certified on main.
- Oscillation (`Oscillation.lean`): `properWeight` is unbounded above on
  a progression (factorial inputs), so the proper part oscillates.
- Density-one rough divergence — WRITTEN ONLY
  (`research/RoughDensityDivergence.md`, Dec 6, not Lean-checked):
  for every fixed `T`, `(1/N) #{n ≤ N : R(n) ≤ T} → 0`.
  Hence `R(n) → ∞` in natural density, and so does the full sum.
  This does **not** rule out a sparse infinite exceptional sequence
  with `R(n)` bounded, and cannot be promoted to pointwise divergence.

## L1 — the exact target

    L1 : Tendsto (fun n ↦ weight n (roughSet n)) atTop atTop

i.e. `∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, R(n) ≥ C`.
Equivalently (all terms nonneg): `R(n) → ∞` pointwise.

## Logical position of L1 (direction matters)

- `roughSet n ⊆ A` for every greedy `A` (`rough_forced`), and all terms
  are nonneg, so `R(n) ≤ S(n) := weight n (A n)`.
  **L1 ⇒ full truncated divergence** `S(n) → ∞`. L1 is a *sufficient*
  condition (Chojecki's route), **not** an equivalent one: if `R(n)`
  stays bounded on a sparse sequence, `S(n)` could still diverge there
  via the proper part (which is unbounded above on a progression).
  A falsification of L1 therefore does **not** falsify Erdős 460
  itself; it kills the rough-only route and forces the full problem
  onto the proper part on the exceptional sequence.
- Conversely the proper part alone cannot give `S(n) → ∞` pointwise
  either (it has a limiting law with finite mean — written only,
  `research/ProperLimitingLaw.md`): a proof of the full statement
  needs `R + P → ∞` jointly, and L1 is the cleanest single route.

## Structural decomposition (exact, elementary — the sweep's backbone)

For `m > 1` with `m < n/2`: `d = n - m > m ≥ P⁻(m)`, so `m` is never
rough. Hence, exactly,

    R(n) = 1/(n-1)  +  ∑_{n/2 < m < n, Rough m (n-m)} 1/(n-m)

(the `1/(n-1)` term is `m = 1`). Only the upper half of `[1, n)` can
contribute.

Split at `d = √n` (with `d = n - m`):
- `d < √n`: `m` near `n`; roughness is a sieve condition with cutoff `d`.
  Expected mass `∑_{d<√n} a_d / d`, `a_d = ∏_{p≤d}(1-1/p) ~ e^{-γ}/log d`,
  i.e. `~ e^{-γ} log log n`. This is the *only* potentially divergent
  part.
- `d ≥ √n`: if `m` is composite then `P⁻(m) ≤ √m ≤ √n ≤ d`, so `m` is
  not rough. Rough `m` in this range are exactly the primes
  `p ∈ (n/2, n)` (plus `m = 1`, already counted). Their total is
  `∑_{p prime, n/2 < p < n} 1/(n-p)`, which is `O(1)` in expectation
  (`∑_k 1/(k log n) ~ 1` over the `~n/log n` primes, distances
  `~ k log n`).

So L1 stands or falls on the small-offset part `d < √n`:
**can the offsets `d ≤ √n` be killed simultaneously, for infinitely
many `n`, by congruences `p ∣ n - d` for some `p ≤ d`?**
Killing `d ≤ D` by the cheap choice `n ≡ 0 (mod p)` for all `p ≤ D`
(pick `p ∣ d`) needs `n` a multiple of the primorial `∏_{p≤D} p ~ e^D`,
so `D ≲ log n` — negligible against `√n`. Any falsification must use
a genuine covering system for `[2, D]` with `D ≫ log n`, whose CRT
modulus `∏ p` is `≫ n` and whose residue must compress back to `n`
itself. That compression is exactly the obstruction isolated in
`research/GlobalCRTObstruction.md` (§4, CRT-height): a saturated
slab forces `log Q_k ≥ c'' (log n)^{Aκ}`, i.e. the CRT encoding of
`n` is far larger than `n`. The R-sweep tests whether any such
compression is ever realised at computable scales.

## Known blockers (Li, arXiv:2606.17955)

Pointwise `R(n) → ∞` is blocked by the two obstructions Li names:
(i) the shifted-prime second moment for `d > √(2N)`;
(ii) finite-`u` rough correlations.
The density-one proof sidesteps both (profinite model + transfer).
Any Lean proof of L1 must name which obstruction it removes, with proof.
No such removal is claimed here.

## Falsification criterion (exact)

L1 is falsified iff there exist `C : ℝ` and an infinite sequence
`n_k → ∞` with `R(n_k) ≤ C` for all `k`. A single finite computation
never falsifies L1; it can only exhibit a candidate sequence (e.g.
primorial multiples) whose `R`-values stay flat while `log log n`
grows, plus the covering/CRT data that would make the pattern continue.
A certified falsification would be a Lean theorem
`∃ C, ∀ K, ∃ n ≥ K, R(n) ≤ C` — i.e. `¬ Tendsto R atTop atTop` —
proved from an explicit construction, not from a finite table.

## Deliverable rule for L1 (Sven, Dec 9/10 refinement)

- A full proof of L1 (exit 0, zero sorry, standard axioms, exact
  statement match) would be a solved-conjecture deliverable — but it
  is **not** a Palomar submission on its own: there is no fc 460.lean
  upstream, and L1 is a sufficient route, not the full 460 statement.
- A Lean-certified **reduction** (e.g. L1 follows from a named,
  precisely stated missing analytic lemma) or a Lean-certified
  **falsification** (`¬ Tendsto R …`, explicit bounded sequence) is
  a legitimate deliverable, provided it is explicitly labelled as a
  reduction / falsification in the PR title, description, and file
  headers — never as a solved conjecture, never submitted to Palomar.
- Nothing ships (no repo PR, no fork staging) until certified.

## Dec 12 step: exact kill length / next-prime escape (Lean-certified)

`research/RoughL1Reduction.lean` now builds (exit 0, `-DwarningAsError`,
12 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}) and adds:
if every prime `< q` divides `n`, `q` prime, `q ∤ n`, `q < n`, `n-q ≠ 1`,
then offset `q` is rough (`next_prime_escape`), the initial killed segment
is exactly `2 ≤ d < q` (`kill_length_exact`), and `q^2 < n` gives the
selected-offset floor `T(n) ≥ 1/q` (`truncWeight_ge_escape`).
Killed route: extending the primorial kill past the next prime — impossible,
exactly. Not divergence: `1/q → 0` along primorials. Flip lemma unchanged:
uniform `T(n) → ∞` (equivalently defeating APR/BV-scale correlations at
small offsets), or a bounded-`T` sequence via a covering system with
CRT height ≫ log n. Checker: `research/check_rough_l1.py` (exact Fractions,
positive/falsifier/boundary, passes `python3` and `python3 -O`).
