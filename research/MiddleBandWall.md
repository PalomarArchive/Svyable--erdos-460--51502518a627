# Erdős #460 — middle band: first block, owner capacity, CRT tradeoff

2026-12-11. Labels: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN = human proof / cited classical input, not Lean-checked.
COMPUTATIONAL = exact finite replay. OPEN = not proved.
No resolution, novelty, merge, or submission is claimed.

Base: main `2dd20eeff17a6455433680dd3c74eb99b758ef57`, Lean 4.36.0.
PR #43 head has moved past the pinned `4615315` (live head checked
2026-12-11: `72e67ff`); PR #44 head `4f6aea1` as pinned. Neither branch
is overwritten here. This note attacks items 11–16, 21–25, 31–35 of the
middle-band prompt and returns one exact obstruction, one killed route,
and a Lean-certified finite core.

## 1. Shell pricing of the middle (11–16) — WRITTEN, citing PR #43

PR #43's written Selberg shell bound: any pairwise-coprime selection
costs `O(1/log A)` on a dyadic shell `(A, 2A]`, uniformly in `n`.
The block `(Y^j, Y^{j+1}]` contains `log2(Y)` dyadic shells, each
`O(1/(j log Y))`, so block `j` costs `O(1/j)`. The middle
`(Y, sqrt(n))` for primorial `n = P(Y)` has
`J ~ log(sqrt(n))/log(Y) ~ Y/(2 log Y)` blocks, hence the shell bound
prices the whole middle at `O(log Y) = O(log log n)` and no better:
`sum_{j<=J} 1/j ~ log J ~ log Y`. Discarding a fixed-power tail
`a >= n^theta` leaves `O_theta(1)` (PR #43), so the entire difficulty
is blocks `1 <= j <= J` with harmonic block prices. No choice of
growing cutoffs makes `sum 1/j` converge; a stronger per-block bound
for primorial/CRT starts, or a pointwise lower bound, is required.
The first block `(Y, Y^2]` alone costs `O(1)` by the same bound, so
item 15's candidate budget is true as an upper bound and useless as a
closing step: the sum over blocks is the obstacle.

## 2. First block classification and owners (21–25, 31–35) — PURE core

For primorial `n = P(Y)`, an accepted offset `a > Y` is `Y`-rough
(every prime divisor `> Y`), because a prime divisor `<= Y` divides
`n` and anchor coprimality forbids it dividing `a`'s mark complement;
equivalently `gcd(a, n) = 1`.

**Theorem (PURE, `MiddleBandWallCore.lean`).**
1. `rough_le_sq_prime`: a `Y`-rough offset in `(Y, Y^2]` is prime.
   Boundary sharp: `49` is `5`-rough, composite, and `49 > 5^2`.
2. `rejected_prime_has_owner`: a rejected prime offset `p` in the
   anchored greedy (anchor-coprime, rough mark — both supplied by
   primorial starts) has an earlier selected owner `c < p` and a
   blocking prime `ell` with `Y < ell < p`, `ell | n - p`,
   `ell | n - c`, `ell | p - c`. In particular `p = n (mod ell)` and
   `c = n (mod ell)`.
3. `active_prime_unique`: one prime divides at most one selected
   mark. Call such an `ell` *active*, with its unique owner.
4. `crt_cost_owner_one`: distinct primes active for owner `1` have
   product dividing `n - 1`, hence `n >= prod + 1`.

Second window (21–24): for `Y >= 7`, rough offsets in `(2q, 3q]`
(`q` the least prime `> Y`, so `q < 2Y` by Bertrand and `3q <= Y^2`)
are prime by (1), and acceptance is exactly the owner rule in (2):
prime `p` is accepted iff no active `ell in (Y, p)` has
`p = n (mod ell)`. There is no exceptional acceptance at `2q + 1`:
if rough it is prime and the same rule decides it; if not rough the
anchor rejects it. Prescribing acceptance in the second window by
CRT (25) is therefore prescribing which primes `ell <= 3q` are active
and with which owner residue `n mod ell` — priced in §4.

Exact rejected-mass decomposition (31–33): with
`S(ell) = sum_{p in (ell, Y^2], p prime, p = n (mod ell)} 1/p`,

    blocked mass in (Y, Y^2]  <=  sum_{active ell in (Y, Y^2]} S(ell),

because every blocked prime has at least one active witness `ell`
by (2), and witnesses are counted with multiplicity on the right.
Overlaps are real, so unique-blocker charging is false (39):
COMPUTATIONAL, primorial `Y = 20`, prime offset `107` has two
witnesses, `ell = 53` with owner `1` and `ell = 23` with owner `61`.
Total prime mass in `(Y, Y^2]` is `log 2 + o(1)` (Mertens, cited), so

    accepted mass in (Y, Y^2] >= log 2 + o(1) - sum_{active ell} S(ell).

## 3. The exact obstruction (34–35): active prime-AP reciprocal mass

**Missing lemma (APR).** There exists `eps > 0` such that for all
large `Y`, along primorial starts `n = P(Y)`,

    sum_{active ell in (Y, Y^2]} S(ell) <= log 2 - eps.

APR would give first-block accepted mass `>= eps`, killing any
primorial sequence with middle weight `o(1)` in the first block
(it would not by itself prove divergence or bound later blocks).
Data (COMPUTATIONAL, exact fractions, `check_middle_band_wall.py`):
accepted mass `0.594–0.604` and blocked mass `0.053–0.084` for
`Y = 20..150`, total mass approaching `log 2 = 0.693`. APR is
consistent with data with wide margin; the pair sum on the right is
expected to tend to `integral_1^2 (log(2/u))/u du = (log 2)^2/2
= 0.240`, since `S(ell)` is expected to be
`(1/ell) log(2 log Y / log ell)`.

Why standard inputs do not prove APR (WRITTEN, cited classical
theorems): the moduli `ell in (Y, Y^2]` lie entirely beyond the
Bombieri–Vinogradov level `x^{1/2} = Y` for `x = Y^2`.
Brun–Titchmarsh dyadically: on shell `(A, 2A]`,
`pi(2A; ell, r) <= 4A/((ell-1) log(2A/ell))`, so shell mass is
`<= 4/((ell-1) log(2A/ell))`; summing shells `A = ell/2, ell, 2ell,
...` gives `S(ell) = O(log log Y / ell)` — the harmonic sum over
shells near the modulus loses exactly a `log log Y` factor against
the expected `O(1/ell)`, and APR via this route is only
`O(log log Y)`. Barban–Davenport–Halberstam variance
`sum_{ell <= x} sum_a |psi(x; ell, a) - x/phi(ell)|^2 << x log x`
with Cauchy over `~x/log x` moduli gives pair-count error `O(x)`
against main term `O(x/log x)`: also insufficient. A proof of APR
needs an average over active `ell` with the special residue
`n mod ell` beyond BV level, or a new owner-side argument; per-owner
uniform budget (34) is false as stated without the active-`ell`
uniqueness, since one owner can carry `~Y/log Y` active primes
(product constraint `prod ell <= n`), and only summing over active
`ell` once — using (3) — keeps the capacity at `sum 1/ell ~ log 2`
scale. Anchor-owned versus mark-owned costs (35) split exactly by
owner `c = 1` versus `c > 1` in (2); both are charged to active
`ell`, not to owners.

## 4. Killed route: owner-1 CRT activation (18–20, 25–30)

**Theorem (PURE cost + WRITTEN corollary).** If every prime
`ell in (Y, Z]` is active for owner `1`, then
`n >= 1 + prod_{Y < ell <= Z} ell`, so
`log n >= theta(Z) - theta(Y) ~ Z - Y` (PNT, cited) and
`log log n >= log(Z - Y) + o(1)`. The same product argument for a
general owner `c` gives `sum_{ell active for c} log ell < log n`.

Consequence: blocking the first block by owner-1 CRT (`Z = Y^2`)
saves at most `log 2 + o(1)` of mass while forcing
`log log n >= 2 log Y + o(1)`, double the primorial scale
`log log P(Y) ~ log Y`, and expanding the middle range to
`sqrt(n)`. The shell upper bound on the remaining middle is
`O(log log n)`, so this route cannot certify an `O(1)` middle:
the modulus cost is paid in exactly the currency (`log log n`)
that prices the middle. Any bounded-middle construction must
activate blocking primes through many owners with total
`sum log ell` per owner `< log n` while keeping `log log n`
comparable to `log Y`, i.e. it must beat the tradeoff above, not
merely prescribe more residues. Likewise `n = t P(Y)` (18) is not
easier than the primorial for this route: extra CRT conditions on
`t` are exactly active-prime prescriptions and pay the same cost.

## 5. Verification

- `lean -DwarningAsError=true MiddleBandWallCore.lean` (Lean 4.36.0,
  core-only): exit 0, zero sorry; `#print axioms` for the four
  headline theorems: subsets of `[propext, Classical.choice,
  Quot.sound]`. Positive/falsifier/boundary controls in-file
  (`7` prime via classification; `25` not rough/not prime; `49`
  rough composite beyond `Y^2`; CRT cost `7,11 -> n >= 78`).
- `python3 check_middle_band_wall.py` and `python3 -O ...`: PASS.
  Explicit raises, no `assert`. Direct greedy vs active-prime method
  agree exactly at `Y = 7` (count and Fraction mass); window controls
  `n = 8, 16` select `{1,3,5}` through offset 5, `n = 10` falsifier
  selects `{1,3}`; boundary `n = 2` selects `{1}`.
- Independent re-derivation: first-block masses recomputed by the
  active-prime scan above; overlap witness `Y=20, p=107` checked by
  direct congruences `107 = 1 (mod 53)`, `107 = 61 (mod 23)`,
  `P(20) = 1 (mod 53)`, `P(20) = 61 (mod 23)`.

## 6. What remains — next unavoidable obligation

Either prove APR (active prime-AP reciprocal mass `<= log 2 - eps`
along primorials) by an average beyond BV level or a new owner
argument — this kills `o(1)` first-block primorial suppression and
is the cheapest decisive lemma in blocks 11–35 — or construct
`n_j -> infinity` with middle weight `<= C` beating the §4 tradeoff
(many-owner activation, `log log n_j = O(log Y_j)`), or prove the
pointwise lower bound `W_n -> infinity` directly. Shell pricing,
finite computation, density-one, and owner-1 CRT prescription do
not close the middle band.
