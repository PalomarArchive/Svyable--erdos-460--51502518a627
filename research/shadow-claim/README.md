# Erdős #460 — claim-shadow height and claim-potential ledger

**Labels:** PURE (finite Lean identity, core-only, exit 0,
`-DwarningAsError`, standard axioms only) · CLAIM (candidate mechanism,
prior-art unaudited) · written (instantiation to #460) · computational
(checker) · conditional (next flip lemma, unproved).
**Not** a proof of divergence of `S(n)`. No Palomar / upstream claim.

## The new definition (candidate mechanism)

Read the anchored greedy process as a **prime-claim hypergraph scan**:
hyperedge `E_a` = prime divisors of `n-a`, scanned in increasing `a`;
initial claimed set = prime divisors of `n` (anchor offset `0`); `a` is
selected iff `E_a` is disjoint from everything claimed so far — the
hypergraph form of `gcd(n-a, n-b) = 1` for all earlier selected `b`
including `0` — and selecting `a` claims all primes of `E_a` forever.

Two quantities are defined against the **final** claimed set `C_Y`
(after scanning `a ≤ Y`), which is what makes the ledger exact rather
than arrival-time bookkeeping:

- **Shadow-cover height** `h_Y(a) = |E_a ∩ C_Y|`. Selected offsets have
  `h_Y(a) = |E_a|`; unselected offsets have `h_Y(a) ≥ 1`; the
  **over-cover excess** `h_Y(a) - 1` counts how many *extra* claimed
  primes block `a` beyond the first.
- **Claim potential** `Φ_Y = -∑_{p ∈ C_Y} log(1 - 1/p)`, so
  `δ_Y = e^{-Φ_Y} = ∏_{p ∈ C_Y} (1 - 1/p)` is the predicted surviving
  density. In Lean the weight is abstract (`w : Nat → Nat`) so the
  increment identity is exact and core-only.
- **Occurrence count** `occ_Y(p) = #{a ≤ Y : p ∣ n-a}`.

## Exact theorem proved in Lean (`ShadowClaim.lean`, core-only)

For an abstract scan of duplicate-free hyperedges from a duplicate-free
initial claimed list, with `C` the final claimed list:

1. **`shadow_excess_identity`** —
   `∑_{unselected E} (height C E - 1) + ∑_{selected E} |E| + #unselected
    = ∑_{p ∈ C} occ p Es`.
2. **`potential_identity`** — final potential = initial potential +
   sum of selected hyperedge weights, for any abstract weight `w`.
3. **`selected_pairwise_disjoint`** — selected hyperedges are pairwise
   disjoint (each prime is claimed at most once).
4. **`unselected_meets_claimed`** — every unselected hyperedge meets
   the final claimed set (height at least 1).
5. **`unselected_le_occ_sum`** — `#unselected ≤ ∑_{p ∈ C} occ p Es`.

Axioms: subsets of `{propext, Classical.choice, Quot.sound}` only;
zero `sorry`/`admit`/`native_decide`/custom axioms. Pinned toolchain
`leanprover/lean4:v4.36.0` (repo `lean-toolchain`), no Mathlib import.

The instantiation equivalence (hypergraph scan = gcd greedy) is
**written + computational** (checker cross-verifies against the gcd
definition), not formalised in Lean. The reciprocal-weighted form
`∑_{a≤Y} h_Y(a)/a = ∑_{p∈C_Y} R_p(Y)`,
`R_p(Y) = ∑_{a≤Y, p∣n-a} 1/a`, is likewise written, not Lean-checked.

## Why this formulation (attack shape)

Rearranging the reciprocal identity gives
`S_Y = H_Y + ExcRecip_Y + ∑_{selected a} |E_a|/a - ∑_{p∈C_Y} R_p(Y)`,
where `ExcRecip_Y = ∑_{unselected a} (h_Y(a)-1)/a`.
Heuristically `R_p(Y) ≈ (log Y)/p` and
`ExcRecip_Y ≈ (∑_{p∈C_Y} 1/p - 1 + δ_Y) log Y`, so the two large terms
cancel down to `S_Y ≈ δ_Y log Y`. The ledger isolates exactly where
the analysis must go: **either the potential stays moderate
(`δ_Y` not too small) and equidistribution of shadow heights gives
`S_Y ≳ δ_Y log Y`, or the potential grows, and each unit of potential
growth is a batch of newly claimed primes whose earlier residue-class
offsets must have been blocked — i.e. paid for in excess.** The finite
identity is the exact bookkeeping that prevents double-counting either
side; it does not by itself bound any of the analytic terms.

## Computational evidence (`check_shadow_claim.py`)

Identity, potential, disjointness, and gcd-greedy agreement verified
exactly (rational arithmetic) for, among others:

| n | Y | selected | claimed | excess | S_Y | Φ_Y | e^{-Φ_Y} | ∑_{C}1/p | ExcRecip_Y | H_Y |
|---|---|---|---|---|---|---|---|---|---|---|
| 30 | 29 | 8 | 10 | 12 | 1.500 | 1.845 | 0.158 | 1.533 | 1.613 | 3.962 |
| 100 | 99 | 22 | 25 | 69 | 1.960 | 2.118 | 0.120 | 1.803 | 3.294 | 5.177 |
| 30030 | 10000 | 1014 | 1052 | 11067 | 1.950 | 2.367 | 0.094 | 2.051 | 8.123 | 9.788 |
| 510510 | 5000 | 482 | 597 | 6281 | 1.835 | 2.518 | 0.081 | 2.202 | 10.926 | 9.095 |

### Falsifier controls (checker asserts these fail, with explicit guards)

1. Identity with excess omitted: breaks at `n=30` (`28 ≠ 40`).
2. Naive threshold `∑_{claimed p} 1/p < 1`: false at `n=30030, Y=10000`
   (`2.051 > 1`) — the `(1 - ∑1/p) log Y` route is dead; potential
   `Φ` / density `δ_Y` is the right normalisation, not `∑1/p`.
3. `ExcRecip_Y ≤ H_Y`: false at primorial `n=510510, Y=5000`
   (`10.926 > 9.095`) — excess is **not** `o(H_Y)` uniformly; it must be
   kept on the ledger and cancelled against `∑ R_p`, not bounded away.
4. Duplicate claimed list `[2,2]` with hyperedge `[2]`: identity
   breaks (`1 ≠ 2`) — the duplicate-free hypothesis is load-bearing.

Boundary controls: empty scan, empty hyperedge (`n-a=1`, e.g. `n=2,
Y=1`), two empty hyperedges, `Y=1` (`a=1` always selected), prime
`n=101`, `n=3`.

## What is NOT proved / exact wall / next flip lemma

Not proved: divergence of `S(n)` for every `n`; any equidistribution
or sieve lower bound; the reciprocal identity in Lean; the
instantiation equivalence in Lean; novelty (prior-art unaudited —
owner/claim formulations exist in this repo; the final-claimed-set
shadow height + excess ledger + potential normalisation as one exact
identity is the candidate new packaging).

**Exact wall.** Claimed primes can be as adversarial as a primorial
anchor plus the `a=1` batch (`p ∣ n-1`), giving `∑_{C}1/p > 2` and
`ExcRecip_Y > H_Y` at the scales above, while `δ_Y ≈ 0.08–0.09` stays
moderate. Counting alone cannot distinguish "survivors equidistribute
at density `δ_Y`" from a CRT-arranged `n` whose early shells are
survivor-poor; that is the short-interval/primorial wall in ledger
form. The capped-share/excess route already known false is **not**
revived here: excess is never capped, it is cancelled exactly.

**Next flip lemma (conditional, unproved).** One-sided shadow-height
equidistribution: there are absolute `c, C > 0` such that for all
`n` and `Y < n`,
`ExcRecip_Y ≥ (∑_{p∈C_Y} 1/p - 1 - δ_Y) log Y - C·Φ_Y - C`,
equivalently (via the ledger and `R_p(Y) ≤ (log Y)/p + O(1/p) +
O(1/τ(p))`, `τ(p)` = claiming offset) `S_Y ≥ c·δ_Y·log Y - O(Φ_Y)`.
Since `Φ_Y ≤ log log n + O(1)` always (claimed primes are distinct),
this would give `S_Y → ∞` along `Y = n^θ` uniformly in `n` — i.e. it
is exactly as hard as the pointwise problem, now isolated as a single
one-sided excess lower bound with the finite bookkeeping already
certified. Data check: at `n=30030, Y=10000` the stated RHS without
the `O(Φ_Y)` allowance is `≈9.37` vs `ExcRecip_Y = 8.12`, so the
allowance (or a sharper `R_p` bound) is genuinely needed; at
`n=510510, Y=5000` it holds outright (`10.93 ≥ 10.20`).

## Reproduce

```sh
python3 research/shadow-claim/check_shadow_claim.py
python3 -O research/shadow-claim/check_shadow_claim.py
python3 research/shadow-claim/check_shadow_claim.py --lean   # needs pinned lean on PATH
lean -DwarningAsError=true research/shadow-claim/ShadowClaim.lean
```
