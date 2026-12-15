# Erdős #460 — E2 delay vs APR iteration: charge dies, correlation is the gate

2026-12-11. Labels: PURE = Lean exit 0, standard axioms, zero sorry
(`E2AprCore.lean`, core-only 4.36.0). WRITTEN = human proof / cited
classical input, not Lean-checked. COMPUTATIONAL = exact finite replay
(`check_e2_apr.py`, Fractions, PASS under `python3` and `python3 -O`).
CONDITIONAL = named hypothesis, not proved. OPEN = not proved.
No resolution, novelty, merge, or submission is claimed.
Base: main `11102288b8d9ca653de02710142dd96da0c94c44`.
Builds on PR #50 (first-block APR obstruction), PR #51 (E2 flip,
P2 consecutive cofactors), PR #53 (bridge-back: P1/P2/P3/N1/N2).
Context pins: Y=37 middle > 1 (constant-1 falsified), Y=47 middle
≈ 1.266 (prior passes, not recomputed here).

## Verdict

Three exact moves. (1) **P1 is solved structurally** (WRITTEN + PURE
core): block-`j` rough offsets have `Ω(a) ≤ j`, rejected rough offsets
have a witness `Y < ell < a`, and the charge identity iterates — but
(2) **charge-only APR iteration is KILLED**: the margin `mu_j - Q_j`
is already `< 1/20` at `Y=31, j=2` and negative in the truncated
third block, because overlaps `Q_j - B_j` are the same size as `A_j`.
APR must be replaced by its Bonferroni/Poisson form. (3) In that form
**E2 delay helps the positive side**: active mass
`Phi_j ≤ log(j+1) + o(1)` trivially (Mertens), inactive/delayed mass
only lowers `Phi_j`, and Poisson survivors are `≈ mu_j e^{-Phi_j} ≥ c/j`
regardless of delay. Bounded middle therefore cannot be bought by
delayed acquisition in the block iteration; it requires
**anti-Poisson residue correlation** of active primes — exactly the
P3/N2 gate of PR #53, now with a measurable defect statistic.
Data: `A_j * j ≈ 0.59, 0.60` at `j=1,2` for `Y=23,29,31`, defect
`D_j = A_j / (mu_j e^{-Phi_j}) ≈ 1.2–1.4`, not tending to 0.

## 1. Block-j classification (P1) — WRITTEN, PURE core

Primorial `n = P(Y)`, anchored greedy, owner `a(p)`, block
`R_j = {a : Y^j < a ≤ Y^(j+1), gcd(a,n)=1}` (equivalently `Y`-rough),
`mu_j = Σ_{R_j} 1/a`, `A_j` accepted mass, `B_j = mu_j - A_j`.
Active primes at block `j`: `Y < ell ≤ Y^(j+1)`, `a(ell) ≤ Y^(j+1)`;
`S_j(ell) = Σ_{a∈R_j, a≡n (mod ell)} 1/a`, charge `Q_j = Σ_active S_j(ell)`,
`Phi_j = Σ_active 1/ell`, inactive `I_j = Σ_{Y<ell≤Y^(j+1)} 1/ell - Phi_j`.

- `Ω(a) ≤ j` for `a ∈ R_j`: each prime factor `> Y`, product `≤ Y^(j+1)`
  (PURE `factor_count_le`; boundary `49` sharp). `j=1` recovers PR #50
  primality; `j≥2` semiprimes enter with bounded multiplicity.
- Rejected `a ∈ R_j` has a witness prime `ell | n-a` with owner
  `c = a(ell) < a`; `ell ≤ Y` would divide `n` and `a`, impossible, and
  `c = 0` would give `ell | a` and `ell | n`, also impossible; hence
  `0 < c < a`, `ell | a-c`, `Y < ell < a` (PURE `witness_between`).
  So every blocked rough offset is charged by an active prime:
  `B_j ≤ Q_j`, i.e. `A_j ≥ mu_j - Q_j` (charge APR, PR #50 form).
- E2 face (PR #51 P2, PURE `cofactor_witness`): `ell` inactive at
  block `j` means every hit `h = r + s·ell ≤ Y^(j+1)` is rejected, so
  each consecutive cofactor `M-s` (`M = floor(n/ell)`) carries a prime
  factor `q ≠ ell` with `a(q) < h` (or seed `q | n`). Delay is a
  covering of `≈ Y^(j+1)/ell` consecutive cofactors by early-owned
  primes. Naive counting cannot exclude it: seed primes `≤ Y` already
  cover density `1 - e^{-γ}/log Y`, and `C` consecutive cofactors are
  typically all covered for `C = (log log n)^{1/4}` — E2 is typical
  (harmonic fraction `a(p) > 5p` is `0.55–0.65` in uncensored dyadic
  ranges at `Y=31`, COMPUTATIONAL), so no rarity argument exists.

## 2. Charge-only APR iteration is killed — COMPUTATIONAL + WRITTEN

With witness multiplicity `m(a)` on `R_j`, `Q_j = Σ m(a)/a`,
`Q2_j = Σ C(m(a),2)/a`, `Q3_j = Σ C(m(a),3)/a`. Bonferroni pointwise
(PURE `bonferroni_pointwise`, slack `(m-1)(m-2)(m-3)/6`) gives
`B_j + Q2_j ≤ Q_j + Q3_j`, hence `A_j ≥ mu_j - Q_j + Q2_j - Q3_j`
(PURE `accepted_ge_bonferroni`). Charge APR drops `Q2,Q3`; the overlap
`Q_j - B_j` is not small:

| Y | j | mu | A | A·j | Q/mu | mu−Q | Bonf. bound | Phi | I |
|---|---|---|---|---|---|---|---|---|---|
| 23 | 1 | 0.606 | 0.554 | 0.554 | 0.494 | 0.306 | 0.349 | 0.383 | 0.222 |
| 23 | 2 | 0.503 | 0.300 | 0.601 | 0.891 | 0.055 | 0.158 | 0.784 | 0.221 |
| 29 | 1 | 0.641 | 0.587 | 0.587 | 0.626 | 0.240 | 0.329 | 0.399 | 0.242 |
| 29 | 2 | 0.524 | 0.299 | 0.598 | 0.897 | 0.054 | 0.180 | 0.825 | 0.216 |
| 31 | 1 | 0.626 | 0.583 | 0.583 | 0.514 | 0.305 | 0.397 | 0.388 | 0.239 |
| 31 | 2 | 0.516 | 0.298 | 0.596 | 0.928 | 0.037 | 0.180 | 0.830 | 0.199 |
| 31 | 3* | 0.415 | 0.166 | 0.499 | 1.140 | −0.058 | 0.089 | 1.082 | 0.179 |

`*` truncated at `sqrt(n)` (full block ends at `Y^4 > sqrt(n)`).
Exact Fractions in checker; falsifier controls assert
`mu_2 - Q_2 < 1/20` at `Y=31` (charge APR with `eps_j = c/j`, `c=1/10`,
already false) and `Q_3* > mu_3*`. WRITTEN reason it must keep dying:
heuristically `S_j(ell) ≈ mu_j/ell`, so `Q_j ≈ mu_j·Phi_j` with
`Phi_j → log j + O(1)` (see §3), i.e. `Q_j/mu_j → ∞` logarithmically;
any fixed-margin charge APR is false for large `j`. The union bound
is the wrong iteration; inclusion–exclusion (Bonferroni at depth
`≈ Phi_j`, i.e. sieve weights) is the right one. This kills the
naive reading of PR #53's `APR_j` and replaces it below.

## 3. Poisson form: delay helps, correlation is the gate — WRITTEN

Cited inputs (not Lean): Mertens
`Σ_{Y<ell≤Y^(j+1)} 1/ell = log(j+1) + o(1)`; Buchstab
`mu_j → ∫_j^{j+1} ω(u) du → e^{-γ} ≈ 0.562` (`mu_1 → log 2`).
Hence `Phi_j ≤ log(j+1) + o(1)` **unconditionally**, and inactive
mass `I_j ≥ 0` only decreases `Phi_j` (PURE `active_le_total`).
If active residues `n mod ell` sieved `R_j` independently, survivors
would be `A_j ≈ mu_j ∏_active (1 - 1/ell) ≈ mu_j e^{-Phi_j} ≥ c/j`
with `c ≈ e^{-γ}/e^{o(1)}` — even at `I_j = 0` (no E2 delay at all).
Dyadic grouping (PURE `dyadic_group`) turns `A_j ≥ c/j` over
`j ≤ J ≈ Y/(2 log Y)` blocks into middle mass `≥ c log J ≈ c log Y
≈ c log log n`: divergence along primorials. Contrapositively,
bounded middle along primorials forces the **correlation defect**
`D_j := A_j / (mu_j e^{-Phi_j})` to satisfy `Σ_j D_j e^{-Phi_j} mu_j
≤ C`, in particular `D_j → 0` on a subsequence of blocks of positive
log-density — active residues must kill survivors at a rate beating
independent sieving by a factor tending to 0. Delay cannot do this:
increasing `I_j` increases `e^{-Phi_j}`. E2's exceptional mass in the
shell formulation (PR #51) is, in block language, charge shifted to
later blocks, where `Phi` is larger anyway; it is not a bounded-middle
mechanism. The bounded-middle mechanism, if any, is adversarial
correlation between the active set and residues `n mod ell`
(CRT compression, PR #52/#55/#60 owner-budget walls show correlation
is constructible on primorial multiples; exact primorials are the
rigid case), or failure of `mu_j`/`S_j(ell) ≈ mu_j/ell`
equidistribution beyond BV level — P3/N2 exactly.

**Exact remaining lemma (NL-APR-iter).** There is `c > 0` such that
for all large `Y` and all full blocks `1 ≤ j ≤ J(Y)`,
`A_j ≥ c/j` along `n = P(Y)`; equivalently (modulo the cited
Mertens/Buchstab inputs and Bonferroni/sieve-weight bookkeeping)
`D_j ≥ c' > 0` uniformly. NL-APR-iter ⇒ primorial divergence
(WRITTEN composition above); its failure with summable `A_j` is
necessary for bounded primorial middle. It does not by itself settle
arbitrary `n` (PR #53 P2 transfer still OPEN), and no proof is claimed:
the active-sieve lower bound is at sieve parameter
`u = log D / log z = 1/2` (level `D = Y^((j+1)/2)`, sifting limit
`z = Y^(j+1)`), below the linear-sieve limit `2` — the same
`κ = 1/2` cancellation as PR #51, now located precisely in `D_j`.

## 4. Verification

- `lean -DwarningAsError=true research/E2AprCore.lean` (4.36.0,
  core-only): exit 0, zero sorry; axioms of all seven headline
  theorems subsets of `[propext, Quot.sound]`. Controls in-file:
  positive (`Ω([7,7]) ≤ 2`, witness `11<13<107`, cofactor `3 | 18`),
  falsifier/boundary (`49 > 5^2`, Bonferroni at `m=4` strict),
  dyadic grouping instance.
- `python3 research/check_e2_apr.py` and `python3 -O …`: PASS, exact
  Fractions, explicit raises. Positive: `B≤Q`, Bonferroni, `Phi+I`,
  blocked⇒witness, `Ω(a)≤j` on full blocks, direct-gcd greedy =
  owner method at `Y=13` (independent re-derivation). Falsifier:
  charge margin `<1/20` at `Y=31,j=2`; `Q>mu` truncated `j=3`.
  Boundary: `49`, `n=10` offset `5` rejected (selected `{1,3}`).
- Independent re-derivation: table recomputed by witness-multiplicity
  moments (`Q,Q2,Q3` from `m(a)`), not by per-`ell` AP sums; the two
  routes agree on `Q` where both were run (`Y=23,29` full blocks).

Residual: NL-APR-iter / `D_j ≥ c'`, P2 transfer, P3/N2, N1 all OPEN.
This note kills charge-only APR iteration and E2-delay-as-mechanism,
solves P1 structurally, and pins the flip to active-residue
correlation. Nothing analytic is Lean-certified beyond the finite core.
