# Erdős 460 — Mira 1201 method raced inside exact primorials

Labels: PURE = Lean exit 0, standard axioms, zero sorry.
COMPUTATIONAL = exact finite replay (float logs labelled).
WRITTEN/OPEN = not proved. No resolution claimed.

## Source method (not ours)

Mira Leung, Erdős 1201, Palomar `PALOMAR-2026-12-12-000012`
(registered 2026-12-12, commit `c1c94d8`): for every eps, eta > 0 some
fixed window length finds a prime factor > n^(1-eps) on a set of lower
density >= 1-eta. Assembly (`Ws54Assembly.lean`) keeps two jobs apart:
a bad window has zero short-window average (`multAvg_gGood_eq_zero_of_mem_BadDyadic`),
the long-window average is positive, and a variance bound
(`card_S_bad_le`) limits how many windows can be bad. It is a density
theorem: it can miss every exact primorial. Clone inherits the plan,
never the status.

## Clone: windows inside one primorial

Fix n = P(Y). Windows are dyadic shells (A, 2A] in the middle band
Y < a < sqrt(n) — averaging over shells of ONE endpoint, never over
endpoints. Normalized shell quantities:

    X_j = (log A) * w_j        w_j = selected weight in shell
    Z_j = (log A) * capped_j   capped at T = sqrt(log Y), least assignment

Jobs, separated:
- (S) short/bad shell: Z_j <= mu/2 (analogue of short average zero).
- (L) long window: mean of Z_j over a scale block >= mu > 0. OPEN.
- (V) variance: sum (Z_j - mu)^2 <= V caps bad shells (PURE assembly).

Scale blocks matter: capped total = sum_j Z_j / log A_j, so a plain
shell mean is the wrong long average. Restrict to blocks of shells with
log A comparable (j in [2^k, 2^(k+1)]): within a block weights 1/log A
are comparable, block contribution is ~ mean(Z)/ln 2, and there are
~log Y blocks. (L) on a positive fraction of blocks is exactly the
capped-share lemma sum_a min(H_a, sqrt(log Y)/a) >= c log Y, hence
M(Y) >= c sqrt(log Y). The variance job does not create the mean.

## What is PURE here (`MiraWindowsCore.lean`, 4.36.0, exit 0)

- `bad_count_mul_le_varSum`: #bad * (mu/2)^2 <= varSum (Chebyshev job).
- `good_fraction_of_mean`: bounded charges + mean >= mu force
  2*C*#good >= J*mu. In the shell clone every normalized charge is
  capped by the shell upper bound, so boundedness + (L) already give a
  positive good fraction — variance is redundant, not the gate.
- `share_forces_middle`: per-shell capped <= T*w_j sums to
  capped total <= T*M(Y); (L) then forces M(Y) large.
- Controls: constant charge (0 bad); half-zero/half-2mu falsifier
  (variance = J*mu^2, half bad — variance O(J) alone forces nothing);
  boundary x = mu/2; all-zero falsifier (variance 0, all bad — (L)
  cannot be dropped).
Axioms subset of [propext, Classical.choice, Quot.sound], zero sorry.

## COMPUTATIONAL shell statistics (`check_mira_windows.py`)

PASS under `python3` and `python3 -O`; controls n=8,16 select {1,3,5},
n=10 selects {1,3}, n=2 selects {1}; half-bad and zero-mean assembly
controls. Full shells only (partial top shell excluded).

| Y | shells | mean X | var X | bad X | mean Z | var Z | bad Z | M(Y) | capped/logY |
|---|---|---|---|---|---|---|---|---|---|
| 19 | 6 | 0.489 | 0.0005 | 0 | 0.148 | 0.0051 | 1 | 0.747 | 0.086 |
| 23 | 8 | 0.509 | 0.0018 | 0 | 0.208 | 0.0058 | 2 | 0.871 | 0.103 |
| 29 | 11 | 0.509 | 0.0012 | 0 | 0.198 | 0.0050 | 1 | 0.966 | 0.117 |
| 31 | 13 | 0.508 | 0.0030 | 0 | 0.192 | 0.0055 | 2 | 1.048 | 0.110 |

Reading: normalized shell weight is strikingly concentrated
(mean ~0.51, variance ~0.001-0.003, zero bad shells in range), and
normalized capped charge has mean ~0.19-0.21 with a few bad shells.
Finite data only; shell count is small and no asymptotic claim follows.
Concentration is not the missing input — a proved positive long mean is.

## Exact wall / next flip

Prove (L): on a positive fraction of scale blocks inside P(Y),
mean normalized capped charge >= mu > 0 uniformly in Y — equivalently
capped share. Candidate inputs, in Mira order: long-window prime mass
in shells is positive by Mertens (standard, WRITTEN); a bad shell
forces rejected prime mass to be charged to blockers in arithmetic
progressions p = n (mod q); the missing variance/AP bound is a uniform
cap on that rejected mass per shell beyond Bombieri-Vinogradov level
(the APR gate). Falsifier: every assignment has block-mean Z -> 0 on
most blocks, which kills this route but not #460.
