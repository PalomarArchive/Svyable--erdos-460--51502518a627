# Erdős #460 — inverse induction pyramid, owner-location

2026-12-11 22:28 CST. Sven: "pyramid proof", "inverse induction",
"prove it". Labels: PURE = Lean exit 0, standard axioms, zero
sorry. WRITTEN / COMPUTATIONAL / OPEN as marked. No resolution,
no novelty claim. Lean 4.36.0, core-only, no Mathlib.

## Exact theorem (PURE)

`InversePyramid.lean`, namespace `InversePyramid460`. A pyramid is
built from the apex down; each layer is a list of owners, each
owner carrying location, selected weight (scaled `1/a`), budget
(scaled `T/a`), and prime charge (scaled `H_a`). Excess is
`charge - budget`: multiple prime ownership plus delayed prime
acquisition, priced exactly. Masses are Nat-scaled by a common
denominator.

**`pyramid_bound`:** if every layer's total prime charge is at
least `eps` and every owner's budget is at most `T` times its
weight, then

```
height * eps <= T * weight + excess
```

Proof is induction from the apex down (inverse induction): the
layer lemma `layer_charge_le` prices the top layer, the induction
hypothesis prices everything below.

Corollaries, all PURE:

- `apex_bound_bounds_height`: weight `<= C` and excess `<= E`
  imply `height * eps <= T * C + E`.
- `height_le_of_apex_bound`: with `eps >= 1`, height itself is
  at most `T * C + E`.
- `weight_or_excess_grows` (exact dichotomy): a pyramid taller
  than the apex budget pays for forces selected weight over `C`
  or excess over `E`. No fourth escape.
- `excess_forced`: bounded weight alone forces excess to pay
  `height * eps - T * C`.
- `owner_location_matters`: same charge multiset and total,
  different owner locations, different located charge — the
  finite shadow of anchored statistics (Sidon `J(A,S,W)` vs lag
  counts; #460 owner charge vs total prime mass).

## Falsifiers and controls

- Excess cannot be dropped: one owner, weight = budget = 1,
  charge = 2, `eps = 2`, `T = 1`; `height * eps = 2 > T * weight
  = 1`, excess `= 1` exactly pays. In-file example, `decide`.
- Budget hypothesis cannot be dropped: weight 0, budget 10,
  charge 10, excess 0; `LayersOK` fails exactly at the budget
  clause. In-file example.
- Boundary: apex alone; `eps = 0` vacuous at any height.
- #460 data controls (COMPUTATIONAL inputs from PR #43 / Astra
  trace, not proved here): `Y = 13`, owner `a = 29`, prime
  `p = 19`, `1/19 > 1/29`; `Y = 37`, mandatory prime mass
  `>= 1.105628784363 > M(37) <= 1.103642102778`, gap
  `1986681585` scaled by `10^12`. Constant-one transfer
  (`T = 1`, `E = 0`) is false; larger `T` or positive excess
  remains possible.

## What this does not prove

The layer hypotheses are the analytic inputs, named not proved:
per-layer prime-charge floor `eps` (prime mass `Theta(log Y)` is
WRITTEN, PR #43) and small excess
(`sum (H_a - sqrt(log Y)/a)_+ = o(log Y)` is OPEN — the transfer
wall). Instantiating layers as middle-band blocks, owners as
selected offsets, `T` as `sqrt(log Y)` at scale, the dichotomy
says exactly: bounded middle sum forces excess growth. Proving
excess is `o(log Y)` would force `M(Y) >> sqrt(log Y)`; proving
excess must grow that fast along primorials would kill this
route. Either is the next flip. Clone inherits the plan, never
the status.

## Verification

```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true InversePyramid.lean
python3 check_inverse_pyramid.py
python3 -O check_inverse_pyramid.py
```

Lean exit 0, zero sorry; axioms subsets of
`[propext, Quot.sound]` (`owner_location_matters`: none).
Checker PASS both modes: exact Fraction falsifiers, boundary
controls, 2648 exact random pyramids, explicit raises (no
`assert`, survives `-O`).
