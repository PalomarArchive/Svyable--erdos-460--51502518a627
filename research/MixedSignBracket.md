# Erdős 460 mixed covariance: periodic mean-zero bracket, Lean-certified (REDUCTION)

Status: internal research, **REDUCTION**. This does NOT solve Erdős 460,
does NOT prove `R(n) → ∞`, and is not a Palomar submission (no
`formal-conjectures` 460 statement exists upstream). `M_D < 0` remains a
statement about the profinite model.

## What changed vs #39–#42

The uniform small-`p` row bound (`MixedSignSmallP.md`, #39) rests on the
periodic mean-zero tail bracket

```
B_s = ∑_{odd d∈(D₀,D], d≡p (s)} w_d − (1/s)∑_{odd d∈(D₀,D]} w_d ≤ w_{D₀+1},
```

proved there by segmentation (first segment, full blocks, last segment).
In Lean that segmentation was only *assumed*: `bracket_le_of_segments`
in `MixedSignSmallP.lean` is a `linarith` assembly of the three segment
bounds as hypotheses. `research/MixedSignBracket.lean` proves the
bracket from scratch, with a sharper factor, plus the parity increment
and the assembly:

1. **`bracket_sum_le`** (abstract, sharp): antitone nonnegative `x`,
   period `s`, first class index `r < s`, any horizon `J`:
   `s·(class sum) − (total sum) ≤ (s−1−r)·x r`.
   Proof by peeling the first period block: the shifted bracket charges
   `(s−1−r)·x(s+r)`, paid by the `s−1−r` first-block entries after `r`,
   each `≥ x(s+r)`; entries `≤ r` pay `x r` each. No segmentation
   hypotheses. `bracket_sum_le_sharp`: equality for `x = 1_{j≤r}` at
   `J = r+1`, so the factor cannot be improved. Falsifier control in
   file: non-antitone `x₁ = 10`, `xⱼ = 0` else violates the bound at
   `s = 2, r = 1, J = 2` (`10 > 0`) — monotonicity is load-bearing.
2. **`bracket_le`** (divided form): class sum `− (1/s)·`total
   `≤ ((s−1−r)/s)·x r`.
3. **`odd_bracket_le`** (the note's form): `D₀` odd, `w` antitone
   nonnegative, `T₀ = D₀+2+2r` first class element (`r < s`):
   bracket over odd `d ∈ (D₀,D]`, class `d ≡ T₀ (mod 2s)`, is
   `≤ (1 − 1/s)·w T₀` and hence `≤ w_{D₀+1}`. The odd enumeration
   `d = D₀+2+2j`, `j < (D−D₀)/2`, and the class identification
   `d ≡ T₀ (mod 2s) ⟺ j ≡ r (mod s)` are proved in Lean
   (`Nat.ModEq.add_left_cancel'`, `Nat.mul_mod_mul_left`).
4. **`parity_pair_sum_nonpos`**: alternating sum `−x₀+x₁−⋯ ≤ 0` for
   antitone nonnegative `x`, any horizon — the parity part of the
   all-`d` increment (`x j = w_{D₀+1+j}`, `D₀` odd).
5. **`all_increment_le_of_brackets`**: parity `≤ 0` + brackets `≤ w₀`
   with nonnegative coefficients `⇒` all-`d` increment `≤ (∑ c)·w₀`,
   now fed by (3) instead of assumed segments.

Zero `sorry`; `#print axioms` on all six theorems: `propext`,
`Classical.choice`, `Quot.sound` only (CI asserts the count and list).

## Independent audit

`research/mixed-sign-bracket-check.py` (exact `Fraction` arithmetic,
explicit raises, survives `python3 -O`; replayed in CI): 3000 random
antitone trials of `bracket_sum_le`; boundary controls `s = 1`,
`r = s−1`, `J = 0`, constant `x` with `s | J` (mean-zero exactly);
sharpness equality for all `s ≤ 14`, `r < s`; the non-antitone
falsifier; and 250 odd-bracket trials with model weights
`w_d = a_d/d` (`D₀ ∈ {101, 1001, 4001}`, `s ∈ {1,3,5,15,21,105}`,
`p ∈ {3,5,7,11,13,43}`) verifying the class identification
`{odd d > D₀ : d ≡ p (mod s)} = {odd d > D₀ : d ≡ T₀ (mod 2s)}`
(`s` odd) and `B_s ≤ (1−1/s) w_{T₀} ≤ w_{D₀+1}`; worst observed
`B_s/w_{T₀} = 0.990476`, consistent with the `1 − 1/s` factor being
nearly attained at large `s`, small horizon.

## Adversarial ledger

1. Proposer: `B_s ≤ 0` (mean-zero, so nonpositive). Adversary: first
   class element near the start with a sharp drop after it —
   sharpness example gives `B_s = ((s−1−r)/s)·x r > 0`. Killed;
   the positive excess is exactly the first-block charge.
2. Proposer: bound by `w_{D₀+1}` is the natural statement. Adversary:
   it is lossy twice — factor `1 − 1/s` and evaluation at `T₀ > D₀+1`.
   Sharpened form proved; the note's bound is the corollary.
3. Proposer: drop antitonicity, keep nonnegativity. Adversary:
   falsifier above. Killed.
4. Container check: the segmentation scaffold is dispensed with — the
   bracket is now a theorem about antitone sequences, reusable for the
   core-bound brackets `B_s^C` bottom term as well (same shape, `u`
   in place of `w`; not yet rewired there).

## Residual exact missing pieces

- Expansion identity `2H(p)·corr_d − 2 = 2H(p)∑_{s>1} c_s(1_{s|d−p} − 1/s)`
  and `{odd d > D₀ : d ≡ p (mod s)}` = single class mod `2s`:
  written (elementary), audit-checked above, not yet Lean theorems.
  With those two, `r_p(D) ≤ r_p(D₀) + C_p·w_{D₀+1}` becomes a Lean
  theorem modulo the numeric inputs.
- Numeric inputs at `D₀ = 1000001` / `D₁ = 2000001`: interval-certified
  in C (#40/#41), enumerated bottom kernel-replayed (#42); prime half
  and table identification still C-only.
- `E_C ≤ 0` (observed max `−0.0129`, `p ≤ 200000`): open, not needed
  for CORE (`E_C ≤ 0.144363` interval-certified, assembly `≤ −1/12`).
- ML-460 `T(n) → ∞`: unchanged; `M_D` is the model question. Label:
  **REDUCTION** — not a solution of Erdős 460, not Palomar-ready.
