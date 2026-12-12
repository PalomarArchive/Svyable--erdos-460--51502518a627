# Erdős #460 — flip lemma falsified as stated: primorial shell deficit

**Labels:** PURE (finite Lean ledger + deficit algebra) · CLAIM (candidate
correction, prior-art unaudited) · written (shell asymptotics via Mertens,
AP residual bound) · computational (checker) · conditional (restricted
flip at a chosen scale, unproved).
**Does not** disprove divergence of `S(n)`, a restricted flip lemma at
`Y = n^θ`, or normal-order results. Draft only; no merge, no Palomar,
no upstream. Stacked on PR #226 (`68ae0fd`, shadow-claim ledger).

## Verdict

The PR #226 flip lemma — for all `n` and all `Y < n`, absolute `C`,

```
ExcRecip_Y ≥ (∑_{p∈C_Y} 1/p − 1 − δ_Y) log Y − C·Φ_Y − C
```

— is **false as stated**. The missing term is the **claim-time deficit**

```
Q_p  = R_p − (1/τ(p) if p claimed by a selected offset τ(p), else 0),
R_p  = ∑_{a≤Y, p∣n−a} 1/a,
D_Y  = ∑_{p∈C_Y} (H_Y/p − Q_p).
```

`Q_p` is the residual occurrence mass of `p` over unselected offsets;
`D_Y` is how far the claimed primes fall short of the naive
`(log Y)/p` occurrence budget. On the primorial shell the deficit is
`~ log Y` while `S_Y = 1`, `δ_Y H_Y = O(1)`, `Φ_Y = O(log log Y)`, so an
`O(Φ_Y)` error cannot pay it. Capped-share is not revived: excess is
never capped here, the deficit is kept exact.

## Exact ledger and flip equivalence (PURE finite core)

`FlipFalsifier.lean`, core-only Lean v4.36.0, `-DwarningAsError=true`
exit 0, zero admissions, `#print axioms` subsets of
`{propext, Classical.choice, Quot.sound}`:

- `weighted_ledger`: with abstract Nat weight `w` on offsets, final
  claimed list `C` duplicate-free, `all = sel ++ uns`, every unselected
  height `≥ 1`: `excWeight + H_w = S_w + ∑_{p∈C} Q_p^w`, where `Q_p^w`
  is residual occurrence weight over unselected items. This is the
  reciprocal-weighted identity PR #226 left written (instantiate
  `w a = L/a`, written).
- `flip_iff_deficit_le`: given `Exc + H = S + ∑Q` and `D = H·∑1/p − ∑Q`,
  the flip inequality `Exc ≥ H·∑1/p − H − δH − E` holds **iff**
  `D ≤ S + δH + E`. The deficit is the entire content of the flip lemma;
  no equidistribution hides in the equivalence.
- `residualQ_eq_zero_of_unique_occurrence`: a claimed prime whose only
  possible occurrence is its claiming offset has `Q_p = 0`
  (instantiation `p > Y`, written: another occurrence `a` gives
  `p ∣ a − τ(p)`, `|a − τ(p)| < p`). Large claimed primes pay their full
  `H_Y/p` into the deficit and nothing into excess.
- `not_fresh_of_mem_mem`: hyperedge meeting the claimed list is blocked
  (shell mechanism).
- `sumInt_le_of_forall`, `deficit_le_budget_sub_lower`: pointwise
  residual lower bounds sum to a deficit budget.

Written instantiation: `∑_{p∈C_Y} Q_p = ∑_{unselected a} h_Y(a)/a`
(selected occurrences cancel against `∑ 1/τ(p) = ∑_{selected a}|E_a|/a`),
hence `ExcRecip_Y + H_Y = S_Y + ∑_p Q_p` and
`S_Y = ExcRecip_Y + H_Y(1 − ∑1/p) + D_Y`.

## Shell falsification (written, Mertens; computational margins)

Take `z → ∞` through primes, `n = ∏_{p≤z} p`, `Y = z < n`.

1. **Only `a = 1` selected.** For `2 ≤ a ≤ z`, a prime factor `q ≤ a ≤ z`
   of `a` divides both `n` and `n − a`. So `S_Y = 1` and
   `C_Y = {p ≤ z} ∪ {p : p ∣ n−1}`, disjoint.
2. **Batch bounds.** Primes `p ∣ n−1` satisfy `p > z`, hence `Q_p = 0`
   (unique occurrence `a = 1`). Their count `k` obeys
   `(z+1)^k ≤ n ≤ 4^z` (Chebyshev `θ(z) ≤ z log 4`), and each
   `−log(1−1/p) ≤ 1/(p−1) ≤ 1/z`, so their potential contribution is
   `≤ log 4 / log(z+1) = o(1)`. Thus `Φ_Y = log log z + O(1)`,
   `δ_Y ≤ ∏_{p≤z}(1−1/p) = O(1/log z)`, `∑_{C_Y} 1/p ≥ log log z + M + o(1)`
   (Mertens).
3. **Excess exact formula.** Anchor `p ≤ z` occurs exactly at multiples
   of `p`, so `Q_p = H_{⌊z/p⌋}/p` and
   `ExcRecip_Y = 1 − H_z + ∑_{p≤z} H_{⌊z/p⌋}/p`.
   With `H_m ≤ 1 + log m`, Mertens `∑_{p≤z} 1/p = log log z + M + o(1)`
   and `∑_{p≤z} (log p)/p = log z + O(1)`:
   `ExcRecip_Y ≤ (log z)(log log z + M − 2) + O(log log z)`.
4. **Flip RHS too large.** It is at least
   `(log log z + M − 1 − o(1)) log z − C·Φ_Y − C`.
   Gap `≥ (1−o(1)) log z − O(log log z) → ∞` for every fixed `C`. ∎ (written)

Equivalently via the deficit: `D_Y ≥ ∑_{p≤z} (H_z − H_{⌊z/p⌋})/p
≥ ∑_{p≤z} (log p − 1)/p = log z − O(log log z)`, while the flip lemma
needs `D_Y ≤ S_Y + δ_Y H_Y + O(Φ_Y) = O(log log z)`. The anchor primes
themselves create the deficit: prime `p` realises only
`H_{z/p}/p ≈ (log(z/p))/p` of its `(log z)/p` budget inside the shell,
short by `(log p)/p`, and `∑_{p≤z} (log p)/p ~ log z`.

## Computational evidence (`check_flip_falsifier.py`)

Exact rational shell scans `z ≤ 17` (selected `=[1]`, ledger, deficit
identity, Exc formula, AP bound, `Q_p=0` for `p>Y`), exact shell
formulas to `z=43`, general scan `n=30030, Y=2000`, 300 abstract
weighted-ledger trials. Large-`z` shell margins use the exact Exc
formula in float plus the rigorous batch bounds of step 2
(`∑_C ≥ ∑_anchor`, `δ_C ≤ δ_anchor`, `Φ_C ≤ Φ_anchor + log4/log(z+1)`);
margins exceed `1.2`, far above float error.

| z | Exc | D_anchor | log z | Φ_anchor | E_needed lower | E_needed/(Φ_anchor+1) |
|---|---|---|---|---|---|---|
| 10^3 | 4.369 | 5.599 | 6.908 | 2.514 | 3.348 | 0.953 |
| 10^4 | 7.633 | 7.883 | 9.210 | 2.799 | 5.466 | 1.439 |
| 10^5 | 11.439 | 10.178 | 11.513 | 3.021 | 7.632 | 1.898 |
| 10^6 | 15.686 | 12.478 | 13.816 | 3.203 | 9.827 | 2.338 |

Falsifiers asserted: flip with `C=1` fails at `z=10^4` (margin `≥1.517`),
`C=2` fails at `z=10^6` (margin `≥1.221`); identity without the deficit
term fails at `z=13` (`S=1` vs `Exc+H(1−∑1/p)=−0.744`, `D=1.744`);
duplicate claimed list breaks incidence. Boundary: `z=5` shell still
satisfies the `C=1` flip — the falsification is asymptotic, as it must
be. Checker passes `python3`, `python3 -O`, and `--lean`.

## Corrected formulation / exact remaining wall (conditional)

Unconditional AP bound (written): occurrences of `p ≤ Y` are
`r, r+p, …` with `j`-th term `≤ jp`; deleting the claiming term gives
`Q_p ≥ (H_{⌊Y/p⌋} − 1)₊/p`, and `Q_p = 0` for `p > Y`. Hence

```
D_Y ≤ ∑_{p∈C_Y, p≤Y} (log p + O(1))/p + H_Y·∑_{p∈C_Y, p>Y} 1/p  =: B_Y,
```

and the flip inequality with error `E ≈ B_Y` is elementary — and
useless for lower-bounding `S_Y`, since `B_Y ~ log Y` already on the
shell. The viable statement must restrict the scale and prove the
**joint deficit bound at the same `n`**:

```
D_Y ≤ S_Y + δ_Y·H_Y + E_Y,   E_Y = o(δ_Y·H_Y) or E_Y ≤ C·Φ_Y,
```

at some `Y = Y(n)` with `δ_Y·H_Y → ∞` (e.g. a stopping time before
potential collapse). Anchor deficit `∑_{p∣n} (log p)/p` is amortised
only when `log Y` outgrows it; by then newly claimed small primes add
their own `(log p)/p` deficit, which must be paid by survivor mass
`S_Y` from the offsets that claimed them, by potential growth
`Φ_Y` / density collapse `δ_Y`, or not at all. That joint
lower-prime-claiming + deep-prime payment at one `n` is exactly the
open wall; normal-order/average results (Chojecki lane) do not address
the shell truncation, and pointwise divergence remains open.

## Reproduce

```sh
python3 research/flip-falsifier/check_flip_falsifier.py
python3 -O research/flip-falsifier/check_flip_falsifier.py
python3 research/flip-falsifier/check_flip_falsifier.py --lean
lean -DwarningAsError=true research/flip-falsifier/FlipFalsifier.lean
```
