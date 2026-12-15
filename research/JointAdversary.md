# Erdős 460 — joint lower + deep-rough adversary (same sequence)

Status: **adversary/falsifier lane, exact finite obstruction lemmas +
computational search. Not a resolution of Erdős 460, no bounded joint
sequence found, no joint divergence proved, no Palomar submission.**
Finite data below is never dressed as a uniform claim.

Context: PR #101 reduces rough divergence `R(n) → ∞` to the
small-offset part `T(n) → ∞` and pins the primorial kill segment to
exactly `2 ≤ d < q`. PR #95 isolates the upper band: above
`L = ceil(exp(2W))`, `W = (log n)^{2/3}(log log n)^{2/3}`, selected
weight equals the deep-rough sum `∑_{L≤a≤D, P⁻(n-a) > ⌊log n⌋·a} 1/a`
up to `o(1)`, so a bounded subsequence needs lower selected weight
**and** deep-rough weight bounded **on the same sequence**. This note
attacks exactly that joint quantity from the adversary side: try to
construct `n_j` minimizing both parts simultaneously, or pin the
obstruction every attempt pays.

## The joint quantity (scaled finite analogue)

At computable scales PR #95's `L` exceeds `D = ⌊√(n-1)⌋`, so the
search uses the intermediate split where both parts are nontrivial:

```
D = floor(sqrt(n-1)),  A = isqrt(D)+1  (A^2 > D, A ~ n^(1/4)),
F = floor(log n)                        (PR #95's deep factor)
low(n)  = sum_{2<=a<A, a greedy-selected} 1/a
deep(n) = sum_{A<=a<=D, P^-(n-a) > F*a} 1/a
J(n)    = low(n) + deep(n)              (same n throughout)
```

Greedy selection: initial offset 0, `a` selected iff `gcd(a,n)=1`
and no earlier selected mark shares a prime factor with `n-a`.
Offset 1 (always selected, weight 1) is excluded from `low`.
Deep-rough offsets are rough, hence forced in either greedy
convention (`deep_rough` in the Lean core), and the two ranges are
disjoint, so `J` is a sub-sum of the full selected weight on
`[2,D]`. Caveat: `A ~ n^(1/4)` eventually exceeds PR #95's `L`, so
`J` is a scaled analogue of the PR #95 residual, not the residual
itself; the deep factor `F = ⌊log n⌋` and the same-sequence
structure are identical.

## Verdict

No bounded joint sequence shape survives the search. Every adversary
family tried — primorials, primorial multiples, anchor-set swaps,
CRT residue coordinate descent, and exhaustive windows — has joint
minima that **grow with scale**, and the tradeoff is visible in the
data: suppressing `deep` below its primorial level forces `low` up
by much more, and minimizing `low` (primorial anchor) leaves
`deep ≈ 0.24–0.30` unpaid. The exact obstruction lemmas below pin
*why* each individual deep escape is expensive to kill; they do not
sum to divergence (see "Residual flip").

## Exact data (Fractions; checker-verified)

Primorials `n = P(Y)`:

| Y | n | D | A | F | low | deep | J |
|---|---|---|---|---|---|---|---|
| 13 | 30030 | 173 | 14 | 10 | 0.000000 | 0.242814 | 0.242814 |
| 17 | 510510 | 714 | 27 | 13 | 0.096110 | 0.303088 | 0.399198 |
| 19 | 9699690 | 3114 | 56 | 16 | 0.225037 | 0.250225 | 0.475261 |
| 23 | 223092870 | 14936 | 123 | 19 | 0.350841 | 0.263256 | 0.614096 |
| 29 | 6469693230 | 80434 | 284 | 22 | 0.456795 | 0.286103 | 0.742898 |
| 31 | 200560490130 | 447839 | 670 | 26 | 0.551079 | 0.280852 | 0.831931 |

`deep` is flat (`0.24–0.30`, consistent with an `O(1)` deep part);
all growth is `low`. Joint divergence, if true at this split, is
driven by the lower part — the deep part's role is that the
adversary cannot trade it away for free.

Exhaustive windows (`research/joint_scan.c`, float scan with
second-best gap enclosure; minimizers and witnesses re-verified
exactly by the checker; gaps `≥ 0.010` dwarf float error):

| window | min J | at n | low | deep | second J (gap) | min deep (low there) |
|---|---|---|---|---|---|---|
| [30030, 60060) | 0.242814 | 30030 = P(13) | 0.000000 | 0.242814 | 0.253195 (0.010) | 0.076591 at 35742 (0.367832) |
| [510510, 710510) | 0.368226 | 690690 = P(13)·23 | 0.111455 | 0.256770 | 0.379739 (0.012) | 0.120939 at 561934 (0.945500) |
| [P(19), P(19)+50000) | 0.475261 | P(19) | 0.225037 | 0.250225 | 0.580299 (0.105) | 0.170218 (1.119095) |
| [P(23), P(23)+20000) | 0.614096 | P(23) | 0.350841 | 0.263256 | 0.775382 (0.161) | 0.203586 (1.363513) |
| [P(29), P(29)+3000) | 0.742898 | P(29) | 0.456795 | 0.286103 | 0.940894 (0.198) | 0.252065 (1.046857) |

The primorial itself is the joint minimizer in every window except
the `Y=17` window, where the anchor swap `17 → 23`
(`n = 690690`, low `+0.015` vs primorial, deep `−0.046`) wins —
a genuine owner-activation tradeoff, worth `0.031` once, not a
sequence shape: at `Y=19,23,29` no swap or window competitor comes
within `0.10` of the primorial. In every window, the `min deep`
witness pays `low ≥ 0.37` and rising (`1.36` at `Y=23`): killing
deep-rough escapes by moving `n` off the primorial destroys the
anchor kill of lower offsets. That is the same-sequence tradeoff,
measured.

Other adversary families (checker-verified):

- **Primorial multiples** `k·P(Y)`: best `k=1` for `Y=13`
  (`k ≤ 200`) and `Y=23` (`k ≤ 20`); best `k=3` for `Y=17`
  (`k ≤ 40`, `J = 0.397751`, still above the swap winner).
- **Anchor-set swaps** at `Y=17` (replace one prime `≤17` by a
  prime in `(17,43]`): winner `690690`, `J = 0.368226`.
  (Full subset search over squarefree anchor sets with product in
  `[P(Y)/2, 2P(Y)]`, run during exploration: winners `P(13)`,
  `690690`, `P(19)` at `Y=13,17,19`.)
- **CRT coordinate descent** on residues mod `P(17)` (representative
  in `[P/2, 3P/2)`): local optimum `n = 300300` (residues `0` mod
  `p ≤ 13`, `12` mod `17`), `J = 0.363720`, no single-residue
  improvement (checker-verified). At `P(19)` descent from 12 starts
  (exploration) never beat the primorial `J = 0.475261`. The
  `Y=17` CRT gain over the primorial is `0.036` at a smaller scale
  (`n = 300300 < P(17)`); it does not iterate into a bounded shape
  at the next scale.

## Exact obstruction lemmas (Lean core, `JointAdversary.lean`)

12 theorems, `lake env lean -DwarningAsError=true` exit 0, zero
`sorry`, axioms `⊆ {propext, Classical.choice, Quot.sound}`:

- `deep_rough`: deep-rough ⇒ rough (forced/selected).
- `sq_lt_of_deep_composite` / `deep_prime_of_le_sq`: a composite
  deep survivor has `n-a > (F·a)^2`; deep survivors with
  `n-a ≤ (F·a)^2` (in particular `a > √n/F`) are **prime**.
  Suppressing `deep` at large offsets is therefore a prime-scarcity
  (prime-gap-like) requirement on `[n-D, n-A]`, not a congruence
  condition the adversary controls cheaply.
- `anchor_prod_le`: distinct anchor primes dividing `n` have
  product `≤ n` (CRT height cost of owner activation).
- `deep_escape_of_anchor`: if every prime `p ≤ F·q`, `p ≠ q`,
  divides `n` and `q ∤ n`, prime offset `q` is deep-rough — the
  deep analogue of PR #101's next-prime escape, threshold `F·q`.
- `deep_or_inactive_or_dvd` (the tradeoff, exact): at prime offset
  `q ≤ n`, `n-q ≠ 1`, exactly one of the following pays:
  `q` is deep-rough (pays `1/q` into `J`), or `q ∣ n` (anchor
  activation at `q`), or some prime `p ≤ F·q`, `p ≠ q`, is
  **inactive** (`p ∤ n`). No fourth way to kill the deep escape.
  Instances: `n=P(17)`, `q=17` is the `q∣n` case; `q=19` is killed
  by inactive `p=41` (`41 ∣ n-19`, `41 ≤ 13·19`, `41 ∤ n`).
- `anchor_height_of_no_escape`: full activation below `F·q` costs
  `∏_{p ≤ F·q, p≠q} p ≤ n`. Since `F·q ≥ F·A ~ n^(1/4) log n`
  at deep offsets, full activation is impossible for large `n`:
  some prime below the deep threshold is always inactive, so the
  adversary cannot buy deep-escape deaths with anchor activation
  alone — it must spend inactive-prime residues, which are exactly
  the residues that also determine lower-offset kills. This is the
  coupling the window data measures.
- `large_killer_unique`: a killer prime `p > 2Q` kills at most one
  offset in `(Q, 2Q]`; distinct large-killed offsets need distinct
  large killers (owner budget).
- `joint_eq_union`, `le_joint_left`, `le_joint_right`: `J`
  dominates each part on disjoint offset sets.

What these do **not** do: inactive primes are abundant and one
inactive prime `p` kills a full residue class of offsets, so the
per-offset tradeoff does not sum to `J ≥ c log log n` without a
covering-density / CRT-compression input controlling how the
residues `n mod p` for inactive `p ≤ F·D` can simultaneously cover
lower offsets and deep offsets when the CRT modulus dwarfs `n`.
That compression is the same wall as `GlobalCRTObstruction.md`.

## Bounded-sequence shape: what a falsifier must look like

A bounded-`J` sequence `n_j → ∞` must simultaneously have:

1. a CRT covering of lower offsets `[2, A)` whose modulus is
   `≫ n_j` yet compresses to `n_j` (anchor activation alone only
   kills `[2, Y]`, `Y ~ log n_j`, by `anchor_prod_le` + PR #101);
2. weighted prime scarcity in `[n_j-D, n_j-A]` at the deep scale
   (`deep_prime_of_le_sq`: large-offset deep survivors are primes),
   i.e. prime-gap-like suppression across all dyadic sub-scales,
   not one gap;
3. inactive-prime residues doing both jobs at once
   (`deep_or_inactive_or_dvd`), with the measured exchange rate
   against it: in every window scanned, buying `deep` down by
   `δ` cost several times `δ` in `low`.

No candidate satisfying even (1)+(2) at two consecutive primorial
scales was found; joint minima grow `0.243 → 0.368 → 0.475 →
0.614 → 0.743 → 0.832` across `Y = 13…31` (window minima where
available, primorial values at 29/31).

## Residual flip

Exact flip lemma (either split): **`J(n) → ∞` uniformly**, i.e. no
sequence with `low` and `deep` both bounded. Sufficient routes, in
order of leverage: (a) lower divergence alone (`T(n) → ∞`, PR #101's
flip — `deep ≥ 0` then finishes); (b) a per-dyadic-scale tradeoff
`low_block(Q) + deep_block(Q) ≥ c / log Q` summed over scales;
(c) a CRT-compression bound showing inactive residues covering
lower offsets force deep escapes of total weight `≥ c log log n`.
Falsification requires an explicit sequence plus covering data
satisfying (1)–(3) above; finite minima, however flat, do not
falsify. Excess / capped-share routes are not revived.

## Replay

```
python3 research/check_joint_adversary.py
python3 -O research/check_joint_adversary.py
gcc -O2 -o /tmp/joint_scan research/joint_scan.c -lm
/tmp/joint_scan 30030 30030        # and the other windows above
lake env lean -DwarningAsError=true research/JointAdversary.lean
```
