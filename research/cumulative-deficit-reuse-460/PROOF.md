# Erdős #460: cumulative deficit ⇔ pointwise divergence; same-endpoint reuse charge; uniform-cap falsifier

**Label: unconditional exact finite reduction + falsifier. Not a resolution
of Erdős #460.** No Palomar/upstream/external action. Builds on the live
owner-cut lane (#170/#179/#184/#185: weighted owner cuts, same-endpoint
assignment obstruction, owner-reuse bounds) and the merged rejected-loss
falsifier (#253); it does not duplicate their cut inequalities. The new
content is the cumulative-deficit dichotomy, the scaled aggregate
owner-reuse charge in core Lean, and the primorial-plus-one falsifier
showing a uniform reuse cap over all prime labels is false.

## Setup

Anchored greedy history at endpoint `n`: offsets `d = 0, 1, …, n-1` are
scanned in order; `d` is selected iff `gcd(n-d, n-a) = 1` for every earlier
selected `a` (anchor `0` included). Full strict cost
`S(n) = ∑_{d selected, d>0} 1/d`. Every prime `p < n` has a unique owner
`tau(p)` = the selected offset with `p ∣ n - tau(p)` (owner `0` iff `p ∣ n`).
Pointwise divergence is `S(n) → ∞` as `n → ∞` through all endpoints;
density-one/average results (Li's average order) do not substitute.

## Theorem 1 (cumulative deficit dichotomy, Lean)

Let `target n → ∞` be any diverging target and `cost n` any scaled cost
sequence (naturals; e.g. `cost n = ⌊L·S(n)⌋` for a fixed scale `L`, or the
exact scaled owner cost below). Then:

- If cumulative positive-part deficit is bounded,
  `∑_{i<N} (target i - cost i) ≤ C` for all `N`, then `cost n → ∞`
  pointwise (`divergence_of_cumulative_deficit_bounded`).
- If `cost n ≤ B` for arbitrarily large `n` (bounded-cost subsequence),
  then cumulative deficit is unbounded
  (`cumulative_deficit_unbounded_of_bounded_cost_subsequence`).

Proof: a single deficit term is at most the cumulative sum up to `n+1`;
bounded cumulative deficit bounds every term by `C`, so
`cost n ≥ target n - C`. Conversely one endpoint with
`target n > B + C + 1` and `cost n ≤ B` contributes deficit `> C` alone.
∎

So the pointwise question is *exactly* a cumulative-deficit question for
every diverging target. An average theorem bounds a signed/averaged
deficit and is strictly weaker: positive-part cumulative boundedness is
the residual, and it must be proved endpoint-by-endpoint in aggregate,
not on a density-one set.

## Theorem 2 (same-endpoint aggregate owner-reuse charge, Lean)

At one endpoint, let `rows` be prime labels with owners `tau p ∈ owners`
(the selected positive offsets), and let `K` bound every owner fibre
`#{p ∈ rows : tau p = d}`. For any common integer scale,

```
∑_{p ∈ rows} scale / tau p  ≤  K · ∑_{d ∈ owners} scale / d
```

(`aggregate_charge_le`, integer division; with `scale` a common multiple
of the offsets this is `scale · ∑ 1/tau p ≤ K · scale · S(n)` exactly).
Dichotomy form (`charge_dichotomy`): charge `≥ T` and scaled cost `≤ W`
force `T ≤ K·W`. Hence on any bounded-cost endpoint sequence, a growing
prime-label charge forces growing owner reuse **at those same endpoints**
— no cross-endpoint averaging is available to hide it.

Band mechanism (`fibre_pow_le`): if every label in a fibre is `≥ B` and
the fibre product divides the owner mark `n - d > 0` (distinct primes
dividing `n-d` have product dividing `n-d`; replayed exactly in the
checker), then `B^(fibre length) ≤ n - d`. So after retiring labels
below `B`, reuse is at most `log_B n`; the residual is whether the
middle-band charge supply beats `K·S(n)` with `K ≈ log_B n` on
bounded-full-cost endpoints, i.e. the #170/#185 weighted-cut wall, now
reduced to a cumulative-deficit statement by Theorem 1.

## Theorem 3 (falsifier: no uniform reuse cap for all labels, Lean + replay)

If `L` rows are all owned at offset `1`, every valid fibre cap satisfies
`K ≥ L` (`uniform_reuse_cap_falsified`, `charge_cap_falsified`). This is
realized by actual histories: for `n = (∏_{p≤y} p) + 1`, offset `1` is
selected (`gcd(n-1, n) = 1`) and every prime `p ≤ y` divides `n-1` with
no earlier owner, so `fibre(1) ⊇ {p : p ≤ y}` and `K ≥ π(y) → ∞`.
Replayed exactly at `n = 7, 31, 211, 2311, 30031` (fibre(1) contains
`{2,3}`, `{2,3,5}`, `{2,3,5,7}`, `{2,3,5,7,11}`, `{2,3,5,7,11,13}`).
Therefore the naive aggregate charge with a uniform `K` over **all**
prime labels is false; small labels must be retired or band-restricted
before Theorem 2 can bite. Negative control: cap `K = 1` (injective
owners) already fails at `n = 31` (`K = 3`, charge `> S(31)`).

## Verification

| Check | Result |
|---|---|
| Lean 4.36.0 core-only (`import Init`), `-DwarningAsError=true` | exit 0 |
| `#print axioms` (7 named theorems) | only `propext`, `Classical.choice`, `Quot.sound`; several use fewer |
| `sorry`/`admit`/custom axioms | none |
| Independent checker, normal + `python3 -O` | exit 0 both |
| Checker scope | 604 endpoints; two independent greedy implementations (pairwise-gcd vs prime-factor used-set) agree on `n ≤ 600`; exact rational charge `≤ K·S(n)`; fibre product `∣ n-d`; band bound `B^len ≤ n-d`; primorial-plus-one falsifiers; `K=1` negative control at `n=31`; boundary histories `n=3,6` |
| Exact-head CI | dedicated workflow `cumulative-deficit-reuse-460.yml` (status in PR) |

Finite replay is regression evidence only; it does not certify divergence.

## Exact residual and next attack

**Residual (unchanged apex, sharper form):** prove bounded cumulative
positive-part deficit for some diverging target, equivalently rule out
bounded-full-cost endpoints `S(n_k) ≤ C`, `n_k → ∞`. By Theorem 2, on
such endpoints the middle-band prime charge must be absorbed by
same-endpoint owner reuse with `K ≤ log_B n` after retiring labels `< B`;
by Theorem 3 the small-label fibre at offset `1` cannot be charged this
way and must be retired explicitly, not capped.

**Next attack (decisive):** middle-band charge supply vs reuse cap on
bounded-cost endpoints: either (a) prove charge supply
`∑_{B≤p} 1/tau p ≥ c·log log n` at *every* large endpoint with
`B = B(n)` chosen so `log_B n = o(charge)`, contradicting bounded cost
via `charge_dichotomy`; or (b) construct falsifier histories (CRT/
primorial-type, cf. #253) where middle-band reuse actually saturates
`K ≈ log_B n` at bounded cost, killing route (a). Density-one supply
estimates do not decide either branch.
