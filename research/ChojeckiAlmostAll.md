# Erdős #460 steering: Chojecki `f`, average, variance, almost-all

Labels: **Lean** = checked in `ChojeckiAlmostAll.lean` at this PR head
(CI is the certifier; see workflow). **Written** = paper argument in
this repo, not Lean-checked. **Conditional** = hypothesis named in the
theorem statement. Nothing here resolves #460 pointwise.

## The steer

Chojecki's forced sum is
`f(n) = ∑_{a<n, P⁻(n-a)>a} 1/a`.  Every such offset is forced in
either greedy convention, so `f(n) → ∞` for every `n` would settle
the anchored problem.  That pointwise statement hits the
short-interval wall: at scale `a ~ A` it needs rough numbers in a
stretch of length `A` near `n` with prime cutoff above `A`, where
lower-bound sieves prove nothing, and primorial `n` kill whole
initial stretches (checker: at `n = 30030` no offset `2 ≤ a < 13`
is forced).  The heuristic `f(n) ~ e^{-γ} log log n` says divergence
is almost surely true; disproving it is the wrong direction.

Reachable targets, in order:

1. **Reduction in Lean** — `chojeckiF` pinned to `selfRoughSum`
   (translated coordinates `m = n-a`), offset form proved.
2. **Average** — already unconditional in this repo:
   `lowerMean_unconditional` (Li's average-order theorem, ported)
   gives `∑_{n≤N} f(n) = e^{-γ} N log log N + O(N)`.
   `chojecki_average_unconditional` restates it; no new priority.
3. **Almost-all via variance** — conditional assembly proved here:
   dyadic mean `≥ e^{-γ} log log N - C` (from the average) plus
   dyadic variance `O(N)` gives, by Chebyshev, all but
   `O(N/(log log N)²)` values `n ∈ (N,2N]` with
   `f(n) ≥ (e^{-γ}/2) log log N`.

## Exact remaining inputs

`ConditionalFullVariance` splits the variance into fixed-power,
transition-band, and shifted-prime pieces.  This PR discharges the
fixed-power input unconditionally
(`fixedPowerVarianceInput_unconditional`, constant
`(∑_{d≤Y₀} 1/d)²`, by pointwise boundedness; fixed `Y₀` only —
Li's growing-`Y₀` uniform estimate is not discharged).  The other two inputs
remain hypotheses of `chojecki_almostAll_of_variance_inputs`, with
constants independent of `N`:

- `TransitionVarianceInput N Y₀ Ctr` — offsets `Y₀ < d ≤ √(2N)`;
- `ShiftedPrimeVarianceInput N Cprime` — the prime tail `d > √(2N)`.

A written proof of the full variance bound by logarithmic shells
exists in `research/FullVarianceLogShells.md` (using Li's beta-sieve
fundamental lemma).  It is **written, not Lean-checked**; formalizing
it, or the two inputs above, is the next flip.  Until then the
almost-all statement is conditional and must not be quoted as proved.

## What this does not do

- No pointwise `f(n) → ∞`; the primorial/short-interval wall stands.
- No bounded subsequence; the heuristic and the average both point
  the other way.
- No novelty claim for the average or almost-all normal order (Li,
  Thms 1.3–1.4) or the forced-sum reduction (Chojecki); density-one
  `f(n)→∞` already follows from Li.  New content is Lean assembly
  and the fixed-`Y₀` discharge only.

## Repro

```bash
lake build ErdosAverageCertificates.Main.ChojeckiAlmostAll
lake env lean ChojeckiAudit.lean   # 5 axiom rows, standard three only
python3 research/check_chojecki.py
python3 -O research/check_chojecki.py
```
