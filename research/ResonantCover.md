# Resonant cover: finite bridge and exact wall

Scope: Erdős #460, strict anchored truncation, not the unrestricted series.
The 1977 original (printed p.64) displays an unrestricted sum:
https://www.renyi.hu/~p_erdos/1977-27.pdf#page=22 .
Chojecki v2 (pp.1–2) separates unrestricted prime insertion from the
strict cutoff: https://www.ulam.ai/research/erdos-460-v2.pdf .
The FC path FormalConjectures/ErdosProblems/460.lean returned 404.
The public recent Palomar feed (https://data.palomar-registry.org/recent.json)
had no match for erdos_460, Erdős 460, or erdos-460 in the inspected feed;
historical/private/alternate-title coverage is incomplete. No novelty claim.

## Pyramid → bridge → clone → reflect

Existing prime-product divisibility -> finite witness height -> signed
resonance height -> logarithmic/reciprocal bound -> earlier collision
progression -> harmonic incidence capacity -> distinct-cover bound.
The last step picks an injective preimage of each distinct covered offset,
not an injective assignment to primes. A single prime may block many offsets.
For actual offsets T and distinct primes S >= P, if each a in T is at most
D and n and has an earlier owner b(p) with p dividing both n-a and n-b(p),
and S consists of (V,R)-resonant primes (R<n, P>1), then

  weight(T) * P * log(P) <= H_D * 2 * V * (R+1) * log(V*n+R).

This is a finite statement for the indicated subset of rejections. It
does NOT say all rejected offsets admit a resonant witness, nor that
removing resonant primes preserves the greedy state. The distinction
between incidence and distinct-offset mass is explicit. The clone inherits
the proof plan and the stated hypotheses, not kernel status.

## Tests and labels

- Computational: resonance_check.py, 5355 height cases / 8838 phase cases.
- Computational: resonant_cover_check.py, 2937 covers / 1090 overlaps,
  D=0 boundary, p>D null, causal falsifier n=8 (offset 5 owns 3 but cannot
  explain earlier offset 2), and n=8/16 equal first-window selection with
  distinct rough masks.
- Lean proof candidates: Resonance.distinct_cover_le and
  Resonance.distinct_resonant_rejections plus their earlier dependencies.
  No admissions introduced; exact-head kernel/axiom CI required.
- Written: analytic dyadic exclusion above polynomial log(n) scales.
  Global asymptotic summation and nonresonant supply/collision imbalance
  remain unproved in Lean.

## Exact wall / next flip

Bound the nonresonant witness capacity (or produce a genuinely bounded
primorial subsequence). Resonance exclusion alone does not imply either.
A density result is not pointwise divergence; a conditional reduction is
not a resolution. First verify the exact head, then pursue the dyadic
bridge and a nonresonant signed certificate. No registry submission.
