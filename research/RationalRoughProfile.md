# Rational prime-residue profiles for the self-rough sum

**Lean:** `tendsto_translated_roughWeight_of_negative` proves divergence of
the repository's exact `weight n (roughSet n)` along any sequence tending to
infinity that eventually agrees modulo every prime with one fixed negative
integer. No prime powers, rate of agreement, or quantitative Mertens input is
required. Mathlib's prime-reciprocal divergence suffices. The general pointwise
problem is not resolved.

At such a phase `-h`, with `h>0`, a prime `q>h` gives the offset
`d=q-h`. Freeze every prime up through the finite cutoff. If a prime
`p≤d` divides `n-d`, then it divides `n+h-(n-d)=q`, a contradiction.
Sum the inverse offsets, which dominate the corresponding prime reciprocals.
The proof formalizes the finite-cutoff order before passing to the limit.

Two finite certificates accompany the theorem: `rough_of_linear_prime`
forces offsets from rational residue profiles, and
`not_rough_of_reflected_cover` transfers a prime covering interval to a
zero-forced-offset interval at one fixed endpoint. This second implication
does not itself supply a long covering interval.

## Written extension: exact profile dichotomy

Fix coprime integers `a,b`, with `b>0`. Let `x_p` be one residue modulo
each prime. For primes not dividing `b`, put
`E={p : x_p ≠ a/b mod p}`. Assume `Σ_(p∈E) 1/p < ∞`, which includes all
finite corruptions. The residues at denominator primes are arbitrary.
An offset `d` survives if `d ≠ x_p mod p` for every prime `p≤d`.
Write `H(Y)` for its prefix reciprocal weight.

For large `d`, `v=bd-a` lies in `[1,d²)`. At a surviving offset, every
prime divisor of `v` at most `d` belongs to `E`. Thus either `v` is
`E`-smooth or it is uniquely `tℓ` for a prime `ℓ>d` and an
`E`-smooth `t`. Here `t<b`, or `t=b` and `a<0`. The smooth part
contributes bounded weight, since the sum of reciprocal smooth numbers
is `∏_(p∈E) (1−1/p)⁻¹`.

For finite `E` and each eligible `t`, the condition
`tℓ≡−a mod b` has prime reciprocal coefficient `1/φ(b)`. Avoiding
the denominator residues retains fraction `∏_(p|b)(1−1/p)` among
the lifts, so the coefficient becomes `1/b`. An exceptional prime not
dividing `t` excludes one reduced residue for `ℓ`, giving
`(p−2)/(p−1)`; one dividing `t` is automatically avoided.
Changing `1/d` to `b/(tℓ)` has summable error. Hence
`H(Y)=c log log Y+O(1)`, where

```text
c = Σ_(eligible t) (1/t) · ∏_(p∈E, p∤t) (p−2)/(p−1).
```

Analytic input for this written extension: [Williams' Mertens theorem in
arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).

For summable infinite `E`, first retain all exceptional primes at most
`b` in a finite approximation, so the possible `t)'s stabilize.
An omitted exceptional `p` can remove candidates only at `d≥p`
in one residue modulo `p`, corresponding to one prime residue for `ℓ`.
The initial range `d=O_(a,b)(p)` costs `O_(a,b)(1/p)`; the reduced
class remainder costs `O_(a,b)((1+log log Y)/p)` by Brun–Titchmarsh
and partial summation, and a nonreduced class contains at most one prime.
Divide by `log log Y`, take limits at fixed finite approximation, and
then let the omitted reciprocal mass vanish. This proves
`H(Y)/log log Y→c` with the same convergent product; no bounded remainder
is asserted for infinite `E`.

The coefficient is positive for every `b≥2` (choose `t=1` unless
parity is corrupted, then `t=2<b`). For `b=1` it is positive exactly
when `a<0` and parity is uncorrupted. In the other cases the full sum
converges by the smooth bound. Both convergence and divergence profiles
occur in every finite prime-residue cylinder, by perturbing `0` and
`1/2` on finitely many primes. Thus freezing a residue profile and using
qualitative compactness alone cannot close general L1; the actual tail
beyond the frozen primes needs control.

The infinite-profile dichotomy is written, not Lean-certified. Finite
tests compare the direct sieve predicate with the exact decomposition
on 1,894,770 offsets and check 3,330 coefficient sign patterns.

## Replay

```sh
lake build Finite
lake env lean -DwarningAsError=true research/RationalRoughProfile.lean
node research/check_rational_rough_profile.js
```
