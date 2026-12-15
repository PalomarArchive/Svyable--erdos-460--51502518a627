# Erdős #460 — backward cofactor and lifted-grid obstruction

Status: finite Lean theorem and independent bounded replay; written deduction below.
The full anchored pointwise divergence / bounded-subsequence dichotomy is open.
No novelty, Palomar registration, or full analytic resolution is asserted.

## Exact model and provenance

Base: f1f50e81bb4cd59aa74103974ea60395b4770859.
Use the repository's `Finite.Greedy true n A` (translated positive integers
m=n-a in [1,n), anchor n outside A); strict offsets 1<=a<n only.
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(the root manifest). First derivation was clean-room; #122 was read afterwards.
That PR studies forward per-owner quarter-rough wheel packing; this module
uses backward shadows of selected translates and requires no rough/cubic
cutoff. No claim of global priority or exhaustive duplication search.

## Written theorem

Let b>0 be selected and n-b=d*m with d>=2. For every k>=1 with
a=b-d*k>0, translate n-a=d*(m+k) cannot be selected because it shares d
with n-b. By actual greediness there is an earlier selected c<a (possibly 0)
and a prime q dividing both n-a and n-c. Selection of b implies q does
not divide d*m. Also q divides a-c, hence q<=a. Thus q divides m+k,
and q cannot divide k (otherwise it divides m). These conclusions
and the earlier-owner witness are proved in `cofactor_shadow`.

Let M>0 be divisible by every prime <=Y. For k=M*j with j>=1,
the witness is >Y because it does not divide k. In particular the
positive predecessor offset exceeds Y. Distinct indices i,j of diameter
<=Y cannot share a witness: a common q>Y divides M*(j-i) and not M,
so divides 0<|i-j|<=Y. This proves `lifted_grid_injection`.

More generally consider a finite set T of distinct lifted predecessor
offsets of ANY later selected owners, each at most B, with offset
diameter <=Y. Each witness q>Y divides n-a. A common witness of distinct
a,b would divide |a-b|<=Y, impossible. Thus T injects into the prime pool
{q prime: Y<q<=B, q divides a selected translate n-c, 0<=c<B}.
This cross-owner cardinality theorem is `lifted_points_capacity`.
The single-grid capacity theorem uses index diameter, not offset diameter.

## Tests and failure boundary

* n=14: fake offsets [0,1,3,9,11,13] are pairwise compatible, contain
  every forced rough offset, and collectively claim every prime <=14.
  Nevertheless the predecessor a=5 of b=11, d=3,m=1,k=2 has cofactor
  3 and no witness outside owner 3. True scan selects a=5, not b=11.
  The replay exhausts all smaller endpoints for this type of fake.
* n=20: actual b=11 owns 3; d=3,m=3,k=2 gives a=5, whose only blocker
  is 5 (anchor). Descending-prime claim q<p for every predecessor fails;
  minimum actual endpoint verified by replay.
* n=40: b=33,d=7,m=1,M=2,Y=2,j=1,2 gives a=19,5, with distinct
  witnesses 3 and 5. n=2 checks the strict boundary.
* n=78: b=53,d=5,m=5,M=2,Y=2,j=2,5 gives a=33,3; both have only
  witness 3. Thus remove neither the index diameter bound nor the
  multiplier restriction casually. Minimal repeated witness for
  Y=2,M=2 in the replay. Cross-owner control and all tested counts
  are printed by the independent replay.

The executable scan is a regression reference, not the source of
the universal theorem. The universal statements take the exact existing
Greedy predicate; the finite existence and uniqueness are upstream.

## Backward budget (written, not Lean)

Every q in the witness pool has a unique owner c<B (pairwise coprimality).
For Y>=1, B>=1, each owner has at most log(n)/log(Y+1) such distinct
primes, because their product divides n-c<=n. Consequently either
capacity theorem, for a grid of cardinality K, implies
K <= (1 + #{selected positive offsets < B}) log(n)/log(Y+1)
  <= (1 + (B-1) S(n)) log(n)/log(Y+1).
All terms refer to the same n. If S(n)<=C, the corresponding bound holds
with C. This is only a necessary condition: the grid sizes are not
shown large enough relative to B and log n. In particular M can be
exponentially large in Y. There is no full-tail or CRT height estimate
here, and no claim that bounded lifted weight implies bounded S.

Exact wall: a same-endpoint theorem supplying enough lifted predecessors
at sufficiently many scales (or a stronger shared-owner weighted charge)
to force unbounded S, or an explicit CRT construction controlling the
entire strict tail. The finite obstruction alone does not resolve either
alternative. A natural next test is a joint budget across the lower
and deep-rough bands, with all owner reuse across scales accounted for.

## Reproduction

`lake build Finite`
`lake env lean -DwarningAsError=true research/backward-cofactor/BackwardCofactor.lean | tee audit.log`
`python3 research/backward-cofactor/audit.py audit.log`
`python3 research/backward-cofactor/replay.py`
`python3 -O research/backward-cofactor/replay.py`

Use a shell with pipefail for the Lean command. The inherited Finite
module has linter warnings under warning-as-error; it is built unchanged
with normal settings. The new proof module uses warning-as-error.
No changes to the root manifest or toolchain.
