# Cross-prime reuse: capacity wall and audit of #128 / #136

Status: WRITTEN audit and wall computation, COMPUTATIONAL exact
controls, PURE Lean arithmetic core (local Lean 4.36.0,
`-DwarningAsError=true`, exit 0, six `#print axioms` all subsets of
`[propext, Classical.choice, Quot.sound]`; exact-head CI still
required). Not a resolution of Erdos 460, no bounded subsequence, no
novelty or Palomar claim. Draft; do not merge until exact-head CI
green and labels rechecked.

Pinned inputs, read live 2026-12-12: main
`845af1dce4134112504e8f0458cb1a33a0131ea5`; #128 head
`41f4eae3ebe3f238eba338235557b045310b0c5a` (ready, stacked on
#118's branch, CI queued); #136 head
`ccc2fe741ffd40001bfb87c0e79333584e4654d0` (ready, stacked on
#108's branch, CI queued); #102 head
`c18d773e0341ea7ba18e1c1e01070adaf789d6a9` (draft, written +
computational, no Lean); #147 head
`93e8e10a7538928b83318bb0d1e898847bd03f4c` (ready, CI queued).
No proof status is inherited from any of them.

## 1. Audit of #128 (rough-rank moments)

The written argument is internally coherent. The completely
multiplicative log identity is exact with `Omega` counted with
multiplicity (distinct-prime weighting breaks complete
multiplicativity at prime squares, correctly flagged); the tilt
choices `z = K/(K+1)` and `z = 1 + epsilon/4` give Theorems A and B
with the stated exponent `-3 epsilon^2/16`; the hard-set gate keeps
the universal quantifier on the hard set `H_N` at the same endpoint
(Markov: at most `N/4` endpoints exceed `8C(K_N+1)`, so at least
`N/2` satisfy `e_N(n) < g_N/2` eventually; outside `H_N` the easy
mass already pays `g_N/2` by definition). The height bound
`(a+1)^(K_N+1) <= n-a` is correct since every prime factor of a
rough mark exceeds `a`. Scope is honestly labelled: the Lean core
proves only cross-multiplied tilt monotonicity and same-endpoint
payment arithmetic; the analytic mean and hard-set quantifier are
written only, using classical Chebyshev/Mertens. Hold reasons are
mechanical, not mathematical: exact-head CI queued, parent #118
draft with CI queued/cancelled, stacked base diverged from main.

## 2. Audit of #136 (two-sided scale gap)

The deterministic incidence budget (equations (2)-(3) there) checks
out step by step: owner product cap `K`, far-owner count
`h(Q_far) <= 2JRK/F`, near-owner charge `1/q <= 2JR/b` summed once
per owner against the localized sieve weight `S_loc`, per-blocker
incidence at most `2JK/q` (positive predecessor fixed, so at most
`H/q` later offsets, at most `K` target primes per offset), and
`B_bad <= (1 + 2JK) h(Q)`. The exponent arithmetic
`X^(4+1/4) (log X)^6 / u^6 = o(1/u)` for `u >= 4 X^(7/8)` is
correct. Within-target distinctness is exact: a blocker
`q > Y^A > J` dividing two cofactors `m-i`, `m-j` would divide
`j-i < J < q`. The analytic inputs are written only: #95 estimate
(4) (Suzuki exponential sum plus two upper sieves) for the
localization, and the #97 moment argument extended from `Y` to
`Y^A` for the rough-slot count. Neither is Lean-certified; the Lean
core is finite budget arithmetic. Hold reasons: exact-head CI
queued, parent #108 CI queued/cancelled, written dependencies
#95/#97 uncertified. The stated wall is the right one: aggregate
reuse across different targets `p` and sharing of earlier owners.

## 3. The capacity wall, quantified

Suppose the #136 conclusion holds in a dyadic block `(P, 2P]`,
`u = log P`, `J = floor((log Y)^2)`, `R = X^(1/4)`, `X = log n`:
good targets have reciprocal mass `~ (log 2)/u` and each forces at
least `c_A log Y` blocked slots with distinct blockers in
`(Y^A, p/R)`. Weighted slot demand is therefore
`>>_A (log Y)/u`. The best per-blocker capacity available from
#102/#136 counting is weighted incidence at most `2JK/q` with
`K << X/u`, so covering demand forces only

  h(Q_mid) >>_A 1 / (X log Y)

for the harmonic mass of middle blockers actually used. But the
harmonic supply in the whole interval `(Y^A, P/R)` is, by Mertens,

  log log(P/R) - log(A log Y) + o(1) = log(u / (A log Y)) + o(1),

larger than the forced threshold by a factor of order
`X log Y * log(u / log Y)`. Owner-budget charging does not close
this gap either: owners at offsets `b ~ JP` number `~ JP` at total
selected weight `O(1)`, each carrying up to `X/(A log Y)` labels
above `Y^A`. And within-target distinctness gives no global
injection: rectangular reuse (the same `s` blockers for every one
of `g` targets, distinct within each target) saturates per-blocker
capacity exactly `g`, and #147 realizes rectangular reuse in actual
anchored scans at uncontrolled CRT height. Conclusion: capacity,
distinctness, chronology, and owner budget together cannot flip
cross-prime reuse. Any successful argument must use arithmetic
incidence at the exact primorial (no CRT slack), e.g.
equidistribution of `floor(n/p) mod q` over the target block, or a
height bound showing rectangular reuse across a full dyadic block
forces endpoint height `>> n = P(Y)`.

## 4. Exact flip lemma (open)

At the same exact primorial `n = P(Y)`, in every complete dyadic
block of #136, prove one of: (a) an incidence bound
`sum_q inc(q) = o((log Y)/u)` over middle blockers with owner
deadline `b(q) < 2JP`, contradicting slot demand unless selected
weight grows; or (b) a height lower bound for near-rectangular
reuse across the block exceeding `log n`. Equivalently, rule out
the rectangular countermodel at primorial height. Averages over
endpoints, fixed-wheel CRT constructions, and per-target
distinctness alone do not suffice, by Sections 1-3.

## 5. Replay

    lean -DwarningAsError=true research/cross-prime-capacity-wall/CapacityWallCore.lean
    python3 research/cross-prime-capacity-wall/check_capacity_wall.py
    python3 -O research/cross-prime-capacity-wall/check_capacity_wall.py

Positive controls: actual anchored greedy scans (primorials
30..510510 and a fixed endpoint range), demanded slots covered by
per-blocker capacity, blockers `q > J` distinct within each target.
Falsifier: rectangular reuse saturating capacity `g`, capacity
`g-1` failing. Boundary: `s = 1` / `g = 1` rectangles, blocker
`q = 3 <= J = 5` repeating in one window (so `J < q` is necessary),
exact rational threshold equality and one step below.
