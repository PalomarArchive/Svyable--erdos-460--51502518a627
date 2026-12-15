# Erdős #460 — leap across the bridge, build it back

2026-12-11. Sven: "leap across the bridge then build it back."
Labels: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN = human proof / cited input. CONDITIONAL = hypothesis named,
not proved. OPEN = not proved. No resolution or novelty claimed.
Base: main `5e49ebc` (PR #44 merged), Lean 4.36.0. Builds on PR #43
(escape window, written sieve tail), PR #46 (Lean greedy core),
PR #50 (middle-band wall: APR obstruction, owner capacity, CRT cost).

Method: assume each side of the bridge in turn, derive what the far
side forces, then walk back naming every missing lemma in order of
leverage. The Lean core (`BridgeBackCore.lean`, PURE) certifies only
the abstract bookkeeping; all analytic content lives in the named
hypotheses. Clone inherits the plan, never the status.

## Leap 1 — assume APR (positive side)

APR (PR #50, OPEN): along primorials n = P(Y),
sum over active ell in (Y, Y^2] of S(ell) <= log 2 - eps, where
S(ell) = sum of 1/p over primes p in (ell, Y^2], p = n (mod ell).

Far side, derived backwards:
1. First-block accepted mass >= eps. (PURE shape:
   `accepted_ge_of_apr`.) This kills o(1) first-block suppression
   along primorials — and nothing more. One block is not divergence.
2. Divergence needs the iteration: J blocks each accepting >= eps
   give >= J*eps (PURE: `blocks_ge`), and J ~ Y/(2 log Y) blocks
   fill the middle. So the real positive target is APR_j for block
   (Y^j, Y^{j+1}] with sum_j eps_j -> infinity — uniform eps_j >= eps
   is sufficient, eps_j ~ 1/j is not (that is exactly the shell
   price). Missing lemma P1: block-j classification. For j >= 2,
   rough offsets are no longer prime (products of two primes > Y
   enter at Y^2), so S(ell) must be replaced by a rough-number
   AP mass and the owner rule re-derived. This is where the first
   block's clean prime structure dies; nobody has priced it.
3. Even APR_j for all j along primorials proves divergence only on
   primorials. The original statement is pointwise at all large n.
   Missing lemma P2: transfer from primorial starts to arbitrary n,
   or an APR analogue with n-dependent active set. The shift
   U(n+1) = {1} u (1 + B(n)) (PR #43 written, PR #46 Lean core)
   equates anchored/unanchored but does not move n to a primorial.
4. Averaged APR does not substitute: an average over Y or over n
   with margin eps is compatible with a sparse subsequence where
   accepted mass -> 0 (PURE abstract warning: `altSeq_pair`,
   pair-average exactly 1, zeros infinitely often). This is the
   #1201 lesson imported exactly: Chojecki's liminf/density reading
   vs Tao's natural-density objection is the same quantifier gap.
   Missing lemma P3: pointwise uniformity in the residue n mod ell
   for active ell beyond BV level — the analytic heart, unchanged.

## Leap 2 — assume bounded middle (negative side)

MiddleBound (OPEN): exists C and Y_j -> infinity with
W_{P(Y_j)}((Y_j, sqrt(P(Y_j)))) <= C.

Far side, derived backwards:
1. With prefix weight 1 (PR #43/#46) and tail O(1) (PR #43 written
   Selberg), total W <= 1 + C + O(1) along P(Y_j): divergence is
   refuted. (PURE shape: `total_le_of_parts`.) This is a complete
   disproof modulo the one hypothesis — the cheapest full
   resolution shape available on either side.
2. Necessary condition per suppressed block: active charge must
   cover all but eps of total prime mass (PURE:
   `charge_covers_of_suppressed`). Expected charge is
   (log 2)^2/2 = 0.240 against total log 2 = 0.693, so suppression
   requires charge ~2.9x its expected value in the first block, and
   analogous over-coverage in every block simultaneously.
3. Owner capacity: each active ell has a unique owner c, and
   sum of log ell over ell active for c is < log n (PR #50 PURE
   CRT cost). Over-coverage therefore needs many owners each
   carrying near-capacity active sets with residues n mod ell
   aligned to block expensive primes. Missing lemma N1: a
   many-owner activation construction with log log n = O(log Y)
   beating the owner-1 tradeoff (PR #50 killed owner-1: modulus
   cost paid in log log n currency). Missing lemma N2: lower bound
   showing many-owner activation still overpays — that would kill
   the negative side and is equivalent in strength to APR.
4. Data check (COMPUTATIONAL, prior passes): primorial middle mass
   grows 0.747 -> 1.173 (Y=19..41), ~1.266 at Y=47 (Astra trace,
   independently matched). No saturation; MiddleBound is
   consistent with data only if growth is log log-shaped and
   eventually stops, which no current mechanism predicts.

## The collision (why exactly one leap can land)

PURE `middle_bound_excludes_many_blocks`: MiddleBound C plus
J > C/eps blocks each accepting >= eps is False. So iterated APR
(P1+P3) and MiddleBound (N1) are mutually exclusive, and the
missing-lemma list is exhaustive at this granularity: prove P1+P3
(+P2 for all n) for divergence, or N1 for disproof, or N2 to kill
the negative side. There is no fourth shape at block granularity.

## Bridge to Sidon anchored owner (clone plan, not status)

Sidon Joint 2's surviving statistic is anchored and location-
sensitive: J(A,S,W) is not determined by lag counts (homometric
witness 3 != 2, erdos-30 PR #36). The 460 owner charge has the same
shape: blocked mass is charged to active ell, each ell anchored at
its unique owner c with residue n mod ell; total charge alone does
not determine blocked mass because overlaps (PR #50: p=107, two
witnesses) depend on owner locations. PURE finite shadow:
`owner_location_matters` — same charge multiset, different anchor
weights, different weighted sum. Clone candidate: an anchored
owner statistic for 460, sum over active ell of w(owner(ell)) S(ell)
with w decaying in owner size, tested against the naive charge
bound the way J(A,S,W) was tested against |S|W. Promotion test:
anchored charge bound strictly below log 2 - eps on exact primorial
data Y=20..150 where naive charge bound is not. Status: candidate
analogy, zero proof status transferred.

## Missing lemmas, ranked by leverage

1. P3/N2 (same gate, two faces): active-prime AP mass beyond BV
   level, pointwise in residue — or an owner-capacity argument
   replacing it. Flips the whole problem.
2. N1: many-owner activation construction. Flips negative side
   alone; cheapest disproof if it exists.
3. P1: block-j (j>=2) rough classification + owner rule. Needed
   for any positive iteration; purely structural, no analysis.
4. P2: primorial-to-arbitrary-n transfer. Needed only after P1+P3.
5. Anchored-owner statistic promotion test (computational, cheap).

## Verification

- `lean -DwarningAsError=true BridgeBackCore.lean` (4.36.0,
  core-only): exit 0, zero sorry; axioms subsets of
  [propext, Quot.sound] (owner_location_matters: none).
- `python3 check_bridge_back.py` and `python3 -O ...`: PASS.
  Positive (APR margin), falsifier (suppression vs APR),
  boundary (eps=0 vacuous, single block vs C) controls, exact
  Fractions, explicit raises.
- Independent re-derivation: collision threshold J = floor(C/eps)+1
  sharp in checker; expected charge (log 2)^2/2 = 0.2402, margin
  to log 2 is 0.4529 — APR eps can be large if the heuristic holds.

Residual: APR, MiddleBound, P1, P2, P3, N1, N2 all OPEN. This note
proves the bookkeeping skeleton and the exhaustiveness of the
missing-lemma list at block granularity, nothing analytic.
