# Wheel-shadow contraction: localized acquisition and an anchor-only obstruction

Status: **Lean-certified finite theorems** (unconditional for the exact anchored greedy predicate); **written** reciprocal consequence; **computational** independent replay. No resolution of the full conjecture, no mathematical priority claim.

## Spec and dependencies

Base: `f1f50e81bb4cd59aa74103974ea60395b4770859`. Existing `research/AcquisitionFixedPoint.lean` defines `Greedy n S` with strict `d<n` and anchor zero, proves existence/uniqueness via `selected_greedy`, and supplies elementary prime and pairwise coprimality lemmas. Nothing from unmerged PRs is imported. Lean pin: `leanprover/lean4:v4.36.0`. Core Lean only.

Clean-room derivation preceded repository comparison. Draft #99 has close physical-row separation using anchor eligibility and reserved small primes. This module instead cancels the common stride and separates normalized labels, allows anchor witnesses explicitly, proves a Y-row injection from a SINGLE delayed prime, and localizes the last Y rows before a fixed prefix. Draft #125 cofactor-wheel amplification and #137 locked-wheel positive-owner reuse are related but not dependencies. The explicit anchor mask is a variant of the existing CRT-prefix idea; its use here proves a matching obstruction for the new localized injection.

## Theorems and hypothesis ledger

* `backward_shadow`: if selected b owns prime p and 0<tp<b, a=b-tp is rejected; a genuine earlier prime q divides both n-a and n-c for a selected c<a, but not n-b or t. Thus q<=a-c. (Exact greedy + arithmetic.)
* `wheel_shadow`, `wheel_shadow_gap`: all primes <=Y divide t, so q>Y and a>Y. (Additional wheel hypothesis.)
* `contracted_no_shared_prime`, `wheel_shadow_separation`: on two labels p<r with r-p<=Y and W*r<b, any shared witness divides W(r-p), is coprime to W, and thus divides r-p. Distinct witness primes follow; distinct owners do NOT follow. (Additional shared stride, label width.)
* `wheel_remainder_exclusion`: if W*p<=b then b%(W*p)>Y. A zero remainder conflicts with anchor; a positive remainder <=Y conflicts with wheel_shadow_gap. (Anchor explicitly needed at zero.)
* `wheel_stride_injection`: any Y consecutive positive multiples of W*p lying strictly behind selected b give Y distinct actual earlier witness primes. (Single p, full block fits.)
* `wheel_stride_prefix`: if W*p*Y<=b, take the LAST Y strides; every resulting witness and its owner are <W*p*Y, with prime >Y. This is at the SAME n. (Remainder exclusion + injection.)
* `mask_no_early_three`, `mask_witness_is_anchor`, `mask_prefix_smooth`: when n%3=2 and every prime <=M except 3 divides n, no selected b<=M acquires 3, every genuine rejected-prefix witness belongs to zero, and the positive selected prefix is precisely 3-smooth offsets. (Mask, exact greedy.)
* `threeFreeProduct_spec`, `locked_endpoint_spec`, `prime_has_owner`, `locked_anchor_sweep`: let D(M)=(3M+1) times the product of positive i<=M not divisible by 3, and n(M)=2D(M)^2. The mask holds at this explicit integer endpoint. For M=W*3*Y, the actual owner b of 3 lies beyond M, and the last Y wheel shadows admit Y distinct actual witness primes with ALL owners zero. (No CRT-existence assumption; exact endpoint construction, full-scan acquisition of prime 3, localized injection.)

## Written reciprocal consequence and exact wall

Let B=WpY. By localization, Y distinct primes larger than Y divide the product of the selected translates whose offsets are <B, including zero. If H is their count, (Y+1)^Y <= n^H. Since every positive such offset contributes at least 1/(B-1), H <= 1+(B-1)S(n). Hence

    Y log(Y+1) <= [1+(B-1) S(n)] log n.

This elementary inequality is written, not a Lean-checked real-log wrapper. It does not imply divergence. In particular the explicit n(M) family proves that no bound on positive reciprocal cost growing with witness count alone is possible: for each finite M all selected offsets up to M are powers of 3 (including 1), so their positive weight is <3/2 by the geometric series, and all Y forced witnesses may be anchor-owned. The n(M) are strictly increasing, but M is only a prefix cutoff; the tail from M+1 through n(M)-1 is uncontrolled. This does NOT construct a bounded subsequence for S(n).

Residual: a height-sensitive argument on the SAME endpoints must force diverging positive selected reciprocal cost after anchor and repeated positive-owner absorption, or give an explicit endpoint family with a uniformly bounded FULL tail. The localized injection, even together with the smooth-prefix obstruction, supplies neither. Do not substitute a truncated/forced sum for the full sum.

## Square completion follow-up

[SquareTailCompletion.lean](SquareTailCompletion.lean) adds nineteen audited finite declarations. For Q_M=threeFreeProduct M, s_M=2Q_M^2, and L>=max(M,3), the explicit endpoint n=2(Q_M+L!)^2 has the same cheap masked prefix, while every prime p>s_M with s_M+p<=L forces the actual selected offset s_M+p. All those offsets exceed M.

[SQUARE_TAIL.md](SQUARE_TAIL.md) proves the **written analytic falsifier**: each fixed mask admits even-square completions with arbitrarily large full tails, and an explicit diagonal has growing cutoffs, prefix weight below 3/2, and tail weight exceeding j. This disproves a uniform full-sum bound inferred only from the mask and square shape. The original fixed multiplier 3M+1 remains a separate unresolved construction. The positive signed-wheel mechanism is credited to PR123 and the exact signed prefix to PR162; neither unmerged branch is imported.

[LockedGateObstruction.lean](LockedGateObstruction.lean) adds six audited declarations proving the exact limitation at the original fixed family: for every M>=2 the positive-shift wheel certificate is impossible at s_M=2Q_M^2. Its period factors into s_M*(3M)*(3M+2); the candidate prime is too large to divide it, with M=3 handled by the missing wheel prime 5. This rules out the certificate, not the selections: offset 19 is checked as selected at n=392 and n=800. M=1 is a positive boundary exception.

The new independent replay uses actual integer gcds for five completions, checks each missing-hypothesis minimum, and includes a perturbation preserving the small mask while breaking the larger wheel. It computes the complete n=8 falsifier, S(8)=176/105>3/2. Huge endpoints are finite-prefix checks only.

## Reproduction

    bash research/wheel-shadow/check.sh

Builds the exact dependency and all three modules with warnings fatal and no external Mathlib package. Audits all forty named declarations against only propext, Classical.choice, Quot.sound; checks source for admissions/custom axioms. Python exact factor-owner scan over n=2..1500, independent gcd-scan crosschecks and normal/optimized replay, plus kernel-decidable small prefix fixtures. Five huge mask endpoints: prefix scans only, not full tails. First unfiltered common witness n=44; first actual contracted pair beyond physical spacing n=1248; first two-row sweep n=40; first positive-owner-only feasible sweep n=41; first both anchor-only n=45. Minima are for the enumerated wheel family and respective predicates, not arbitrary variants.

Exact-head Actions checks out the PR head SHA (not the synthetic merge commit). No merge or upstream submission.
