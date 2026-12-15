# Erdős 460: proper-only nondivergence

**Lean 4.36 migration candidate, not a registered result.** The analytic input is Eric Li's June 2026 paper, [An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem](https://arxiv.org/abs/2606.17955), and its [MIT-licensed Lean formalization at 2fb556fbe1d9ed4ff30eaf6cf4924d641a63cbc7](https://github.com/ericlisg/erdos1210partial-lean/tree/2fb556fbe1d9ed4ff30eaf6cf4924d641a63cbc7). No analytic priority or source author endorsement is asserted.

## Mathematical statement and proof

Fix n. In translated coordinates m=n-a, the finite greedy set A consists of pairwise coprime elements of [1,n). Scan m from n-1 down to 1, adding each element coprime to the previously selected ones; in the database convention require coprimality with n as well. This is equivalent to scanning offsets upward from 1. The Boolean includeZero selects the convention. The predicate Greedy expresses both acceptance and pairwise admissibility, without involving the irrelevant tail a>=n. A finite scan exists for each n. `Finite.lean` gives `greedy_exists_unique` for the finite rule. `OffsetTransport.lean` connects the infinite offset rule to finite prefixes via `offsetPrefix_greedy` and `greedy_eq_canonicalPrefix`.

Let R(n) be all m in [1,n) with no prime divisor <=n-m. Every m in R(n) is forced: if m<b<=n and a prime p divides both m and b, then p divides b-m, so p<=b-m<=n-m, a contradiction. This also handles the optional initial n. The translate 1 is always rough.

Write W(n,A) for the sum of 1/(n-m) over m in A, L(n)=W(n,R(n)), and M(n) for Li's maximum over all pairwise coprime translated sets. If R(n) is contained in A, then the proper-only contribution P(n,A)=W(n,A\R(n)) satisfies
0 <= P(n,A)=W(n,A)-L(n)<=M(n)-L(n).
Li proves both prefix sums of M and L equal exp(-gamma) N log(log N)+O(N). Subtracting shows the proper-only prefix sum is O(N), uniformly over all admissible families containing R(n). Consequently a single constant bounds the proper sum at arbitrarily large n, in both greedy conventions. Indeed a dyadic interval (m,2m] cannot have every P(n)>2C+1 if the prefix bound is C(2m).

This gives a negative answer to the proper-only subsidiary question, not the full truncated divergence question and not pointwise boundedness. The almost-all asymptotic for the full and rough-only sums is not included in this candidate. Prior-art checking for the exact corollary remains incomplete.

## Formal verification and submission gates

- Challenge imports Mathlib only; Solution imports the pinned analytic theorem dependency. Five theorem targets and six definition targets are listed for Comparator. The Lean 4.36 port of this candidate, authored without admissions, passed exact-head CI on PR #2: `lake build Solution`, an axiom audit of the five Comparator theorems (only `propext`, `Classical.choice`, `Quot.sound`), and independent Comparator replay, at commit `7ee3920ba553aa401fb6ad3a8c3d07e6c32d3e72` (same tree as merge `f3bf420b48209e1ee00e9775bb07393bc19bd1cc`). The passing push run is https://github.com/Svyable/erdos-460/actions/runs/47710883213; the matching pull-request run is https://github.com/Svyable/erdos-460/actions/runs/47710887739.
- That port is on main (PR #2), with Lean/Mathlib 4.36.0 and PrimeNumberTheoremAnd pinned to its matching release commit. The original Lean 4.32 source-version remains in PR #1. After later merges, the root `lean.yml` job was retargeted to the Mathlib-only oscillation candidate, so main stopped rerunning the full analytic Solution audit until PR #16 restored it (merge `7c4faa69b012fbaa4bf95d9cd7e238527954a5d9`; its audit passed at head `82d0a9102a21d195554f41071b3afdf679e42ca7`: build, five-theorem axiom audit, and Comparator replay, run https://github.com/Svyable/erdos-460/actions/runs/47838160861). Oscillation and independent progression replay were green on main at `70036b8b` (runs https://github.com/Svyable/erdos-460/actions/runs/47835500343 and https://github.com/Svyable/erdos-460/actions/runs/47835503121).
- No proof escapes or custom axioms are intended. Challenge's five deliberate statement holes are separate from Solution. Verify the exact transitive axioms rather than relying on the source README's claims.
- Record substantive formalization provenance and authorization accurately. The imported analytic development is Li's; the new bridge and corollary are developed here with AI assistance. If registry policy requires source maintainer approval, obtain it before submitting. No approval has been claimed.
- Submit only a verified public full commit SHA at https://submit.palomar-registry.org/ after these gates; retain the private status URL. Registration follows successful mechanical/editorial review and an explicit registration action.

Sources: [Erdős 460 and its discussion](https://www.erdosproblems.com/forum/thread/460), [Erdős 1210](https://www.erdosproblems.com/1210), [Li's paper](https://arxiv.org/abs/2606.17955), [our earlier #460 working note](https://erdos460paper.lovable.app/), [Palomar instructions](https://palomar-registry.org/how-to-submit).

## Port scope

Copied 35 analytic modules used by the observed source-version build, with public module interfaces. Adapted the finite-product comparison to Mathlib 4.36. Copied one Apache-2.0 upstream module with two elaboration fixes, to avoid rebuilding or modifying the entire external dependency. The source copies and license notices are committed; no generated proof or hidden build-time patch is required. The port commit is certified by the Lean 4.36 port audit cited above; later main revisions are not certified by that run.

## Elementary proper-only oscillation (Mathlib-only)

See [complete written argument and prior art](research/ElementaryProper.md). The Mathlib-only Lean source is a candidate for the limsup direction; the stronger elementary mean argument is not yet formalized. No Palomar registration or novelty claim. The analytic proper-only negative result above is the Lean 4.36 port landed from PR #2; the original Lean 4.32 candidate is retained in PR #1 for provenance.

## Further mathematical result

[Proper-only limiting law](research/ProperLimitingLaw.md): elementary written proof of weak convergence, convergence of means, positive-density high values and an exponential upper tail of the limiting distribution in both greedy conventions. The new uniform asymptotic L1 tail estimate holds even for arbitrary admissible families. This result is not yet formalized or independently reviewed.

## Zero-liminf frontier

[Residue suppression and conditional progression means](research/ZeroLiminf.md): written proof candidate of liminf zero in both conventions, with quantitative bound O((1+log log y)/log y) and positive lower density of arbitrarily small values. Two finite suppression lemmas have Lean candidates; full analytic formalization and independent review pending. No novelty or Palomar registration claimed.

[Elementary zero-liminf proof](research/ElementaryZeroLiminf.md): removes the uniform sieve and Mertens inputs by conditioning the limiting law and using smaller periodic prime products. Written proof only. The finite offset periodicity and high-value arithmetic progression now have Lean candidates; exact-head CI/audit required.

## No atom at zero

[Finite random-sieve second-moment reduction](research/NoAtomAtZero.md): written proof candidate of zero mass at zero and a direct finite-density small-value bound, using only finite CRT, elementary prime products, and a pair-correlation estimate. Deterministic witness and reservation lemmas have Lean candidates; second moment and density formalization remain outstanding. No novelty or registration claim.

## Exact-zero classification

[Deterministic prime-interval reduction](research/ExactZero.md): eventual strict positivity and exact finite zero lists using Nagura's classical interval theorem plus a small reproducible computation; the interval implication and abstract finite second-moment inequality are Mathlib-only Lean candidates. The full classification is not yet formalized.

## Prime reservation and full-sum obstruction

[Exact reservation reduction and local obstruction](research/PrimeReservationAndLocalObstruction.md): proper emptiness iff all primes below n are reserved; sharp minimum finite-prefix weights for the full question in both conventions; algebraic reduction of the second-moment pair count. Lean candidates, not yet exact-head verified.

## Independent sieve-counting library

`SieveCounts.lean` isolates exact one-offset and two-offset product-space cardinalities, the local pair-correlation factors, and a telescoping bound. Separate `Finite sieve count audit` CI checks it independently of the greedy proof. CRT transport, divisor expansion and global density remain unformalized; no verification claim before CI.

## Executable greedy scan and exact reservation bridge

`GreedyScan.lean` adds a computable descending scan, a universal prefix invariant, terminal agreement with the finite greedy specification, uniqueness of the proper translate consuming each nonreserved prime, the sharper lower bound 1/(n-p) from any such prime p<n, and the exact real-valued zero/reservation equivalence. These are unconditional finite theorem candidates; the new `Greedy scan proof and QA` workflow builds them, runs kernel-reduced boundary tests and audits their transitive axioms. Certification requires a passing run at the exact submitted head. No claim about the infinite-sequence transport, limiting law or full divergence follows from these finite results.
