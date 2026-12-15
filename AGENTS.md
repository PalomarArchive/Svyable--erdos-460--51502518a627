# AGENTS.md — Erdős 460 proof doctrine

## Specification before tactics

Use scan → spec → define → attack → concentrate → certify → reduce.
Start from the exact desired theorem, list missing lemmas, then inspect
the existing local formalization before choosing the highest-value gap.
Prefer a small exact lemma to a large speculative argument. No public web
research is required for the current first-principles pass.

## Proof-status boundary

- Preserve the two greedy conventions and the distinction between full
  truncated weight and proper-only weight. Do not silently weaken targets.
- An unconditional theorem may use proved library theorems and explicit
  ordinary mathematical input conditions (e.g. finite prime sets), not
  conjectural hypotheses, an unproved analytic estimate, or an admission.
- A reduction from target A to subproblem B must prove B implies A.
  Record the remaining B; do not relabel A as solved.
- Pyramid → Bridge → Clone: a clone inherits a plan, not proof status.
  Record the exact hypotheses transferred and the target-side obligations.
- Challenge and ProgressionChallenge intentionally contain statement
  placeholders for Comparator. Keep these separate from proved modules.
  Never import either challenge into a certified proof path.
- No sorry, admit, custom axioms, native_decide, or untrusted proof bypasses
  in new certified theorem paths. Check transitive axioms: only propext,
  Classical.choice and Quot.sound are allowed.
- Every candidate remains a candidate until an exact-head Lean build,
  named transitive-axiom audit and applicable independent Comparator
  replay pass. Tests do not prove an infinite theorem.
- Do not claim Palomar registration, novelty, third-party approval or
  complete resolution unless separately established. Preserve attribution.

## Automated QA

Add executable kernel-checked edge cases and, where appropriate, finite
exhaustive independent oracles. Exercise empty sets, singleton sets,
cutoff boundaries, modulus two, coincident residues, differing activation
flags, and the diagonal separately from off-diagonal pair sums.
Prefer reproducible CI logs to prose claims. Keep the existing analytic and
progression audits intact. Do not merge a change on the assumption that CI
will pass; verify its exact revision and respect repository protections.

## Current frontier

ActivatedMoments connects the existing unequal-cutoff product counts to
the finite weighted first and second moments and diagonal. Its CI is
separate from the existing submission scope. Next prove the ordered-pair
decomposition, apply the off-diagonal bound, discharge the actual weight
monotonicity, and prove CRT transport to integer residues. Only then can a
density/limiting statement be considered. None of those further bridges
is certified merely by this module.

## Executable scan and transport

- Keep the full, rough-only and proper-only questions distinct. Check both
  initial-zero conventions at 0 and 1, empty sets, saturated cutoffs and prime 2.
- Separate the scan/specification bridge, integer CRT transport, unequal-cutoff
  second moments and the density limit. Fixed-cutoff obstructions alone do
  not settle the growing-cutoff question.
- Preserve logs and commit IDs. For submissions pin the toolchain, dependencies,
  statement and public commit, then reproduce the proof and Comparator results
  at that commit. Preserve licensing, provenance and author authorization.
  Do not submit or register automatically.
