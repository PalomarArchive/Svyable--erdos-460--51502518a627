# Review map for the #460 variance draft

This is a **written research** package, not a verified resolution of the pointwise conjecture and not a Palomar submission. Keep the existing root Challenge, Solution and Comparator untouched.

1. [Variance shell proof](FullVarianceLogShells.md): review the uniform one-/two-form beta-sieve hypotheses and endpoint clipping. Replay the signed finite rows with `node research/log-shell-prefix-check.mjs` (5,116 exact prefixes).
2. [Short intervals](ShortIntervalsAndProperTail.md), [fixed-residue means](FullRoughResidueMeans.md): check the order of limits (fixed modulus and fixed power intervals first), then the shifted CRT and parity replays. The untruncated full fluctuation law is still open.
3. [Centered oscillation](CenteredGreedyOscillation.md), [Haar tail](HaarRoughTripleTails.md): both use the [shared uniform primorial bias lemma](UniformPrimorialBias.md). The lower density estimates have a **fixed** deviation threshold as N tends to infinity. The sharp iterated-log slope is for the left tail of the Haar self-rough law, not for the whole integer sequence.
4. Run `node research/translated-interval-crt-check.mjs`, `node research/full-rough-parity-check.mjs`, and `node research/primorial-oscillation-check.mjs`. These check finite residue counts, alternating bounds and finite forcing only.
5. Run `lake env lean research/FullRoughParityCertificate.lean` on the repository pin. The standalone four ground declarations already passed Lean 4.35.0-rc2 with **no axioms**; production-pin replay and the analytic transfer are separate gates. This certificate does not establish the alternating-series representation of the parity limit.
6. Require green exact-head baseline CI and paper review before marking ready; do not present a green root Comparator as certification of these analytic notes.
