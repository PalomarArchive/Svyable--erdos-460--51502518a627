# Verification of deadline-support progress

Verified proof revision: `3c62f0b27f1d6970d04ceffd2d20c07fa11758bd`.
Proof-tree Git object: `956e4bc29226063613664ffb1cce2dec9e4bb58d`.
Lean release: **4.36.0**, compiler commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

A fresh isolated Linux VM downloaded that exact public source revision
and the pinned official Lean release. It ran the unchanged command

```bash
bash research/cofactor-deadline/check.sh
```

The complete replay returned **exit 0**. A second identical scoped replay
captured the full transcript in [support-check.log](support-check.log).
The transcript SHA-256 is
`c043056692ea2904af837587dfc5232344b900f70ec861266a5a099bf8287409`.

## Checked scope

- The merged AcquisitionFixedPoint dependency and all eight package
  modules were compiled freshly, with warnings treated as errors.
- All **91 named transitive axiom reports** passed the strict audit. The
  allowed set is exactly propext, Classical.choice and Quot.sound;
  declarations with fewer axioms or no axioms are accepted.
- All eight package modules passed independent leanchecker replay.
- Source scans rejected admissions, custom axiom declarations and
  native_decide in every package module.
- Both replay.py and support_replay.py passed in normal and optimized
  Python. Each new-regression mode checked 4,500 actual gcd/factor prefix
  histories, 75,746 prime-deadline supports, seven essential-hypothesis
  controls and the n=2929 selected-but-not-forced control.
- The deterministic packing replay produced 4,500 legal families, mostly
  empty: there were four nonempty ticket additions. This is finite
  regression coverage, not evidence of a uniform growth rate.
- The n=4469 added mass 1/58 and actual selection of58 are Lean theorems.
  The displayed large rational evaluations and the prime endpoint14759
  gain1/118 are computational controls, not separately kernel-enumerated
  numerical identities.

The isolated runner was removed after retrieving and hash-verifying the
transcript. The original workspace replay stalled while loading imports
and was interrupted; it is not the source of this successful evidence.
No Mathlib/Lake-wide build or analytic certification is implied.

The dedicated GitHub Actions job is a separate gate. At the recorded
update, [the run for this proof revision](https://github.com/Svyable/erdos-460/actions/runs/48986955970)
was queued; it is not claimed green. The later documentation/evidence
commit changes no Lean source, regression script or workflow.

## Mathematical status

The uniform `ShallowPackingDivergence` premise remains open. The finite
packing bound and its all-endpoint implication do not prove that premise.
No full divergence or bounded full-sum endpoint sequence is claimed.
