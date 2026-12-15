# Sharp half-rough multiplicity wall (PURE, anchored)

For every K and H there are an odd prime q and an even n > max(H,2q+1).
At a=2q+1, the mark n-a is coprime to n and has least prime q.
The actual strict anchored greedy scan selects 1, rejects a, and the only
prime shared with an earlier selected mark is q. At least K distinct
primes p in (q,2q] divide n-a and each is acquired at a later selected
offset t <= n-p.

The proof uses finite CRT, parity, the genuine prime-mark deadline,
and Mathlib's elementary divergence of prime reciprocals to establish
unbounded dyadic prime cardinalities. See unbounded_sharp_half_wall.
The exact Greedy and selected definitions are copied from AcquisitionFixedPoint
rather than relying on a relaxed owner assignment.

Related concurrent PR #113 states a written sharp half-rough obstruction,
including an unanchored variant. This PR supplies an independently
kernel-checked anchored theorem and the unique-blocker strengthening;
it does not claim the unanchored theorem. It also does not assert that
the many prime labels have distinct future owner offsets.

This rules out a constant cap on delayed prime labels per rejected row
even arbitrarily close to half-roughness. It does not violate the
height-sensitive product bound: q times the product of the distinct
target primes divides n-a. It does not supply a bounded whole-weight
subsequence or disprove a weighted aggregate capacity bound.

Replay: Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55,
lean -DwarningAsError=true research/sharp-half-wall/HalfWall.lean
with the pinned Mathlib LEAN_PATH. See replay.log and independent CI.
The repository's default 4.36 build is not claimed locally.
