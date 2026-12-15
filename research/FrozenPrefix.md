# Frozen acquisition prefixes and global delayed masks

Status: unconditional finite Lean theorems; NOT a resolution of Erdős #460.
Parent: `12d36a8b829363971582cb29063fbb121b6610a1` (PR #238). All dependency blobs matched the
parent tree before compiling:
- `SecondWindow.lean`: `a6317dd2c010013f9b217f475ec29e9ee9b4da8d`
- `FourQ.lean`: `89e9787a7076d7477aeae7d23b85bf87ce7c163e`
- `AcquisitionFixedPoint.lean`: `8f72fe48981c6466fd41659726ad9fea33f56ea1`

## Exact results

Use the repository's core-only `Erdos460.Acquisition.Schedule n tau`
with its proven equivalence to the strict anchor-included greedy scan.
The sentinel n denotes a prime not acquired below n.

**1. Global delayed mask.** For even n and 0<d<n,

    Fresh n tau d
      iff gcd(n-d,n)=1
          and for every prime p dividing n-d, d < tau(p)+2p.

In particular one can transport the entire support (and exact rational
reciprocal cost) using `full_lagged_support_eq` and
`full_lagged_cost_eq`. This uses no fixed-ratio window, no assumption
on n's prime support, and no averaging. The anchor test is essential:
an anchor owner at zero does not obey the positive-owner parity gap.

**2. Arbitrarily located rough slab.** Let H<d<n and d<=H+2R, where
all prime factors of n-d are at least R. Then

    Fresh n tau d iff every prime p | (n-d) satisfies tau(p)>H.

Equivalently, rejection iff some such p has an actual owner by H.
Thus the entire rough target list in the slab has exactly the survivor
support of the historical mask. This also holds for a different cut
H(d) and roughness R(d) on each target, via `adaptive_support_eq`.
The source theorem proves equality of lists, so any assigned weights
transport without approximation, including harmonic weights. If targets
are duplicated in a list, both sides count the same duplicates; use a
duplicate-free list for an ordinary set sum.

**3. Interface bridge.** `positive_rule` and `schedule_fourq_iff`
certify that the earlier four-q theorem holds for the repository's
actual acquisition schedule. This is the core-only acquisition and
translated-predicate interface, NOT the separate Mathlib Finset
`Erdos460.Greedy true` transport.

## Proof mechanism

Two positive anchor-eligible marks at even n are odd. Any positive
common divisor p of both is odd. Their offset difference is a
positive even multiple of p, hence at least 2p. The acquired owner
of any candidate prime p that could reject d is therefore at most
d-2p; if the anchor coprimality test passes, the owner cannot be zero.
Conversely, an acquired earlier owner of p dividing the candidate
mark necessarily rejects it. The canonical schedule's owns and
Fresh equivalence eliminate all artificial owner assignments.

The rough-slab cutoff follows immediately: if p>=R and d<=H+2R,
every possible positive blocking owner is at most H. Anchor factors
are already included in the historical mask (tau(p)=0).

**Sharp boundary:** at n=14, H=4, R=3, d=11=H+2R+1, the mark is 3,
and 3 is acquired at offset 5, where the mark is 9. The frozen mask
at 4 passes the candidate, but the actual scan rejects it. Lean
certifies this for every actual Schedule 14 tau.

## Verification

Lean 4.36.0 with warnings as errors, from an isolated directory with
the three dependency blobs above:

    export LEAN_PATH="$PWD"
    lean -DwarningAsError=true -o SecondWindow.olean SecondWindow.lean
    lean -DwarningAsError=true -o FourQ.olean FourQ.lean
    lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    lean -DwarningAsError=true FrozenPrefix.lean

All four commands exited 0. Fourteen printed declarations in the new
file use only the standard transitive axioms propext, Classical.choice,
Quot.sound, or none (anchor_owner). No custom axioms or admitted proofs.

Independent direct-gcd and prime-reservation replay passed in both
normal and optimized Python: 251,954 lagged decisions; 1,341,558
frozen snapshot decisions; 500 complete even endpoints and 6
primorial prefixes. The prefix replays do not certify the full sums
at the large primorial endpoints.

## What remains

This is an exact **cost transport**, not yet a lower bound. At even n,
let D(n) be any duplicate-free list of rough targets satisfying the
adaptive hypotheses with a cut H(d). Then the full greedy cost is at
least the sum of 1/d over d in D(n) for which no prime divisor p of
n-d has tau(p)<=H(d). The remaining positive-lane task is to choose
such D(n) and prove that this frozen-survivor sum tends to infinity
uniformly in the SAME endpoint n, using the actual schedule and its
arithmetic restrictions. Exact masks alone do not provide that bound.
The general all-n theorem also needs an odd-endpoint argument.
A bounded subsequence is not constructed here. No priority or
Palomar registration claim. CI must be checked at the new exact head.
