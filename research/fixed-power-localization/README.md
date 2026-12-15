# Fixed-power localization of the full pointwise problem

Base: 4f410df0fdccd9ab2bbe7ccd7735338f808b9786.
Source of the analytic estimates: Eric Li, arXiv:2606.17955, and the
existing port in this repository, not new analytic theorems here.

For a fixed integer r>=1, write J=floor(log_2 n), k=floor(J/r),
Y=2^k. Define W_<Y and W_>=Y by partitioning the same selected
Finset of translated marks by n-a<Y and n-a>=Y.

For n>=2^r, Y>=2 and log n <= 2r log Y.
Weak Mertens for the strict prime prefix with error E bounds the
prime harmonic band [Y,n) by 2E+log(2r).
The existing PowerTail prime assignment inequality gives
W_>=Y <= primeBand(n,Y)+1+roughResidual(n,Y).
The existing dyadic upper-bound sieve gives the latter residual
<= C(J+1)/(k log 2) <= 2r C/log 2.

Thus the tail is bounded uniformly over n and all admissible sets:
B_r = 2E+log(2r)+1+2r C/log 2, with E adjusted by one if Mertens uses
inclusive prime endpoints. No independence, averaging, or primorial
restriction. The full divergence statement is equivalent to the
short-prefix statement for each fixed r. Rough-only divergence is
separately equivalent to its own short-prefix divergence. These two
questions are not identified with each other.

Certification:
- FixedPowerLocalCore.lean: nine local audits, Lean 4.35.0-rc2,
  warningAsError=true, exit 0, standard axioms only. The exact analytic
  hypotheses remain explicit in this locally certified core.
- Integration.lean: uses the named theorems in PowerTail and
  MertensBridge and actual Finite definitions; local interface replay
  checked the proof shape with copies of definitions and explicit
  hypotheses standing for the imported theorems. That is not a build of
  the actual analytic modules. The real-import integration requires
  pinned 4.36.0 CI; no unconditional integration certification claimed
  yet. The separate replay log is from that interface-only check.
- check.sh builds the exact dependencies and audits all 13 declarations.

Remaining decisive target: for some fixed r (equivalently each fixed r,
once integration is certified), prove uniform divergence of
shortWeight n (cut r n) (A n), or construct an unbounded sequence with
this short weight bounded. The rough-only route is sufficient but not
necessary. The tail localization does not remove the small-offset
sieve parity/correlation obstruction or certify the analytic joint
lower bound of PR #106. No solution, novelty or Palomar claim.
