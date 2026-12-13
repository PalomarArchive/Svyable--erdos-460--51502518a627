# Centered rough finite kernel audit

This standalone project pins Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
It excludes the root project's analytic and TauCeti dependencies.

## Scope

`CenteredBracketing.lean` proves, for an arbitrary finite probability law
and pointwise lower <= target <= upper,

    Var(target) <= Var(lower) + Var(upper)
        + 2 (E target - E lower)(E upper - E target)
    Var(target) <= Var(lower) + Var(upper) + (E upper - E lower)^2/2.

The half coefficient is sharp: the uniform two-point law with
lower=(-1,0), target=(-1,1), upper=(0,1) realizes equality.
The Lean fixture verifies normalization, the actual bracket, all six moments,
equality, and rejection of every coefficient smaller than one half.
No independence is assumed.

`ExactSieveRows.lean` proves that a positive divisor mixture with
sum c(s)/s=1 has nonpositive covariance on every complete decreasing row,
including row-dependent spectra. It proves the variance bound only after
an exact covariance expansion is supplied as an explicit hypothesis.
Local prime factors, including the zero base factor at prime two, are audited.

## Ownership correction

The repository already contains a written centered a.s./L1 argument in
`research/RoughCenteredFluctuations.md` and the stronger exact CRT
row-sign argument in `research/FullVarianceLogShells.md` section 1.
The latter already supports a better Haar-model L2 tail than the auxiliary
dyadic sandwich note. No novelty is claimed for centered convergence or
the row-sign mechanism. These files turn finite parts of the existing
written mathematics into explicit Lean declarations and expose their
remaining bridge hypotheses.

## Remaining mathematical boundary

This project does not instantiate every spectrum with actual CRT pair
probabilities, formalize the infinite L2 limit, or control bounded-cost
exceptional endpoints in pointwise Erdős #460. Passing this audit cannot
be transferred to those statements.

## Reproduction

    cd research/centered-rough
    lake exe cache get
    lake build CenteredBracketing ExactSieveRows
    lake env lean -DwarningAsError=true ../../CenteredBracketing.lean > bracketing-axioms.log
    lake env lean -DwarningAsError=true ../../ExactSieveRows.lean > row-axioms.log
    python3 audit_axioms.py bracketing-axioms.log row-axioms.log
    python3 check_finite.py
    python3 -O check_finite.py

The workflow checks out the actual PR head. The axiom guard requires all
20 named declaration outputs and permits only propext, Classical.choice,
and Quot.sound. Its status applies only to the full SHA in
verified-head.txt. An unexecuted workflow is not verification evidence.
