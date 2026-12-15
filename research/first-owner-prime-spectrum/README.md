# Erdős #460: prove the exact prime spectrum and sharp product for the first owner

In the strict finite scan, under either zero-anchor convention, the later prime-valued candidates blocked by offset one are exactly the proper prime divisors of n-1, and no other selected offset also blocks any of them. Their product divides n-1 and equals it for squarefree composite n-1. Related precedent: this repository's PR #247 proves the more general residue sieve; this packet concerns exact prime-value ownership and its sharp product. Does not settle unrestricted Erdős #460. Independently replayed both scan conventions for 2 ≤ n ≤ 500.

This is a standalone research packet. AI assisted proof development and checking. No historical priority claim.

## Replay

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true FirstOwnerPrimeSpectrum.lean
```

The CI audit requires 8 named results to use only permitted standard axioms. The proof source has no admissions or native evaluation.
