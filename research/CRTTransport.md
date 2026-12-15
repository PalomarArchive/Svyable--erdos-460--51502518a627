# Finite CRT transport: reduction certificate candidate

Status: source proof candidate; require exact-head Lean CI and axiom audit before certification.

Let Q be a finite set of distinct primes and M their product. The residue map n -> (n mod q) is injective on [0,M): equality of all coordinates implies every q divides the difference, hence M divides the difference; its absolute value is smaller than M. The residue product space has cardinality M, so injectivity plus containment yields a bijection. This includes Q empty, M=1.

For every event E contained in the residue product space, its pullback has exactly |E| representatives in one period. For arbitrary N, write N=kM+r with 0<=r<M. The count C_N is k|E| plus a remainder between 0 and r, while N|E|/M is k|E| plus r|E|/M. Thus |C_N-N|E|/M|<=M. In particular the fixed-period natural density is |E|/M; no uniformity in M is asserted.

The unequal-cutoff pair-correlation and consolidated weighted off-diagonal bounds are transported to actual integers without an extra independence hypothesis. The antitone-weight hypothesis of the existing consolidated bound is retained explicitly.

Remaining frontier: combine diagonal and off-diagonal moments with the actual witness variable, establish the reservation-smallness and first-moment lower bounds, and discharge parameter selection for the no-atom-at-zero result. A finite-period event is not the full proper weight; the limiting-law tail and infinite-sequence transport remain separate. No claim of full divergence or registry acceptance.

QA: 16 prime sets including the empty set; 576 residue representatives; 13,125 pair/activation events; 52,500 partial-period discrepancy checks. Independent Python oracle executed with exact rational arithmetic; Lean kernel tests and named axiom audit are separate CI gates.
