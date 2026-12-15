# Quarter-rough dyadic reduction for strict Erdős #460

Stacked on #104, head 24e06b1efc0f9b82d660057ed5e262e33b4b83a8.
The anchor flag stays fixed throughout. No claim of pointwise divergence.

A quarter-rough candidate has 8 ≤ a < n and every prime p dividing n-a
satisfies 4p>a. For a rejection at b<a, any common prime p is odd and
a-b ∈ {p,2p,3p}. Odd gaps must come from the unique even mark, which
gives the two reserve obstructions. An even gap necessarily gives
b=a-2p<a/2. In the even anchored primorial, for a>3Y both reserve
obstructions are impossible, as is using offset zero with the even gap.
Thus the candidate is rejected exactly when a tested a-2p was selected.

For 64n≤a³ and a²<n, at most one prime factor p of a quarter-rough mark
can have 2p≤a. Indeed two such distinct factors have product at most
a²/4<n/4<n-a; a third prime factor would force their product above n
since all three factors exceed a/4. Lean checks the exact inequalities
and the divisibility argument. This uniqueness is about the candidate
predecessor, not merely a selected blocker.

## Written weight consequence in the cubic band

For exact anchored primorials in the displayed band with a>3Y, charge each
omitted quarter candidate to its selected earlier offset b=a-2p. For a
fixed b each such p divides n-b, and each p gives only one a. Every p
exceeds n^(1/3), so at most two distinct p can be charged to b. Each
contributes 1/a<1/(2b), hence total omitted weight is at most the
reciprocal weight of the distinct positive owner offsets used. In
particular the full strict sum is at least half the candidate weight of
this band (selected candidates and the preceding owners can overlap).
This charge does not hold by this proof below the cubic scale, where
reuse can grow, and the band bound does not itself give divergence.

## Replay

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:
in a fresh temporary directory copy HalfRough.lean from #104 and this
file, run lean -DwarningAsError=true -o HalfRough.olean HalfRough.lean,
then lean -DwarningAsError=true QuarterRough.lean with that directory
and built Mathlib on LEAN_PATH. Standard transitive axioms only.

python3 research/quarter-rough/check.py (and with -O): 1,730 independent
strict-prefix gcd scans, including accepted and rejected candidates for
n=210, necessity of the triple reserve gap, an anchored-only odd zero
blocker, and failure of the weak threshold at a=4p. Primorial controls
through 47 are prefixes, not whole-range scans.

Remaining: below the cubic scale, control weighted reuse of earlier
owners or find a pointwise supply of candidates with no active predecessor.
