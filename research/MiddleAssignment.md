# Exact minimum excess: strict primorial levels 19 and 23

Parent PR71 head 3c9f66922c93dad3773937341769c1d47d96175e.
FREE VARIANT; written proof + computational trace, not an asymptotic resolution.
No priority claim. No Palomar submission.

## Specification and bridge
Take n=P(Y), D=floor(sqrt(n-1)), anchored greedy offsets. For each
anchor-eligible rejection d<=D let W(d) be all already-owned blocking
primes. Let F be the union of singleton W(d), Z the primes owned by
offset 1, L the least-prime choice set. Let C=F union Z. Only middle
owners contribute to E_S(T)=sum_a (sum_{p in S at a} 1/p - T/a)_+,
T>=0. Write E*(T) for the minimum over assignments. A cover S of all
W(d) induces an assignment with used set contained in S: choose a
member of S intersect W(d) for each d. Conversely any assignment
covers. Monotonicity of E proves equality of the cover and assignment
minima. Including Z is free, and every cover must include F. Thus
the only residual edges are those disjoint from C. This is an exact
finite reduction, not a heuristic: full covering incidence is needed,
not just the owner histogram.

## Theorem 1 (Y=19, n=9699690)
The exact gcd trace has 328 middle selections, 198 eligible rejections.
Every edge intersects C. The least cover differs from the forced
middle primes by exactly 149, owned by offset 1429 with no forced
prime at that owner. Its sole least-assigned rejection is d=2621,
W(d)={149,151,431}; 151 is mandatory. Therefore deleting 149 and
choosing 151 preserves coverage, and
  E*(T)=E_F(T)
  E_L(T)-E*(T)=(1/149-T/1429)_+.
This is strictly positive for 0<=T<1429/149, in particular for
T=sqrt(log 19)<2. At T=2 the gap is 1131/212921.
All earlier prime levels through 17 have L subset C, so 19 is
the first natural primorial cutoff with strict suboptimality at the
specified sqrt(log Y) threshold (the gaps between primes do not
change the sets; for Y in [17,19) the equality holds for all T).

## Theorem 2 (Y=23, n=223092870)
1289 middle selections, 1157 eligible rejections. The residual
hypergraph is precisely one edge d=8849, W(d)={659,673}.
Owners respectively 941 and 773 carry no forced prime. Either
choice extends C to a cover. Any feasible assignment must add at
least one, giving the matching lower bound. Since 1/673<1/659
and T/773>=T/941, for every T>=0
  E*(T)=E_F(T)+(1/673-T/773)_+
  E_L(T)=E_F(T)+(1/659-T/941)_+.
The least choice ties for T>=941/659, including sqrt(log 23)>3/2.
The mandatory set alone is NOT a cover, yet the mandatory excess
lower bound is attained at this threshold. This separates cover
feasibility from excess attainment.

## Verification and provenance
python3 research/check_optimal_assignment.py and python3 -O
research/check_optimal_assignment.py both passed locally. Direct gcd
against all earlier marks; exact fractions, no floats, all offsets
through D, no sampling. Positive: L covers. Falsifier: strict gap at
19. Boundary: empty middle through 5 and threshold at zero excess.
Perturbation pair: removing 151 from C breaks cover at 19; each of
659/673 separately repairs the missing edge at 23. Heuristic null:
least prime always optimal, rejected. Tests at rational T are
controls only; the all-T formulas follow from the written proof.

Core-only MiddleAssignmentCore.lean proves forced singleton/pair
membership and scaled arithmetic; exact-head CI requested. No local
Lean executable; do not label PURE before successful audit. Actual
gcd trace is computational, not kernel-certified.

Scan: FC 789 sqrt lower-bound variant, 897 additive variants, and
1050 transcendence variant are open; selected free variant for shortest
closure distance and direct bridge leverage. FC #460 itself not used
as formal spec. Literature: https://www.erdosproblems.com/forum/thread/460
and PR43 research/Middle.md for the strict convention. Public Palomar
indexed search for least-blocker / mandatory prime / middle band #460
found no exact match; not an exhaustive registry or literature audit.
No novelty claim from registry absence.

Next flip: measure residual edges after F union Z at every primorial
through 47; retain all blockers, not merely least choices. Bound
optimal residual excess uniformly, and independently bound mandatory
excess o(log Y). Neither finite solution proves either asymptotic
bound. Clone plan to other owner-cover problems only; no proof status
transferred.
