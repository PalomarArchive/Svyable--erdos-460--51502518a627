# Exact residual incidence and the shared-owner slack gate

Follow-up to PR91 original head f7b15da3ca7495ad82a080fb4bcc4de39e367740.
Written finite reduction + computational full scan. Not an asymptotic
resolution. No novelty/priority claim. No Palomar submission.

## Definition-first reduction

Let F be all singleton-forced primes, Z all offset-one primes, and
R the rejection edges W(d) with W(d) disjoint from F union Z. A residual
cover S is a subset of the union of those edges, meeting each edge.
If R is empty, take S empty. For each middle owner a write f_a for
the mandatory reciprocal-prime mass, x_a(S) for the additional mass,
and c_a=T/a. All residual primes have middle owners, distinct from F.

The elementary identity (u)_+=max(u,0) is
  (f+x-c)_+ - (f-c)_+ = (x-(c-f)_+)_+
for f,x,c >= 0 (split at f=c). Thus exactly
  Delta_Y(T) = E*(T)-E_F(T)
             = min_{S covers R} sum_a (x_a(S)-(T/a-f_a)_+)_+.
A full cover gives a residual cover by discarding F,Z and primes not
in residual edges; conversely F union Z union S covers all edges.
Monotonicity proves equality of minima. All quantities nonnegative.

Moreover Delta_Y(T)=0 iff some residual cover S obeys
  a*(f_a+x_a(S)) <= T at every owner with x_a(S)>0.
There is no condition at an owner with no optional mass, even if its
forced excess is already positive. Therefore the exact zero-increment
threshold is the finite minimax quantity
  T0(Y) = min_{S covers R} max_{a:x_a(S)>0} a*(f_a+x_a(S)),
with empty maximum 0. Delta_Y(T)=0 iff T>=T0(Y).
No asymptotic claim. Nat-scaled slack identity and zero test in
MiddleResidualCore.lean; trace remains computational.

## Complete incidence replay

The independent segmented scan stores only acquisition, offset-one,
least-choice and forced bits for each odd prime. Any blocking prime
has two odd hits in [1,D] spaced at least 2p, so p<=D/2. Every prime
>Y with two potential hits is scheduled, and anchor eligibility is
sieved on every segment. Acquisitions occur exactly at selected
offsets. A multi-blocker edge is saved if not already hit by Z or a
known singleton-forced prime; all other edges will stay covered.
After completing the entire strict band, discard saved edges hit by
the final F union Z. This yields ALL residual edges, not a sample or
a lower bound. Direct gcd selection checked through 23; original
PR91 Python trace independently checks blocker sets through 23.

Local full replay (exit 0) returned:
Y,selected,eligible rejections,least middle primes,forced middle primes,residual edges
19,328,198,50,49,0
23,1289,1157,168,167,1
29,5691,7020,669,669,0
31,26562,41890,2645,2645,0
37,137029,268074,12353,12353,0
41,756333,1774498,61400,61400,0
43,4343860,11866066,322544,322544,0
47,26371097,82393587,1801282,1801282,0

The ONLY residual edge across all 15 prime levels 2 through 47 is
Y=23, d=8849, {659,673}. Thus for every natural Y in [2,47] and every
T>=0, the exact optimum is E_F(T) except for cutoffs 23<=Y<29, where
it is E_F(T)+(1/673-T/773)_+ (PR91 owner trace and proof).
The natural gaps between primes preserve primorial and selected
middle owners, since no integer strictly between successive primes
can be selected when its prime factors divide n.
In particular Delta_Y(sqrt(log Y))=0 throughout [2,47].
T0=773/673 in the exceptional range and 0 elsewhere in this range.

## Killed local heuristic: independent edge affordability

It is false in an abstract owner-cover system that zero marginal cost
for some choice in every edge implies a zero-cost joint cover.
Two disjoint edges {11,13}, {17,19} at one owner with slack 1/10:
every prime fits individually, but the cheapest two choices cost
1/13+1/19=32/247, leaving excess 73/2470>0. With separate owners each
having slack 1/10, the excess vanishes. This is an abstract
perturbation pair, not claimed to be realized by a primorial trace.
Owner-sharing must be included when decomposing residual components.

## Replay and boundaries

g++ -O3 -std=c++17 research/residual.cpp -o /tmp/residual
/tmp/residual 47 > /tmp/residual.csv
python3 research/check_residual.py /tmp/residual.csv
python3 -O research/check_residual.py /tmp/residual.csv
lean -DwarningAsError=true research/MiddleResidualCore.lean

C++ uses a hardcoded set of prime levels through 47 (64-bit n);
it does not certify arbitrary cutoffs or extrapolate. Full scan exit
0 locally, checker normal and -O PASS. Controls: empty middle Y<=5,
positive exact cover at 19, residual edge at 23, abstract coupled
slack falsifier and owner-split perturbation, exact ledger through 47.
Local Lean unavailable; exact-head workflow audits the core, no PURE
label pending verification. Clone plan: residual hypergraph plus owner
slack in any anchored-prime-cover problem; no proof status transfers.

## Next flip (OPEN)

At target T=sqrt(log Y), prove residual threshold T0(Y)<=T eventually,
or the weaker Delta_Y(T)=o(log Y). This would remove the optional
optimization gate, not prove the original transfer. The independent
mandatory gate E_F(T)=o(log Y) remains open. A finite run through 47
does not imply either. No density, average, proper-only or limsup
substitution.
